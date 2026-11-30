//! Sends a request to a provider and reads the response as it streams.
//! One call is one attempt; whether to try again is the caller's choice,
//! since text already shown can't be taken back. There is no limit on a
//! whole call, only on how long nothing arrives: a model may think for
//! minutes, and a stalled connection should fail in seconds.

use std::collections::VecDeque;
use std::fmt;
use std::future::Future;
use std::io;
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::Duration;

use futures_util::{Stream, StreamExt, stream};
use sse_stream::{Sse, SseStream};
use tokio::time::{Instant, Sleep, sleep, timeout};

use crate::{Codec, Delta, Error, Loss, Lowered, Output, Parser, Request};

const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
/// How much of an error body to keep.
const ERROR_BODY: usize = 2000;

/// Where a provider is, and how to talk to it.
#[derive(Clone)]
pub struct Endpoint {
    /// Up to and including `/v1`.
    pub base_url: String,
    /// The API key, sent as the protocol sends it.
    pub api_key: Option<String>,
    /// Sent with every request.
    pub headers: Vec<(String, String)>,
    /// The longest wait for anything from the provider, the response's
    /// headers included.
    pub idle_timeout: Duration,
}

impl Endpoint {
    /// An endpoint at `base_url`, with no key and a 90 second idle timeout.
    #[must_use]
    pub fn new(base_url: impl Into<String>) -> Self {
        Self {
            base_url: base_url.into(),
            api_key: None,
            headers: Vec::new(),
            idle_timeout: Duration::from_secs(90),
        }
    }

    /// With an API key.
    #[must_use]
    pub fn key(mut self, key: impl Into<String>) -> Self {
        self.api_key = Some(key.into());
        self
    }
}

/// By its URL: the key and the headers may be secret.
impl fmt::Debug for Endpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Endpoint")
            .field("base_url", &self.base_url)
            .field("idle_timeout", &self.idle_timeout)
            .finish_non_exhaustive()
    }
}

/// A provider's client: one call, one attempt.
#[derive(Debug)]
pub struct Client {
    http: reqwest::Client,
    endpoint: Endpoint,
}

impl Client {
    /// A client for `endpoint`.
    ///
    /// # Errors
    ///
    /// [`Error::Connect`] if the HTTP client can't be made.
    pub fn new(endpoint: Endpoint) -> Result<Self, Error> {
        let http = reqwest::Client::builder()
            .connect_timeout(CONNECT_TIMEOUT)
            .build()
            .map_err(|error| Error::Connect(error.into()))?;
        Ok(Self { http, endpoint })
    }

    /// Sends the request in `codec`'s protocol and waits for the response
    /// to start.
    ///
    /// # Errors
    ///
    /// [`Error::Unsupported`] for a request the protocol can't carry;
    /// [`Error::Connect`] and [`Error::Idle`] when no response begins;
    /// [`Error::Status`] for a status that isn't a success; and for a body
    /// of JSON where a stream was due, [`Error::Provider`],
    /// [`Error::Malformed`], or [`Error::Body`] if it breaks off.
    pub async fn call(&self, codec: &dyn Codec, request: &Request<'_>) -> Result<Call, Error> {
        let Lowered { body, losses } = codec.body(request)?;
        let sent = Instant::now();
        let response = self.send(codec, request, body).await?;
        let headed = Instant::now();
        let idle = self.endpoint.idle_timeout;
        let status = response.status();
        let json = response
            .headers()
            .get(reqwest::header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|value| value.contains("json"));
        if !status.is_success() || json {
            let text = timeout(idle, response.text())
                .await
                .map_err(|_| Error::Idle(idle))?
                .map_err(|error| Error::Body(error.into()))?;
            if !status.is_success() {
                return Err(Error::Status {
                    status: status.as_u16(),
                    body: text.chars().take(ERROR_BODY).collect(),
                });
            }
            // Some gateways answer a failed stream with a plain JSON error.
            let body: serde_json::Value = serde_json::from_str(&text).map_err(Error::malformed)?;
            return Err(match body.get("error") {
                Some(_) => Error::provider(&body),
                None => Error::malformed(format!("expected a stream, got {text:.200}")),
            });
        }

        let body = Watched {
            body: Box::pin(response.bytes_stream()),
            limit: idle,
            deadline: Box::pin(sleep(idle)),
        };
        let events = SseStream::from_bytes_stream(body);
        let parser = codec.parser(request.model);
        let mut call = Call::new(parser, Box::pin(events), idle, sent, headed);
        call.losses = losses;
        Ok(call)
    }
    /// Sends the request and reads the whole response as it came, for
    /// recording it: see `examples/record.rs`.
    ///
    /// # Errors
    ///
    /// As [`Client::call`], and [`Error::Status`] for a status that isn't a
    /// success.
    pub async fn record(&self, codec: &dyn Codec, request: &Request<'_>) -> Result<Vec<u8>, Error> {
        let body = codec.body(request)?.body;
        let response = self.send(codec, request, body).await?;
        let status = response.status();
        let body = response
            .bytes()
            .await
            .map_err(|error| Error::Body(error.into()))?;
        if !status.is_success() {
            return Err(Error::Status {
                status: status.as_u16(),
                body: String::from_utf8_lossy(&body)
                    .chars()
                    .take(ERROR_BODY)
                    .collect(),
            });
        }
        Ok(body.to_vec())
    }

    /// Posts the request and waits for the response's headers.
    async fn send(
        &self,
        codec: &dyn Codec,
        request: &Request<'_>,
        body: Vec<u8>,
    ) -> Result<reqwest::Response, Error> {
        let base = self.endpoint.base_url.trim_end_matches('/');
        let mut http = self
            .http
            .post(format!("{base}/{}", codec.path()))
            .header(reqwest::header::CONTENT_TYPE, "application/json")
            .body(body);
        for (name, value) in codec.headers(self.endpoint.api_key.as_deref(), request) {
            http = http.header(name, value);
        }
        if let Some(session) = &request.options.session {
            http = http.header("x-session-id", session);
        }
        for (name, value) in &self.endpoint.headers {
            http = http.header(name, value);
        }
        let idle = self.endpoint.idle_timeout;
        timeout(idle, http.send())
            .await
            .map_err(|_| Error::Idle(idle))?
            .map_err(|error| Error::Connect(error.into()))
    }
}

type Events = Pin<Box<dyn Stream<Item = Result<Sse, sse_stream::Error>> + Send>>;

/// How a call went in time.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Timing {
    /// From sending the request to the model's first output, thinking
    /// included.
    pub first: Option<Duration>,
    /// From sending the request to the last thing that arrived.
    pub took: Duration,
    /// The longest wait for anything, the response's headers included.
    pub quiet: Duration,
}

/// A response on its way in. Dropping it cancels the call.
pub struct Call {
    events: Events,
    parser: Box<dyn Parser>,
    idle: Duration,
    /// Deltas parsed and not yet taken.
    pending: VecDeque<Delta>,
    /// When the request was sent, and when something last arrived.
    sent: Instant,
    arrived: Instant,
    first: Option<Duration>,
    quiet: Duration,
    losses: Vec<Loss>,
}

/// As far as it has come; not the stream it reads.
impl fmt::Debug for Call {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Call")
            .field("parser", &self.parser)
            .field("timing", &self.timing())
            .finish_non_exhaustive()
    }
}

impl Call {
    /// `sent` is when the request was, and `headed` when the response's
    /// headers came.
    fn new(
        parser: Box<dyn Parser>,
        events: Events,
        idle: Duration,
        sent: Instant,
        headed: Instant,
    ) -> Self {
        Self {
            events,
            parser,
            idle,
            pending: VecDeque::new(),
            sent,
            arrived: headed,
            first: None,
            quiet: headed - sent,
            losses: Vec::new(),
        }
    }

    /// A response recorded earlier, a raw server-sent event stream from
    /// `model`, read as if it were arriving.
    #[must_use]
    pub fn replay(codec: &dyn Codec, model: &str, recorded: Vec<u8>) -> Self {
        let body = stream::iter([Ok::<_, io::Error>(VecDeque::from(recorded))]);
        let events = SseStream::from_bytes_stream(body);
        let now = Instant::now();
        Self::new(
            codec.parser(model),
            Box::pin(events),
            Duration::MAX,
            now,
            now,
        )
    }

    /// The next piece of text or reasoning, or `None` once no more is
    /// coming.
    ///
    /// # Errors
    ///
    /// [`Error::Idle`] and [`Error::Body`] when the stream stalls or
    /// breaks, and what the protocol's parser makes of an event:
    /// [`Error::Malformed`], [`Error::Provider`] or [`Error::Incomplete`].
    pub async fn next(&mut self) -> Result<Option<Delta>, Error> {
        loop {
            if let Some(delta) = self.pending.pop_front() {
                return Ok(Some(delta));
            }
            if self.parser.finished() {
                return Ok(None);
            }
            let event = self.events.next().await;
            let now = Instant::now();
            self.quiet = self.quiet.max(now - self.arrived);
            self.arrived = now;
            match event {
                None => return Ok(None),
                Some(Err(error)) => return Err(self.broken(error)),
                Some(Ok(sse)) => {
                    if let Some(data) = sse.data {
                        self.pending.extend(self.parser.event(&data)?);
                        if self.first.is_none() && self.parser.started() {
                            self.first = Some(now - self.sent);
                        }
                    }
                }
            }
        }
    }

    /// What of the request its body didn't carry as it was.
    #[must_use]
    pub fn losses(&self) -> &[Loss] {
        &self.losses
    }

    /// How the call has gone in time; once [`Call::next`] has returned
    /// `None`, how it went.
    #[must_use]
    pub fn timing(&self) -> Timing {
        Timing {
            first: self.first,
            took: self.arrived - self.sent,
            quiet: self.quiet,
        }
    }

    /// Reads the rest of the response, then what it came to.
    ///
    /// # Errors
    ///
    /// As [`Call::next`] and [`Call::finish`].
    pub async fn output(mut self) -> Result<Output, Error> {
        while self.next().await?.is_some() {}
        self.finish()
    }

    /// What the model produced, once [`Call::next`] has returned `None`.
    ///
    /// # Errors
    ///
    /// [`Error::Truncated`] when the response never completed, whatever
    /// came before; [`Error::Incomplete`] when the model stopped early;
    /// and from Chat, [`Error::Aloud`].
    pub fn finish(self) -> Result<Output, Error> {
        self.parser.finish()
    }

    fn broken(&self, error: sse_stream::Error) -> Error {
        match error {
            sse_stream::Error::Body(body) => match body.downcast::<Broken>() {
                Ok(broken) => match *broken {
                    Broken::Idle => Error::Idle(self.idle),
                    Broken::Http(error) => Error::Body(error.into()),
                },
                Err(body) => Error::Body(body),
            },
            other => Error::malformed(other),
        }
    }
}

/// A response body that fails once nothing has arrived for too long.
/// Any bytes count, so a provider's keep-alive comments keep it going.
struct Watched<S> {
    body: S,
    limit: Duration,
    deadline: Pin<Box<Sleep>>,
}

#[derive(Debug, thiserror::Error)]
enum Broken {
    #[error(transparent)]
    Http(reqwest::Error),
    #[error("nothing arrived in time")]
    Idle,
}

impl<S, T> Stream for Watched<S>
where
    S: Stream<Item = reqwest::Result<T>> + Unpin,
{
    type Item = Result<T, Broken>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = &mut *self;
        match this.body.poll_next_unpin(cx) {
            Poll::Ready(item) => {
                let deadline = Instant::now() + this.limit;
                this.deadline.as_mut().reset(deadline);
                Poll::Ready(item.map(|item| item.map_err(Broken::Http)))
            }
            Poll::Pending => match this.deadline.as_mut().poll(cx) {
                Poll::Ready(()) => Poll::Ready(Some(Err(Broken::Idle))),
                Poll::Pending => Poll::Pending,
            },
        }
    }
}

#[cfg(test)]
mod tests;
