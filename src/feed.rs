//! Incremental reading of a raw server-sent event byte stream, with no I/O
//! or runtime.
//!
//! Callers that own the transport — a proxy forwarding chunks as they pass,
//! or a `wasm32` client on `fetch` — push bytes into a [`Feed`] as they
//! arrive, get the [`Delta`]s and [`Timing`] (time to first output included)
//! without buffering the whole response, and finish with its [`Output`] or
//! [`Usage`].

use std::fmt;
use std::time::Duration;

use crate::{Codec, Delta, Error, Output, Parser, Timing, Usage};

/// Reads a raw server-sent event byte stream incrementally, tracking its
/// [`Timing`] and producing its [`Delta`]s, [`Output`] and [`Usage`].
pub struct Feed {
    parser: Box<dyn Parser>,
    line: Vec<u8>,
    saw_cr: bool,
    first_line: bool,
    data: String,
    has_data: bool,
    first: Option<Duration>,
    last: Duration,
    quiet: Duration,
    incomplete: Option<Usage>,
    failed: bool,
}

impl fmt::Debug for Feed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Feed")
            .field("parser", &self.parser)
            .field("timing", &self.timing())
            .finish_non_exhaustive()
    }
}

impl Feed {
    /// A feed for a streamed response from `model` in `codec`'s protocol.
    #[must_use]
    pub fn new(codec: &dyn Codec, model: &str) -> Self {
        Self {
            parser: codec.parser(model),
            line: Vec::new(),
            saw_cr: false,
            first_line: true,
            data: String::new(),
            has_data: false,
            first: None,
            last: Duration::ZERO,
            quiet: Duration::ZERO,
            incomplete: None,
            failed: false,
        }
    }

    /// Feeds raw bytes from the response body, returning any [`Delta`]s
    /// produced by events that completed in this chunk.
    ///
    /// # Errors
    ///
    /// [`Error::Malformed`] for invalid UTF-8 or unexpected event data,
    /// [`Error::Provider`] for a provider failure inside the stream, and
    /// [`Error::Incomplete`] when the protocol reports an early stop in an
    /// event.
    pub fn push(&mut self, bytes: &[u8]) -> Result<Vec<Delta>, Error> {
        self.feed(bytes, None)
    }

    /// Like [`Feed::push`], recording that the chunk arrived `elapsed` after
    /// the request was sent so [`Feed::timing`] tracks time to first output,
    /// total time, and longest silence.
    ///
    /// # Errors
    ///
    /// As [`Feed::push`].
    pub fn push_at(&mut self, bytes: &[u8], elapsed: Duration) -> Result<Vec<Delta>, Error> {
        self.quiet = self.quiet.max(elapsed.saturating_sub(self.last));
        self.last = self.last.max(elapsed);
        self.feed(bytes, Some(elapsed))
    }

    /// Whether the model has begun to answer (text, reasoning, or a tool call).
    #[must_use]
    pub fn started(&self) -> bool {
        self.parser.started()
    }

    /// Whether the protocol's final event has arrived.
    #[must_use]
    pub fn finished(&self) -> bool {
        self.parser.finished()
    }

    /// How the response has gone in time, as recorded by [`Feed::push_at`].
    #[must_use]
    pub fn timing(&self) -> Timing {
        Timing {
            first: self.first,
            took: self.last,
            quiet: self.quiet,
        }
    }

    /// Finishes the stream and returns what the model produced.
    ///
    /// # Errors
    ///
    /// [`Error::Truncated`] when the final event never arrived,
    /// [`Error::Incomplete`] when the model stopped early, and from Chat,
    /// [`Error::Aloud`].
    pub fn finish(self) -> Result<Output, Error> {
        self.parser.finish()
    }

    /// What the call cost, if the provider reported a full count — whether
    /// the stream completed normally or stopped early with
    /// [`Error::Incomplete`].
    #[must_use]
    pub fn usage(self) -> Option<Usage> {
        if let Some(usage) = self.incomplete {
            return Some(usage);
        }
        if self.failed {
            return None;
        }
        match self.parser.finish() {
            Ok(output) => Some(output.usage),
            Err(error) => error.usage(),
        }
    }

    fn feed(&mut self, bytes: &[u8], elapsed: Option<Duration>) -> Result<Vec<Delta>, Error> {
        if self.failed || self.parser.finished() {
            return Ok(Vec::new());
        }
        let mut deltas = Vec::new();
        for &byte in bytes {
            if self.saw_cr {
                self.saw_cr = false;
                if byte == b'\n' {
                    continue;
                }
            }
            match byte {
                b'\r' => {
                    self.saw_cr = true;
                    self.end_line(elapsed, &mut deltas)?;
                }
                b'\n' => {
                    self.end_line(elapsed, &mut deltas)?;
                }
                _ => self.line.push(byte),
            }
            if self.failed || self.parser.finished() {
                break;
            }
        }
        Ok(deltas)
    }

    fn end_line(
        &mut self,
        elapsed: Option<Duration>,
        deltas: &mut Vec<Delta>,
    ) -> Result<(), Error> {
        if self.line.is_empty() {
            self.first_line = false;
            if !self.has_data {
                return Ok(());
            }
            self.has_data = false;
            let data = std::mem::take(&mut self.data);
            match self.parser.event(&data) {
                Ok(produced) => {
                    deltas.extend(produced);
                    if self.first.is_none() && self.parser.started() {
                        self.first = elapsed;
                    }
                    return Ok(());
                }
                Err(error) => {
                    self.failed = true;
                    if let Some(usage) = error.usage() {
                        self.incomplete = Some(usage);
                    }
                    return Err(error);
                }
            }
        }
        let line = match std::str::from_utf8(&self.line) {
            Ok(line) => line,
            Err(error) => {
                self.failed = true;
                self.line.clear();
                return Err(Error::malformed(error));
            }
        };
        let line = if self.first_line {
            self.first_line = false;
            line.strip_prefix('\u{feff}').unwrap_or(line)
        } else {
            line
        };
        if !line.starts_with(':') {
            let (field, value) = match line.split_once(':') {
                Some((field, rest)) => (field, rest.strip_prefix(' ').unwrap_or(rest)),
                None => (line, ""),
            };
            if field == "data" {
                if self.has_data {
                    self.data.push('\n');
                }
                self.data.push_str(value);
                self.has_data = true;
            }
        }
        self.line.clear();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use std::time::Duration;

    use super::*;
    use crate::chat::Chat;
    use crate::messages::Messages;
    use crate::responses::Responses;

    #[test]
    fn first_output_is_the_chunk_that_ends_text() {
        let chunks = [
            "data: {\"choices\":[{\"index\":0,\"delta\":{\"role\":\"assistant\"}}]}\n\n",
            "data: {\"choices\":[{\"index\":0,\"delta\":{\"content\":\"hel",
            "lo\"}}]}\n\n",
            "data: {\"choices\":[{\"index\":0,\"delta\":{},\"finish_reason\":\"stop\"}]}\n\n",
            "data: [DONE]\n\n",
        ];
        let mut feed = Feed::new(&Chat, "m");
        let mut text = String::new();
        for (n, chunk) in chunks.iter().enumerate() {
            let deltas = feed
                .push_at(chunk.as_bytes(), Duration::from_secs(n as u64 + 1))
                .unwrap();
            for delta in deltas {
                if let Delta::Text(piece) = delta {
                    text.push_str(&piece);
                }
            }
        }
        assert_eq!(text, "hello");
        assert!(feed.finished());
        let timing = feed.timing();
        assert_eq!(timing.first, Some(Duration::from_secs(3)));
        assert_eq!(timing.took, Duration::from_secs(5));
        assert_eq!(timing.quiet, Duration::from_secs(1));
        assert!(feed.finish().is_ok());
    }

    #[test]
    fn crlf_and_utf8_split_across_chunks() {
        let stream = "\u{feff}: keep-alive\r\n\r\ndata: {\"choices\":[{\"index\":0,\"delta\":{\"content\":\"你好\"}}]}\r\n\r\ndata: {\"choices\":[{\"index\":0,\"delta\":{},\"finish_reason\":\"stop\"}],\"usage\":{\"prompt_tokens\":10,\"completion_tokens\":2}}\r\n\r\ndata: [DONE]\r\n\r\n";
        let mut feed = Feed::new(&Chat, "m");
        let mut text = String::new();
        // Feed one byte at a time so CRLF and multi-byte UTF-8 are split everywhere.
        for (i, byte) in stream.as_bytes().iter().enumerate() {
            let deltas = feed
                .push_at(&[*byte], Duration::from_millis(i as u64))
                .unwrap();
            for delta in deltas {
                if let Delta::Text(piece) = delta {
                    text.push_str(&piece);
                }
            }
        }
        assert_eq!(text, "你好");
        assert!(feed.timing().first.is_some());
        let usage = feed.usage().unwrap();
        assert_eq!(usage.input, 10);
        assert_eq!(usage.output, 2);
    }

    #[test]
    fn incomplete_in_event_keeps_usage_and_first_output() {
        let chunks = [
            "data: {\"type\":\"response.output_item.added\",\"item\":{\"type\":\"message\"}}\n\ndata: {\"type\":\"response.output_text.delta\",\"delta\":\"hi\"}\n\n",
            "data: {\"type\":\"response.incomplete\",\"response\":{\"incomplete_details\":{\"reason\":\"max_output_tokens\"},\"usage\":{\"input_tokens\":12,\"output_tokens\":5}}}\n\n",
        ];
        let mut feed = Feed::new(&Responses, "gpt-5");
        let deltas = feed
            .push_at(chunks[0].as_bytes(), Duration::from_millis(40))
            .unwrap();
        assert_eq!(deltas, [Delta::Text("hi".into())]);
        let err = feed
            .push_at(chunks[1].as_bytes(), Duration::from_millis(90))
            .unwrap_err();
        assert!(matches!(err, Error::Incomplete { .. }));
        let timing = feed.timing();
        assert_eq!(timing.first, Some(Duration::from_millis(40)));
        assert_eq!(timing.took, Duration::from_millis(90));
        let usage = feed.usage().unwrap();
        assert_eq!(usage.input, 12);
        assert_eq!(usage.output, 5);
    }

    #[test]
    fn recorded_streams_match_replay_usage() {
        let cases: [(&dyn Codec, &str, &str); 3] = [
            (&Responses, "gpt-5.6-luna", "responses-luna-2"),
            (&Messages, "claude-haiku-5-5", "messages-haiku-2"),
            (&Chat, "deepseek-v4-pro", "chat-deepseek-2"),
        ];
        for (codec, model, name) in cases {
            let path = format!("{}/tests/recorded/{name}.sse", env!("CARGO_MANIFEST_DIR"));
            let bytes = std::fs::read(&path).unwrap();
            let mut feed = Feed::new(codec, model);
            for (i, chunk) in bytes.chunks(37).enumerate() {
                let _ = feed
                    .push_at(chunk, Duration::from_millis(i as u64 + 1))
                    .unwrap();
            }
            assert!(feed.timing().first.is_some(), "{name}");
            let output = feed.finish().unwrap();
            assert!(output.usage.input > 0 && output.usage.output > 0, "{name}");
        }
    }
}
