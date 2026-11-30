//! A protocol, without I/O: how a request is written for it, and how its
//! response is read, one server-sent event at a time.

use std::fmt;

use crate::{Error, Lowered, Output, Protocol, Request};

/// A wire protocol: the one thing that differs from provider to provider
/// in what is sent and read. A client takes it as `dyn Codec`, so that the
/// protocol can be chosen at run time.
pub trait Codec: fmt::Debug + Send + Sync {
    /// Which protocol it is; items it produced carry it in their source.
    fn protocol(&self) -> Protocol;

    /// The path under the base URL that a request is posted to, such as
    /// `messages`.
    fn path(&self) -> &'static str;

    /// The headers a request carries: the key's, in the protocol's way,
    /// and any the request's settings call for.
    fn headers(&self, key: Option<&str>, request: &Request<'_>) -> Vec<(&'static str, String)>;

    /// The request's body, as JSON, and what of the request it doesn't
    /// carry as it was.
    ///
    /// # Errors
    ///
    /// [`Error::Unsupported`] for a request the protocol's API would refuse.
    fn body(&self, request: &Request<'_>) -> Result<Lowered, Error>;

    /// A parser for a response from `model`.
    fn parser(&self, model: &str) -> Box<dyn Parser>;
}

/// Reads a streamed response, one event's data at a time.
pub trait Parser: fmt::Debug + Send {
    /// One event: what in it is for the caller as it streams.
    ///
    /// # Errors
    ///
    /// [`Error::Malformed`] for an event that isn't what the protocol
    /// sends, [`Error::Provider`] for the provider's failure, and in some
    /// protocols [`Error::Incomplete`].
    fn event(&mut self, data: &str) -> Result<Vec<crate::Delta>, Error>;

    /// The model has begun to answer: text, reasoning or a tool call.
    fn started(&self) -> bool;

    /// The protocol's final event has come; nothing after it matters.
    fn finished(&self) -> bool;

    /// The stream has ended: what the response came to.
    ///
    /// # Errors
    ///
    /// [`Error::Truncated`] unless the final event came, whatever came
    /// before it; [`Error::Incomplete`] when the model stopped early; and
    /// in Chat, [`Error::Aloud`].
    fn finish(self: Box<Self>) -> Result<Output, Error>;
}
