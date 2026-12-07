use std::time::Duration;

use crate::Usage;

/// What a failure came of: an error's source.
pub type Cause = Box<dyn std::error::Error + Send + Sync>;

/// Why a model call failed. Whether to try again is
/// [`Error::is_retryable`]; whether the caller may is its own business,
/// since text already shown can't be taken back.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum Error {
    /// The request can't be put in the protocol's terms.
    #[error("the request can't be sent: {0}")]
    Unsupported(String),
    /// The request didn't get there, or no response began.
    #[error("couldn't reach the provider")]
    Connect(#[source] Cause),
    /// The provider answered with an error's status.
    #[error("the provider answered {status}: {body}")]
    Status {
        /// The HTTP status.
        status: u16,
        /// The start of what it said.
        body: String,
    },
    /// Nothing arrived for the idle timeout, which this is.
    #[error("nothing from the provider for {0:?}")]
    Idle(Duration),
    /// The connection broke while the response was streaming.
    #[error("the response broke off")]
    Body(#[source] Cause),
    /// The stream ended without the protocol's final event: what came may
    /// be only part of the answer.
    #[error("the response ended before it was complete")]
    Truncated,
    /// The provider reported a failure inside the stream.
    #[error("the provider failed the response: {code}: {message}")]
    Provider {
        /// Its code for the failure, or its type where it gives no code.
        code: String,
        /// What it said.
        message: String,
    },
    /// The model stopped before finishing: at the output limit, refusing,
    /// or filtered. The call was still made, and may still be billed.
    #[error("the response stopped early: {reason}")]
    Incomplete {
        /// The provider's reason, as it names it (`max_tokens`, `refusal`,
        /// `length`, `content_filter`, ...).
        reason: String,
        /// What the call cost, as far as the provider said before stopping.
        usage: Usage,
    },
    /// What came isn't what the protocol says comes.
    #[error("unexpected data from the provider")]
    Malformed(#[source] Cause),
    /// The model wrote its reasoning as its answer, under a heading such
    /// as `Thinking Process:`, instead of thinking first. None of it was
    /// given out as text.
    #[error("the model wrote its reasoning as its answer")]
    Aloud,
}

impl Error {
    /// Whether the same request might succeed if sent again.
    #[must_use]
    pub fn is_retryable(&self) -> bool {
        match self {
            Self::Connect(_) | Self::Idle(_) | Self::Body(_) | Self::Truncated | Self::Aloud => {
                true
            }
            Self::Status { status, .. } => matches!(status, 408 | 409 | 425 | 429 | 500..=599),
            Self::Provider { code, .. } => [
                "server_error",
                // Anthropic's 500.
                "api_error",
                "rate_limit",
                "overloaded",
                "unavailable",
                "timeout",
            ]
            .iter()
            .any(|transient| code.contains(transient)),
            Self::Unsupported(_) | Self::Incomplete { .. } | Self::Malformed(_) => false,
        }
    }

    /// What the failed call cost, where the provider said: only a response
    /// that came to its end, [`Error::Incomplete`], has a full count.
    #[must_use]
    pub fn usage(&self) -> Option<Usage> {
        match self {
            Self::Incomplete { usage, .. } => Some(*usage),
            _ => None,
        }
    }

    pub(crate) fn malformed(cause: impl Into<Cause>) -> Self {
        Self::Malformed(cause.into())
    }

    /// From an error object as providers send it, inside a stream or as a
    /// response body: `{code, message}` or `{type, message}`, possibly
    /// wrapped in `error`.
    #[must_use]
    pub fn provider(error: &serde_json::Value) -> Self {
        let error = error
            .get("error")
            .filter(|e| e.is_object())
            .unwrap_or(error);
        let field = |name: &str| match &error[name] {
            serde_json::Value::String(text) => text.clone(),
            serde_json::Value::Null => String::new(),
            other => other.to_string(),
        };
        let code = Some(field("code"))
            .filter(|code| !code.is_empty())
            .unwrap_or_else(|| field("type"));
        Self::Provider {
            code,
            message: field("message"),
        }
    }
}
