//! What comes back: deltas while the response streams, then the items it
//! came to and what it cost.

use std::time::Duration;

use serde::{Deserialize, Serialize};

use crate::Item;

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

/// A piece of the response as it streams.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Delta {
    /// Text the model writes for the reader.
    Text(String),
    /// Reasoning, where the provider lets it be read.
    Reasoning(String),
}

/// One model call's result.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Output {
    /// What the model produced, in order, each with its source.
    pub items: Vec<Item>,
    /// What it cost.
    pub usage: Usage,
}

/// Tokens as the provider counted them, in common terms.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Usage {
    /// The whole input, whether read from the cache, written to it or
    /// neither.
    pub input: u32,
    /// Of the input, what was read from the cache.
    pub cache_read: u32,
    /// Of the input, what was written to the cache, where the provider
    /// says.
    pub cache_write: Option<u32>,
    /// The output, reasoning included.
    pub output: u32,
    /// Of the output, the reasoning, where the provider says.
    pub reasoning: Option<u32>,
}
