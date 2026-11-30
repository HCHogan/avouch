//! A request, as the caller states it: the items, the tools, where the
//! prefix stays the same, and the settings. A codec lowers it to its wire.

use std::any::{Any, TypeId};
use std::fmt;
use std::sync::Arc;

use serde_json::value::RawValue;

use crate::Item;

/// One model call's input.
#[derive(Clone, Debug)]
pub struct Request<'a> {
    /// The id sent to the API.
    pub model: &'a str,
    /// The conversation so far.
    pub items: &'a [Item],
    /// The tools it may call.
    pub tools: &'a [Tool],
    /// Where the prefix that stays the same from call to call ends. A
    /// protocol that caches only where told (Anthropic's, NInfer's) marks
    /// them; others ignore them.
    pub breakpoints: &'a [Breakpoint],
    /// Settings every protocol understands.
    pub options: Options,
    /// Settings of one protocol's, by their type, such as
    /// [`crate::messages::Settings`]. A codec reads its own and ignores the
    /// rest.
    pub ext: Extensions,
}

impl<'a> Request<'a> {
    /// A request for `model` with these items, and nothing else set.
    #[must_use]
    pub fn new(model: &'a str, items: &'a [Item]) -> Self {
        Self {
            model,
            items,
            tools: &[],
            breakpoints: &[],
            options: Options::default(),
            ext: Extensions::default(),
        }
    }
}

/// A tool the model may call.
#[derive(Clone, Debug)]
pub struct Tool {
    /// Its name.
    pub name: String,
    /// What it does, for the model.
    pub description: String,
    /// Its parameters' JSON Schema, sent as it is written.
    pub parameters: Box<RawValue>,
}

impl Tool {
    /// A tool whose parameters' schema is `schema`.
    ///
    /// # Errors
    ///
    /// If `schema` isn't JSON.
    pub fn new(
        name: impl Into<String>,
        description: impl Into<String>,
        schema: &str,
    ) -> Result<Self, serde_json::Error> {
        Ok(Self {
            name: name.into(),
            description: description.into(),
            parameters: RawValue::from_string(schema.to_owned())?,
        })
    }
}

/// The end of a stretch of the request that stays the same: the prefix up
/// to and including the item at `after` is worth caching for `ttl`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Breakpoint {
    /// The index of the last item of the stretch.
    pub after: usize,
    /// How long it should be kept.
    pub ttl: Ttl,
}

/// How long a cached prefix should be kept, where the provider lets the
/// caller say.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ttl {
    /// The provider's own lifetime: five minutes at Anthropic.
    #[default]
    Short,
    /// An hour, for twice the price of writing it at Anthropic.
    Hour,
}

/// Settings every protocol understands, each in its own words.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Options {
    /// How hard the model thinks, as the provider spells it (`low`,
    /// `high`, `xhigh`, …); the model's own default without one.
    pub effort: Option<String>,
    /// The most it writes, reasoning included.
    pub max_output: Option<u32>,
    /// The sampling temperature.
    pub temperature: Option<f64>,
    /// The nucleus sampling cut-off.
    pub top_p: Option<f64>,
    /// What the call is part of, so that a provider or a gateway keeps such
    /// calls on one cache: an `X-Session-Id` header, and in Responses
    /// `prompt_cache_key`.
    pub session: Option<String>,
    /// What is said where a protocol can't show what a part is.
    pub placeholders: Placeholders,
}

/// Text a codec puts in place of what its protocol can't carry. `{n}` is
/// replaced with a number where one is said.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placeholders {
    /// Where a video was, for a protocol or a model that takes none.
    pub no_video: String,
    /// In a Chat tool result, where a picture was, which follows in a user
    /// message: `{n}` is its number there.
    pub picture_below: String,
    /// The same for a video.
    pub video_below: String,
    /// The label before a picture in that user message.
    pub picture: String,
    /// The label before a video in it.
    pub video: String,
}

impl Default for Placeholders {
    fn default() -> Self {
        Self {
            no_video: "[a video was here, which this model can't watch]".into(),
            picture_below: "[picture {n}, below]".into(),
            video_below: "[video {n}, below]".into(),
            picture: "[picture {n}]".into(),
            video: "[video {n}]".into(),
        }
    }
}

impl Placeholders {
    pub(crate) fn numbered(template: &str, n: usize) -> String {
        template.replace("{n}", &n.to_string())
    }
}

/// Values by their type: one protocol's settings, which only its codec
/// reads.
#[derive(Clone, Default)]
pub struct Extensions(Vec<(TypeId, Arc<dyn Any + Send + Sync>)>);

impl Extensions {
    /// Sets the value of `T`'s type, replacing any there was.
    pub fn insert<T: Any + Send + Sync>(&mut self, value: T) {
        let id = TypeId::of::<T>();
        self.0.retain(|(have, _)| *have != id);
        self.0.push((id, Arc::new(value)));
    }

    /// The value of `T`'s type, if one was set.
    #[must_use]
    pub fn get<T: Any + Send + Sync>(&self) -> Option<&T> {
        let id = TypeId::of::<T>();
        self.0
            .iter()
            .find(|(have, _)| *have == id)
            .and_then(|(_, value)| value.downcast_ref())
    }

    /// With `value` set.
    #[must_use]
    pub fn with<T: Any + Send + Sync>(mut self, value: T) -> Self {
        self.insert(value);
        self
    }
}

/// By how many values it holds: their types aren't `Debug`.
impl fmt::Debug for Extensions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Extensions").field(&self.0.len()).finish()
    }
}
