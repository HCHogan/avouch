//! What a model is shown and what it says: a conversation is a list of
//! items. Items are neutral and typed; what a provider adds for itself
//! travels along untouched in [`Item::opaque`], and goes back to the model
//! that produced it exactly as it came.

use std::fmt;
use std::sync::Arc;

use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::Value;

/// One thing the model is shown or says.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Item {
    /// What it is.
    pub kind: ItemKind,
    /// For what a model produced: which protocol and model. A codec sends
    /// `opaque` back only to the same source, and drops it for any other.
    pub source: Option<Source>,
    /// What the provider sent that the item doesn't model, such as signed
    /// or encrypted reasoning, kept as it came. Written only when there is
    /// some, so that a `null` there reads back as itself.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    pub opaque: Option<Value>,
}

/// A field that is there, whatever its value, `null` included.
fn present<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<Value>, D::Error> {
    Value::deserialize(deserializer).map(Some)
}

impl Item {
    /// An item the caller wrote, not a model.
    #[must_use]
    pub fn new(kind: ItemKind) -> Self {
        Self {
            kind,
            source: None,
            opaque: None,
        }
    }

    /// A system prompt.
    #[must_use]
    pub fn system(text: impl Into<String>) -> Self {
        Self::new(ItemKind::System { text: text.into() })
    }

    /// A user message of text alone.
    #[must_use]
    pub fn user(text: impl Into<String>) -> Self {
        Self::new(ItemKind::User {
            parts: vec![Part::text(text)],
        })
    }

    /// The provider's own data, if this item came from `source`.
    #[must_use]
    pub fn opaque_from(&self, source: &Source) -> Option<&Value> {
        self.opaque
            .as_ref()
            .filter(|_| self.source.as_ref() == Some(source))
    }
}

/// The kinds of item.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum ItemKind {
    /// The system prompt, or a part of it.
    System {
        /// What it says.
        text: String,
    },
    /// What the user, or the program on their behalf, shows the model.
    /// Its parts follow one another with nothing between them.
    User {
        /// Text, pictures and videos, in order.
        parts: Vec<Part>,
    },
    /// What the model wrote.
    Assistant {
        /// As it wrote it.
        text: String,
    },
    /// The model's reasoning: what of it can be read, if anything; the rest
    /// is in `opaque`.
    Reasoning {
        /// A readable summary or the reasoning itself, as the provider gives.
        text: Option<String>,
    },
    /// A tool call the model wrote.
    ToolCall(ToolCall),
    /// What a tool call came to. Its text parts are lines, joined by a
    /// newline where the protocol takes text alone.
    ToolResult {
        /// The id of the call it answers.
        call: String,
        /// Text, pictures and videos, in order.
        parts: Vec<Part>,
        /// Whether the tool failed.
        #[serde(default)]
        error: bool,
    },
}

/// A tool call as the model wrote it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolCall {
    /// The provider's id for the call.
    pub id: String,
    /// The tool it names.
    pub name: String,
    /// The arguments: JSON text as the model wrote it, which may not be
    /// valid when the model was cut off.
    pub arguments: String,
}

/// A piece of what a user item or a tool result shows.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum Part {
    /// Text.
    Text {
        /// What it says.
        text: String,
    },
    /// A picture.
    Image {
        /// Its file.
        media: Media,
    },
    /// A video, for the models that watch them.
    Video {
        /// Its file.
        media: Media,
    },
}

impl Part {
    /// A text part.
    #[must_use]
    pub fn text(text: impl Into<String>) -> Self {
        Self::Text { text: text.into() }
    }
}

/// A file a part shows: its type and its bytes, shared rather than copied.
/// It goes out base64'd as the body is written.
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Media {
    /// Such as `image/png`.
    pub mime: String,
    /// The file.
    #[serde(serialize_with = "base64_out", deserialize_with = "base64_in")]
    pub data: Arc<[u8]>,
}

/// By its type and size: the bytes are of no use in a log.
impl fmt::Debug for Media {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Media")
            .field("mime", &self.mime)
            .field("bytes", &self.data.len())
            .finish()
    }
}

fn base64_out<S: Serializer>(data: &Arc<[u8]>, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_str(&base64::display::Base64Display::new(data, &STANDARD))
}

fn base64_in<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Arc<[u8]>, D::Error> {
    let text = String::deserialize(deserializer)?;
    STANDARD
        .decode(text)
        .map(Arc::from)
        .map_err(serde::de::Error::custom)
}

/// Which model said something, and in which protocol.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Source {
    /// How it is spoken to.
    pub protocol: Protocol,
    /// The id sent to the API.
    pub model: String,
}

/// A wire protocol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum Protocol {
    /// OpenAI's Responses.
    Responses,
    /// Chat Completions, as OpenAI and the many servers that copy it speak it.
    Chat,
    /// Anthropic's Messages.
    Messages,
}

#[cfg(test)]
mod tests;
