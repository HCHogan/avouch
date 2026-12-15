#![doc = include_str!("../README.md")]

mod codec;
mod error;
mod feed;
mod item;
mod loss;
mod output;
mod request;

pub mod chat;
pub mod messages;
pub mod responses;

#[cfg(feature = "http")]
pub mod http;

pub use codec::{Codec, Parser};
pub use error::{Cause, Error};
pub use feed::Feed;
pub use item::{Item, ItemKind, Media, Part, Protocol, Source, ToolCall};
pub use loss::{Loss, Lowered};
pub use output::{Delta, Output, Timing, Usage};
pub use request::{Breakpoint, Extensions, Options, Placeholders, Request, Tool, Ttl};

use std::borrow::Cow;
use std::fmt;

use base64::display::Base64Display;
use base64::engine::general_purpose::STANDARD;
use serde::{Serialize, Serializer};

/// Texts joined as they are written, not into a string first.
struct Joined<T>(Vec<T>, &'static str);

impl<T: AsRef<str>> fmt::Display for Joined<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (n, text) in self.0.iter().enumerate() {
            if n > 0 {
                f.write_str(self.1)?;
            }
            f.write_str(text.as_ref())?;
        }
        Ok(())
    }
}

impl<T: AsRef<str>> Serialize for Joined<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

/// A file as base64, encoded as the body is written.
struct Base64<'a>(&'a [u8]);

impl Serialize for Base64<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(&Base64Display::new(self.0, &STANDARD))
    }
}

/// A file as its data URL.
struct DataUrl<'a>(&'a Media);

impl Serialize for DataUrl<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let Media { mime, data } = self.0;
        let base64 = Base64Display::new(data, &STANDARD);
        serializer.collect_str(&format_args!("data:{mime};base64,{base64}"))
    }
}

/// The texts of `parts`, if they are all text; otherwise None.
fn texts(parts: &[Part]) -> Option<Vec<&str>> {
    parts
        .iter()
        .map(|part| match part {
            Part::Text { text } => Some(text.as_str()),
            Part::Image { .. } | Part::Video { .. } => None,
        })
        .collect()
}

/// A user item's text, when it is all text: borrowed when it is one part.
fn plain_user(parts: &[Part]) -> Option<Cow<'_, str>> {
    let texts = texts(parts)?;
    Some(match texts.as_slice() {
        [one] => Cow::Borrowed(*one),
        _ => Cow::Owned(texts.concat()),
    })
}

/// The JSON a body is, or the reason it can't be written.
fn json(body: &impl Serialize) -> Result<Vec<u8>, Error> {
    serde_json::to_vec(body).map_err(|error| Error::Unsupported(error.to_string()))
}

/// Usage counts as providers give them: numbers, possibly missing.
fn count(value: &serde_json::Value) -> u32 {
    u32::try_from(value.as_u64().unwrap_or(0)).unwrap_or(u32::MAX)
}

/// A count the provider may leave out.
fn maybe_count(value: &serde_json::Value) -> Option<u32> {
    value.as_u64().map(|n| u32::try_from(n).unwrap_or(u32::MAX))
}
