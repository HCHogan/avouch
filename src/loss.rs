//! What a request's lowering leaves out or puts something else in place
//! of. A codec refuses only what its API would refuse; the rest it lowers
//! as best it can, and says here what didn't go as it was.

use crate::{Item, ItemKind, Part, Protocol, Request, Source};

/// Something of a request its body doesn't carry as it was. `item` is an
/// index into [`Request::items`], `after` a breakpoint's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Loss {
    /// Reasoning another model wrote, or one without the provider data to
    /// replay it: left out. Expected whenever the model changes.
    Reasoning {
        /// The reasoning item.
        item: usize,
    },
    /// Provider data from another model, such as a signature on a tool
    /// call or a message's id: left out, and the item went without it.
    Opaque {
        /// The item.
        item: usize,
    },
    /// A video, which the protocol takes none of: its placeholder went
    /// instead.
    Video {
        /// The item it is a part of.
        item: usize,
    },
    /// A tool call's arguments that aren't a JSON object, as when the call
    /// was cut off: an empty object went instead.
    Arguments {
        /// The tool call.
        item: usize,
    },
    /// A breakpoint that marks nothing: what it ends can't carry a mark.
    Breakpoint {
        /// The item it is after.
        after: usize,
    },
}

/// A request's body, and what of the request it doesn't carry as it was.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lowered {
    /// The JSON posted.
    pub body: Vec<u8>,
    /// In the order of the items.
    pub losses: Vec<Loss>,
}

/// What every protocol leaves out alike: reasoning and provider data that
/// aren't `protocol`'s from the request's model, which they replay only
/// to it.
pub(crate) fn foreign(request: &Request<'_>, protocol: Protocol) -> Vec<Loss> {
    let source = Source {
        protocol,
        model: request.model.to_owned(),
    };
    let mut losses = Vec::new();
    for (item, it) in request.items.iter().enumerate() {
        let ours = it.opaque_from(&source).is_some();
        match it.kind {
            ItemKind::Reasoning { .. } if !ours => losses.push(Loss::Reasoning { item }),
            _ if it.opaque.is_some() && !ours => losses.push(Loss::Opaque { item }),
            _ => {}
        }
    }
    losses
}

/// The videos of a request, for a protocol that takes none.
pub(crate) fn videos(items: &[Item], losses: &mut Vec<Loss>) {
    for (item, it) in items.iter().enumerate() {
        let parts = match &it.kind {
            ItemKind::User { parts } | ItemKind::ToolResult { parts, .. } => parts.as_slice(),
            _ => &[],
        };
        if parts.iter().any(|part| matches!(part, Part::Video { .. })) {
            losses.push(Loss::Video { item });
        }
    }
}

/// Losses in the order of the items they are of.
pub(crate) fn sort(losses: &mut [Loss]) {
    losses.sort_by_key(|loss| match *loss {
        Loss::Reasoning { item }
        | Loss::Opaque { item }
        | Loss::Video { item }
        | Loss::Arguments { item }
        | Loss::Breakpoint { after: item } => item,
    });
}

#[cfg(test)]
mod tests;
