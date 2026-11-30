//! Which message each item's blocks go into, worked out from what each
//! item is alone: its role, how many blocks it makes, and the id of a call
//! or a result. Items of one role in a row share a message, and a request
//! whose tool results aren't where the API takes them is refused. It is
//! written in the part of Rust that Aeneas translates to Lean, so that
//! what it does can be proven there (see `verify/`): loops over indices
//! with flags rather than `break` or an early `return`, no closures or
//! iterator adapters, and no derived trait methods but `Clone`'s and
//! `PartialEq`'s.

#![expect(
    clippy::vec_init_then_push,
    reason = "Aeneas translates no `vec!`, which goes through a boxed slice"
)]

use super::marks::End;

/// Where an item goes.
#[derive(Clone, Copy)]
pub(super) enum Role {
    System,
    User,
    Assistant,
}

/// Whether an item's block is a tool call or a result.
#[derive(Clone, Copy)]
pub(super) enum Tool {
    No,
    Call,
    /// A result, which answers a call. Not `Result`, which in Lean would
    /// hide Aeneas's `Result` in the enum's namespace.
    Answer,
}

/// What of an item its place depends on.
pub(super) struct Shape {
    pub(super) role: Role,
    /// How many blocks it makes.
    pub(super) blocks: usize,
    pub(super) tool: Tool,
    /// The call's id, of a call or a result.
    pub(super) id: Vec<u8>,
}

pub(super) struct Message {
    /// A user message rather than the assistant's.
    pub(super) user: bool,
    /// The items whose blocks it holds, in order.
    pub(super) items: Vec<usize>,
    /// How many blocks it holds.
    pub(super) blocks: usize,
}

pub(super) struct Layout {
    /// Where each item's last block went, or the last block before it,
    /// for an item with none.
    pub(super) ends: Vec<Option<End>>,
    // After `ends`, and named otherwise where it is a variable: in Lean,
    // `messages` would hide the namespace of that name.
    pub(super) messages: Vec<Message>,
}

/// Why the API would refuse the request: the item at fault.
#[derive(Clone, Copy)]
pub(super) enum Refused {
    /// A call with no result at the start of the next message.
    Unanswered(usize),
    /// A result with no call in the message before.
    Unasked(usize),
    /// A result after what isn't one in its message.
    Late(usize),
}

/// Where the items' blocks go.
pub(super) fn layout(shapes: &[Shape]) -> Layout {
    let mut system = 0;
    let mut msgs: Vec<Message> = Vec::new();
    let mut ends: Vec<Option<End>> = Vec::new();
    let mut i = 0;
    while i < shapes.len() {
        let blocks = shapes[i].blocks;
        let end = match shapes[i].role {
            Role::System => {
                system += blocks;
                if system > 0 {
                    Some(End::System(system - 1))
                } else {
                    None
                }
            }
            Role::User => place(&mut msgs, &ends, true, i, blocks),
            Role::Assistant => place(&mut msgs, &ends, false, i, blocks),
        };
        ends.push(end);
        i += 1;
    }
    Layout {
        ends,
        messages: msgs,
    }
}

/// Puts item `i`'s blocks in the last message if it is the role's, or else
/// in a new one; returns where the last of them went.
fn place(
    msgs: &mut Vec<Message>,
    ends: &[Option<End>],
    user: bool,
    i: usize,
    blocks: usize,
) -> Option<End> {
    if blocks == 0 {
        return last(ends);
    }
    join(msgs, user, i, blocks);
    let m = msgs.len() - 1;
    Some(End::Message(m, msgs[m].blocks - 1))
}

fn join(msgs: &mut Vec<Message>, user: bool, i: usize, blocks: usize) {
    let n = msgs.len();
    if n > 0 && msgs[n - 1].user == user {
        add(&mut msgs[n - 1], i, blocks);
    } else {
        let mut items = Vec::new();
        items.push(i);
        msgs.push(Message {
            user,
            items,
            blocks,
        });
    }
}

fn add(message: &mut Message, i: usize, blocks: usize) {
    message.items.push(i);
    message.blocks += blocks;
}

fn last(ends: &[Option<End>]) -> Option<End> {
    if ends.is_empty() {
        None
    } else {
        ends[ends.len() - 1]
    }
}

/// Whether each call is answered at the start of the next message, and
/// each result answers a call in the message before.
pub(super) fn check(shapes: &[Shape], msgs: &[Message]) -> Result<(), Refused> {
    let mut refused = None;
    let mut m = 0;
    while refused.is_none() && m < msgs.len() {
        refused = check_message(shapes, msgs, m);
        m += 1;
    }
    match refused {
        Some(refused) => Err(refused),
        None => Ok(()),
    }
}

fn check_message(shapes: &[Shape], msgs: &[Message], m: usize) -> Option<Refused> {
    let lead = leading(shapes, &msgs[m]);
    let mut refused = None;
    let mut j = 0;
    while refused.is_none() && j < msgs[m].items.len() {
        refused = check_item(shapes, msgs, m, j, lead);
        j += 1;
    }
    refused
}

/// Whether the `j`th item of message `m` is where the API takes it, given
/// that the message opens with `lead` results.
fn check_item(
    shapes: &[Shape],
    msgs: &[Message],
    m: usize,
    j: usize,
    lead: usize,
) -> Option<Refused> {
    let i = msgs[m].items[j];
    // Copied out first: Aeneas matches only on what isn't borrowed.
    let tool = shapes[i].tool;
    match tool {
        Tool::No => None,
        Tool::Call => answered(shapes, msgs, m, i),
        Tool::Answer => {
            if j >= lead {
                Some(Refused::Late(i))
            } else {
                asked(shapes, msgs, m, i)
            }
        }
    }
}

/// Whether the call, item `i` in message `m`, is answered at the start of
/// the next message.
fn answered(shapes: &[Shape], msgs: &[Message], m: usize, i: usize) -> Option<Refused> {
    if m + 1 < msgs.len() && answers(shapes, &msgs[m + 1], &shapes[i].id) {
        None
    } else {
        Some(Refused::Unanswered(i))
    }
}

/// Whether the result, item `i` in message `m`, answers a call in the
/// message before.
fn asked(shapes: &[Shape], msgs: &[Message], m: usize, i: usize) -> Option<Refused> {
    if m > 0 && calls(shapes, &msgs[m - 1], &shapes[i].id) {
        None
    } else {
        Some(Refused::Unasked(i))
    }
}

/// How many of the message's items are results before any that isn't.
fn leading(shapes: &[Shape], message: &Message) -> usize {
    let mut j = 0;
    while j < message.items.len() && is_result(shapes[message.items[j]].tool) {
        j += 1;
    }
    j
}

fn is_result(tool: Tool) -> bool {
    match tool {
        Tool::Answer => true,
        Tool::No | Tool::Call => false,
    }
}

fn is_call(tool: Tool) -> bool {
    match tool {
        Tool::Call => true,
        Tool::No | Tool::Answer => false,
    }
}

/// Whether a result at the start of `message` answers the call `id`.
fn answers(shapes: &[Shape], message: &Message, id: &[u8]) -> bool {
    let lead = leading(shapes, message);
    let mut found = false;
    let mut j = 0;
    while !found && j < lead {
        found = same(&shapes[message.items[j]].id, id);
        j += 1;
    }
    found
}

/// Whether `message` makes the call `id`.
fn calls(shapes: &[Shape], message: &Message, id: &[u8]) -> bool {
    let mut found = false;
    let mut j = 0;
    while !found && j < message.items.len() {
        let shape = &shapes[message.items[j]];
        found = is_call(shape.tool) && same(&shape.id, id);
        j += 1;
    }
    found
}

fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while same && i < a.len() {
        same = a[i] == b[i];
        i += 1;
    }
    same
}
