//! Anthropic's Messages API.
//!
//! Thinking blocks come back signed, and are kept raw in `opaque` and
//! replayed unchanged; text and tool calls are rebuilt from their items, a
//! call's input as the model wrote it. Items of one role in a row go into
//! one message, as the API would join them anyway. A request is refused
//! before it is sent if a tool call isn't answered at the start of the
//! next message, or a result there answers no call in the one before, as
//! the API would refuse it.
//!
//! Anthropic caches a prefix only up to a block marked for it, at most
//! four marks a request, each looking back at most 20 blocks for an entry.
//! Each of the request's [`Breakpoint`]s becomes a mark on the last block
//! of its item, or of the nearest item before it that has one. A request
//! that would break the API's rules for marks is refused before it is
//! sent: more than four, or one kept for an hour after one kept for five
//! minutes.
//!
//! [`Breakpoint`]: crate::Breakpoint

mod layout;
mod marks;

pub use marks::MAX_MARKS;

use std::borrow::Cow;
use std::collections::BTreeMap;

use serde::Serialize;
use serde_json::value::RawValue;
use serde_json::{Map, Value};
use tracing::warn;

use layout::{Role, Shape};
use marks::{End, Mark, Refused};

use crate::{
    Base64, Codec, Delta, Error, Item, ItemKind, Joined, Loss, Lowered, Media, Output, Part,
    Protocol, Request, Source, ToolCall, Ttl, Usage, count, json, loss, texts,
};

/// The version of Anthropic's API that this is written to; what is newer
/// comes by `anthropic-beta` headers, in [`Settings::betas`].
pub const ANTHROPIC_VERSION: &str = "2023-06-01";
/// The output limit when the request sets none, since the API requires
/// one: every current Claude model writes at least this much.
pub const MAX_TOKENS: u32 = 32_000;

/// The Messages protocol.
#[derive(Clone, Copy, Debug, Default)]
pub struct Messages;

/// Messages' own settings, in [`Request::ext`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Settings {
    /// How thinking is shown, when the request sets an effort:
    /// `summarized` without one.
    pub thinking_display: Option<String>,
    /// Sent as `anthropic-beta`, joined by commas.
    pub betas: Vec<String>,
}

impl Codec for Messages {
    fn protocol(&self) -> Protocol {
        Protocol::Messages
    }

    fn path(&self) -> &'static str {
        "messages"
    }

    fn headers(&self, key: Option<&str>, request: &Request<'_>) -> Vec<(&'static str, String)> {
        let mut headers = vec![("anthropic-version", ANTHROPIC_VERSION.to_owned())];
        headers.extend(key.map(|key| ("x-api-key", key.to_owned())));
        if let Some(settings) = request.ext.get::<Settings>()
            && !settings.betas.is_empty()
        {
            headers.push(("anthropic-beta", settings.betas.join(",")));
        }
        headers
    }

    fn body(&self, request: &Request<'_>) -> Result<Lowered, Error> {
        let mut losses = loss::foreign(request, Protocol::Messages);
        loss::videos(request.items, &mut losses);
        let body = json(&body(request, &mut losses)?)?;
        loss::sort(&mut losses);
        Ok(Lowered { body, losses })
    }

    fn parser(&self, model: &str) -> Box<dyn crate::Parser> {
        Box::new(Parser::new(model))
    }
}

#[derive(Serialize)]
struct Body<'a> {
    model: &'a str,
    max_tokens: u32,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    system: Vec<Typed<'a>>,
    messages: Vec<Message<'a>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tools: Vec<Tool<'a>>,
    stream: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    thinking: Option<Thinking<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    output_config: Option<OutputConfig<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    temperature: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    top_p: Option<f64>,
}

#[derive(Serialize)]
struct Message<'a> {
    role: &'static str,
    content: Vec<Block<'a>>,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Block<'a> {
    /// As the provider sent it.
    Raw(&'a Value),
    Typed(Typed<'a>),
}

#[derive(Serialize)]
#[serde(tag = "type", rename_all = "snake_case")]
enum Typed<'a> {
    Text {
        text: Cow<'a, str>,
        #[serde(skip_serializing_if = "Option::is_none")]
        cache_control: Option<Cache>,
    },
    Image {
        source: ImageSource<'a>,
        #[serde(skip_serializing_if = "Option::is_none")]
        cache_control: Option<Cache>,
    },
    ToolUse {
        id: &'a str,
        name: &'a str,
        input: &'a RawValue,
        #[serde(skip_serializing_if = "Option::is_none")]
        cache_control: Option<Cache>,
    },
    ToolResult {
        tool_use_id: &'a str,
        content: Content<'a>,
        #[serde(skip_serializing_if = "std::ops::Not::not")]
        is_error: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        cache_control: Option<Cache>,
    },
}

#[derive(Serialize)]
#[serde(untagged)]
enum Content<'a> {
    Lines(Joined<&'a str>),
    Blocks(Vec<Typed<'a>>),
}

#[derive(Serialize)]
struct ImageSource<'a> {
    #[serde(rename = "type")]
    kind: &'static str,
    media_type: &'a str,
    data: Base64<'a>,
}

/// A cache mark: the prefix up to the block it is on is kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
struct Cache {
    #[serde(rename = "type")]
    kind: &'static str,
    /// Five minutes when left out.
    #[serde(skip_serializing_if = "Option::is_none")]
    ttl: Option<&'static str>,
}

impl Cache {
    fn new(ttl: Ttl) -> Self {
        let ttl = match ttl {
            Ttl::Short => None,
            Ttl::Hour => Some("1h"),
        };
        Self {
            kind: "ephemeral",
            ttl,
        }
    }
}

#[derive(Serialize)]
struct Thinking<'a> {
    #[serde(rename = "type")]
    kind: &'static str,
    display: &'a str,
}

#[derive(Serialize)]
struct OutputConfig<'a> {
    effort: &'a str,
}

#[derive(Serialize)]
struct Tool<'a> {
    name: &'a str,
    description: &'a str,
    input_schema: &'a RawValue,
}

fn body<'a>(request: &'a Request<'a>, losses: &mut Vec<Loss>) -> Result<Body<'a>, Error> {
    let source = Source {
        protocol: Protocol::Messages,
        model: request.model.to_owned(),
    };
    let no_video = request.options.placeholders.no_video.as_str();
    let mut system = Vec::new();
    let mut shapes = Vec::with_capacity(request.items.len());
    let mut made: Vec<Vec<Block<'a>>> = Vec::with_capacity(request.items.len());
    for (index, item) in request.items.iter().enumerate() {
        // Thinking from another model means nothing to this one.
        let raw = item.opaque_from(&source);
        let (role, tool, blocks): (_, _, Vec<Block<'a>>) = match &item.kind {
            ItemKind::System { text } => {
                let block = text_block(text.into());
                let shape = Shape {
                    role: Role::System,
                    blocks: usize::from(block.is_some()),
                    tool: layout::Tool::No,
                    id: Vec::new(),
                };
                system.extend(block);
                shapes.push(shape);
                made.push(Vec::new());
                continue;
            }
            ItemKind::User { parts } => (Role::User, None, blocks(parts, no_video)),
            ItemKind::Assistant { text } => (
                Role::Assistant,
                None,
                text_block(text.into())
                    .map(Block::Typed)
                    .into_iter()
                    .collect(),
            ),
            ItemKind::Reasoning { .. } => (
                Role::Assistant,
                None,
                raw.map(Block::Raw).into_iter().collect(),
            ),
            ItemKind::ToolCall(call) => {
                if is_object(&call.arguments).is_none() {
                    losses.push(Loss::Arguments { item: index });
                }
                (
                    Role::Assistant,
                    Some((layout::Tool::Call, call.id.as_str())),
                    vec![tool_use(call)],
                )
            }
            ItemKind::ToolResult { call, parts, error } => (
                Role::User,
                Some((layout::Tool::Answer, call.as_str())),
                vec![tool_result(call, parts, *error, no_video)],
            ),
        };
        let (tool, id) = tool.unwrap_or((layout::Tool::No, ""));
        shapes.push(Shape {
            role,
            blocks: blocks.len(),
            tool,
            id: id.as_bytes().to_vec(),
        });
        made.push(blocks);
    }
    let layout = layout::layout(&shapes);
    layout::check(&shapes, &layout.messages).map_err(|refused| {
        Error::Unsupported(match refused {
            layout::Refused::Unanswered(item) => {
                format!("item {item}, a tool call, has no result at the start of the next message")
            }
            layout::Refused::Unasked(item) => {
                format!("item {item}, a tool result, answers no call in the message before")
            }
            layout::Refused::Late(item) => {
                format!("item {item}, a tool result, comes after what isn't one in its message")
            }
        })
    })?;
    let mut messages = Vec::with_capacity(layout.messages.len());
    for message in &layout.messages {
        let mut content = Vec::with_capacity(message.blocks);
        for &item in &message.items {
            content.append(&mut made[item]);
        }
        messages.push(Message {
            role: if message.user { "user" } else { "assistant" },
            content,
        });
    }
    let ends = layout.ends;
    mark(request, &ends, &mut system, &mut messages, losses)?;

    let tools: Vec<Tool<'_>> = request
        .tools
        .iter()
        .map(|tool| Tool {
            name: &tool.name,
            description: &tool.description,
            input_schema: &tool.parameters,
        })
        .collect();
    let options = &request.options;
    let effort = options.effort.as_deref();
    let display = request
        .ext
        .get::<Settings>()
        .and_then(|settings| settings.thinking_display.as_deref())
        .unwrap_or("summarized");
    Ok(Body {
        model: request.model,
        max_tokens: options.max_output.unwrap_or(MAX_TOKENS),
        system,
        messages,
        tools,
        stream: true,
        thinking: effort.map(|_| Thinking {
            kind: "adaptive",
            display,
        }),
        output_config: effort.map(|effort| OutputConfig { effort }),
        temperature: options.temperature,
        top_p: options.top_p,
    })
}

/// Puts the request's breakpoints on the blocks they end at, one mark a
/// block, the longer-lived where two meet; see [`marks::marks`].
fn mark<'a>(
    request: &Request<'_>,
    ends: &[Option<End>],
    system: &mut [Typed<'a>],
    messages: &mut [Message<'a>],
    losses: &mut Vec<Loss>,
) -> Result<(), Error> {
    let marks = marks::marks(request.breakpoints, ends).map_err(|refused| {
        Error::Unsupported(match refused {
            Refused::Beyond(after) => {
                format!("a breakpoint after item {after}, of {}", ends.len())
            }
            Refused::TooMany(count) => {
                format!("{count} cache marks, and Messages takes at most {MAX_MARKS}")
            }
            Refused::HourAfterShort => {
                "a mark kept for an hour after one kept for five minutes".into()
            }
        })
    })?;
    // What a breakpoint ends that can't carry a mark: nothing, at the
    // request's start, or a thinking block.
    for breakpoint in request.breakpoints {
        let unmarked = match ends[breakpoint.after] {
            None => true,
            Some(End::System(_)) => false,
            Some(End::Message(message, block)) => {
                matches!(messages[message].content[block], Block::Raw(_))
            }
        };
        if unmarked {
            losses.push(Loss::Breakpoint {
                after: breakpoint.after,
            });
        }
    }
    for Mark { end, hour } in marks {
        let block = match end {
            End::System(block) => &mut system[block],
            End::Message(message, block) => match &mut messages[message].content[block] {
                Block::Typed(typed) => typed,
                // A thinking block can't be marked; the prefix before it
                // is cached by the next mark.
                Block::Raw(_) => continue,
            },
        };
        block.mark(Cache::new(if hour { Ttl::Hour } else { Ttl::Short }));
    }
    Ok(())
}

impl Typed<'_> {
    fn mark(&mut self, cache: Cache) {
        let (Self::Text { cache_control, .. }
        | Self::Image { cache_control, .. }
        | Self::ToolUse { cache_control, .. }
        | Self::ToolResult { cache_control, .. }) = self;
        *cache_control = Some(cache);
    }
}

/// A text block, unless the text is blank, which the API refuses.
fn text_block(text: Cow<'_, str>) -> Option<Typed<'_>> {
    (!text.trim().is_empty()).then_some(Typed::Text {
        text,
        cache_control: None,
    })
}

fn blocks<'a>(parts: &'a [Part], no_video: &'a str) -> Vec<Block<'a>> {
    parts
        .iter()
        .filter_map(|part| typed(part, no_video))
        .map(Block::Typed)
        .collect()
}

/// A part's block: text, or a picture's bytes.
fn typed<'a>(part: &'a Part, no_video: &'a str) -> Option<Typed<'a>> {
    match part {
        Part::Text { text } => text_block(text.into()),
        Part::Image { media } => Some(image(media)),
        // Messages takes no video.
        Part::Video { .. } => text_block(no_video.into()),
    }
}

fn image(media: &Media) -> Typed<'_> {
    Typed::Image {
        source: ImageSource {
            kind: "base64",
            media_type: &media.mime,
            data: Base64(&media.data),
        },
        cache_control: None,
    }
}

fn tool_use(call: &ToolCall) -> Block<'_> {
    Block::Typed(Typed::ToolUse {
        id: &call.id,
        name: &call.name,
        input: input(&call.arguments),
        cache_control: None,
    })
}

/// A call's arguments as its input, byte for byte as the model wrote
/// them; an empty object if they aren't one, as when the call was cut off.
fn input(arguments: &str) -> &RawValue {
    #[expect(clippy::unwrap_used, reason = "{} is JSON")]
    is_object(arguments).unwrap_or_else(|| serde_json::from_str("{}").unwrap())
}

/// The arguments as they were written, if they are a JSON object.
fn is_object(arguments: &str) -> Option<&RawValue> {
    serde_json::from_str::<&RawValue>(arguments)
        .ok()
        .filter(|raw| raw.get().starts_with('{'))
}

fn tool_result<'a>(call: &'a str, parts: &'a [Part], error: bool, no_video: &'a str) -> Block<'a> {
    let content = match texts(parts) {
        Some(texts) => Content::Lines(Joined(texts, "\n")),
        None => Content::Blocks(parts.iter().filter_map(|p| typed(p, no_video)).collect()),
    };
    Block::Typed(Typed::ToolResult {
        tool_use_id: call,
        content,
        is_error: error,
        cache_control: None,
    })
}

/// Reads a streamed Messages response.
#[derive(Debug)]
struct Parser {
    source: Source,
    /// By their index.
    blocks: BTreeMap<u64, Building>,
    counts: Counts,
    stop_reason: Option<String>,
    done: bool,
}

/// A content block as it streams in.
#[derive(Debug)]
struct Building {
    /// As `content_block_start` gave it.
    start: Map<String, Value>,
    /// A text's or a thinking block's text.
    text: String,
    signature: String,
    /// A tool call's input.
    json: String,
}

/// The usage as reported, in its own terms.
#[derive(Debug, Default)]
struct Counts {
    /// Input neither read from the cache nor written to it.
    input: u32,
    read: u32,
    written: u32,
    output: u32,
    /// Of the output, thinking, where the API says.
    thinking: Option<u32>,
}

impl Parser {
    fn new(model: &str) -> Self {
        Self {
            source: Source {
                protocol: Protocol::Messages,
                model: model.to_owned(),
            },
            blocks: BTreeMap::new(),
            counts: Counts::default(),
            stop_reason: None,
            done: false,
        }
    }

    /// Usage from `message_start` or `message_delta`. The latter's counts
    /// are running totals, and may leave a field out or give it as 0.
    fn count(&mut self, usage: &Value) {
        let counts = &mut self.counts;
        counts.input = counts.input.max(count(&usage["input_tokens"]));
        counts.read = counts.read.max(count(&usage["cache_read_input_tokens"]));
        counts.written = counts
            .written
            .max(count(&usage["cache_creation_input_tokens"]));
        counts.output = counts.output.max(count(&usage["output_tokens"]));
        let thinking = &usage["output_tokens_details"]["thinking_tokens"];
        if !thinking.is_null() {
            counts.thinking = Some(counts.thinking.unwrap_or(0).max(count(thinking)));
        }
    }
}

impl crate::Parser for Parser {
    fn event(&mut self, data: &str) -> Result<Vec<Delta>, Error> {
        let event: Value = serde_json::from_str(data).map_err(Error::malformed)?;
        match event["type"].as_str().unwrap_or_default() {
            "message_start" => self.count(&event["message"]["usage"]),
            "content_block_start" => {
                let start = match &event["content_block"] {
                    Value::Object(start) => start.clone(),
                    _ => Map::new(),
                };
                let index = event["index"].as_u64().unwrap_or_default();
                self.blocks.insert(
                    index,
                    Building {
                        start,
                        text: String::new(),
                        signature: String::new(),
                        json: String::new(),
                    },
                );
            }
            "content_block_delta" => {
                let index = event["index"].as_u64().unwrap_or_default();
                let Some(block) = self.blocks.get_mut(&index) else {
                    return Err(Error::malformed(format!(
                        "a delta for no block: {data:.200}"
                    )));
                };
                let delta = &event["delta"];
                let field = |name: &str| delta[name].as_str().unwrap_or_default();
                match delta["type"].as_str().unwrap_or_default() {
                    "text_delta" => {
                        let text = field("text");
                        block.text.push_str(text);
                        if !text.is_empty() {
                            return Ok(vec![Delta::Text(text.to_owned())]);
                        }
                    }
                    "thinking_delta" => {
                        let text = field("thinking");
                        block.text.push_str(text);
                        if !text.is_empty() {
                            return Ok(vec![Delta::Reasoning(text.to_owned())]);
                        }
                    }
                    "signature_delta" => block.signature.push_str(field("signature")),
                    "input_json_delta" => block.json.push_str(field("partial_json")),
                    _ => {}
                }
            }
            "message_delta" => {
                if let Some(reason) = event["delta"]["stop_reason"].as_str() {
                    self.stop_reason = Some(reason.to_owned());
                }
                self.count(&event["usage"]);
            }
            "message_stop" => self.done = true,
            "error" => return Err(Error::provider(&event)),
            _ => {}
        }
        Ok(Vec::new())
    }

    fn started(&self) -> bool {
        !self.blocks.is_empty()
    }

    fn finished(&self) -> bool {
        self.done
    }

    fn finish(self: Box<Self>) -> Result<Output, Error> {
        let this = *self;
        if !this.done {
            return Err(Error::Truncated);
        }
        if let Some(reason) = this.stop_reason.as_deref().filter(|reason| {
            [
                "max_tokens",
                "refusal",
                "pause_turn",
                "model_context_window_exceeded",
            ]
            .contains(reason)
        }) {
            return Err(Error::Incomplete(reason.to_owned()));
        }
        let source = this.source;
        let items = this
            .blocks
            .into_values()
            .filter_map(Building::kind)
            .map(|(kind, opaque)| Item {
                kind,
                source: Some(source.clone()),
                opaque,
            })
            .collect();
        let Counts {
            input,
            read,
            written,
            output,
            thinking,
        } = this.counts;
        let usage = Usage {
            input: input.saturating_add(read).saturating_add(written),
            cache_read: read,
            cache_write: Some(written),
            output,
            reasoning: thinking,
        };
        Ok(Output { items, usage })
    }
}

impl Building {
    /// The item the block makes, and what of it is kept raw; none for a
    /// block avouch doesn't model, or an empty text.
    fn kind(self) -> Option<(ItemKind, Option<Value>)> {
        let Self {
            mut start,
            text,
            signature,
            json,
        } = self;
        // What the start gave of a field, then what streamed.
        let whole = |start: &Map<String, Value>, field: &str, streamed: String| {
            let given = start.get(field).and_then(Value::as_str).unwrap_or_default();
            if given.is_empty() {
                streamed
            } else {
                given.to_owned() + &streamed
            }
        };
        match start
            .get("type")
            .and_then(Value::as_str)
            .unwrap_or_default()
        {
            "thinking" => {
                let thinking = whole(&start, "thinking", text);
                let signature = whole(&start, "signature", signature);
                let readable = Some(thinking.clone()).filter(|text| !text.trim().is_empty());
                start.insert("thinking".into(), Value::String(thinking));
                start.insert("signature".into(), Value::String(signature));
                let kind = ItemKind::Reasoning { text: readable };
                Some((kind, Some(Value::Object(start))))
            }
            "redacted_thinking" => {
                let kind = ItemKind::Reasoning { text: None };
                Some((kind, Some(Value::Object(start))))
            }
            "text" => {
                let text = whole(&start, "text", text);
                (!text.is_empty()).then_some((ItemKind::Assistant { text }, None))
            }
            "tool_use" => {
                let field = |name: &str| start.get(name).and_then(Value::as_str);
                let arguments = if json.trim().is_empty() {
                    start.get("input").map_or("{}".into(), Value::to_string)
                } else {
                    json
                };
                let call = ToolCall {
                    id: field("id").unwrap_or_default().to_owned(),
                    name: field("name").unwrap_or_default().to_owned(),
                    arguments,
                };
                Some((ItemKind::ToolCall(call), None))
            }
            other => {
                warn!(
                    r#type = other,
                    "dropping a content block avouch doesn't model"
                );
                None
            }
        }
    }
}

#[cfg(test)]
mod tests;
