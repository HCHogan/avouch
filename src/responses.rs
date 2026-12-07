//! OpenAI's Responses API.
//!
//! Requests are stateless: `store: false`, and reasoning comes back
//! encrypted so that it can be replayed. The final items are taken whole
//! from `response.completed` and kept raw in `opaque`, so that a replay is
//! byte for byte what the provider produced; the deltas before it only
//! feed what streams. Breakpoints mean nothing here: OpenAI caches any
//! prefix, routed by `prompt_cache_key`, which is the request's session.

use std::borrow::Cow;

use serde::Serialize;
use serde_json::Value;
use serde_json::value::RawValue;
use tracing::warn;

use crate::{
    Codec, DataUrl, Delta, Error, Item, ItemKind, Joined, Lowered, Output, Parser, Part, Protocol,
    Request, Source, ToolCall, Usage, count, json, loss, maybe_count, plain_user, texts,
};

/// The Responses protocol.
#[derive(Clone, Copy, Debug, Default)]
pub struct Responses;

impl Codec for Responses {
    fn protocol(&self) -> Protocol {
        Protocol::Responses
    }

    fn path(&self) -> &'static str {
        "responses"
    }

    fn headers(&self, key: Option<&str>, _: &Request<'_>) -> Vec<(&'static str, String)> {
        key.map(|key| ("authorization", format!("Bearer {key}")))
            .into_iter()
            .collect()
    }

    fn body(&self, request: &Request<'_>) -> Result<Lowered, Error> {
        let mut losses = loss::foreign(request, Protocol::Responses);
        loss::videos(request.items, &mut losses);
        loss::sort(&mut losses);
        Ok(Lowered {
            body: json(&body(request))?,
            losses,
        })
    }

    fn parser(&self, model: &str) -> Box<dyn crate::Parser> {
        Box::new(ResponsesParser::new(model))
    }
}

#[derive(Serialize)]
struct Body<'a> {
    model: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    instructions: Option<Joined<&'a str>>,
    input: Vec<Input<'a>>,
    stream: bool,
    store: bool,
    include: [&'static str; 1],
    #[serde(skip_serializing_if = "Option::is_none")]
    max_output_tokens: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reasoning: Option<Reasoning<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    temperature: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    top_p: Option<f64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tools: Vec<Tool<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tool_choice: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prompt_cache_key: Option<&'a str>,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Input<'a> {
    /// As the provider sent it.
    Raw(&'a Value),
    Message {
        role: &'static str,
        content: Content<'a>,
    },
    Typed(Typed<'a>),
}

#[derive(Serialize)]
#[serde(tag = "type", rename_all = "snake_case")]
enum Typed<'a> {
    FunctionCall {
        call_id: &'a str,
        name: &'a str,
        arguments: &'a str,
    },
    FunctionCallOutput {
        call_id: &'a str,
        output: Content<'a>,
    },
}

#[derive(Serialize)]
#[serde(untagged)]
enum Content<'a> {
    Text(Cow<'a, str>),
    Parts(Vec<WirePart<'a>>),
}

#[derive(Serialize)]
#[serde(tag = "type", rename_all = "snake_case")]
enum WirePart<'a> {
    InputText {
        text: Cow<'a, str>,
    },
    InputImage {
        image_url: DataUrl<'a>,
        detail: &'static str,
    },
}

#[derive(Serialize)]
struct Reasoning<'a> {
    effort: &'a str,
    summary: &'static str,
}

#[derive(Serialize)]
struct Tool<'a> {
    #[serde(rename = "type")]
    kind: &'static str,
    name: &'a str,
    description: &'a str,
    parameters: &'a RawValue,
    strict: bool,
}

fn body<'a>(request: &'a Request<'a>) -> Body<'a> {
    let source = Source {
        protocol: Protocol::Responses,
        model: request.model.to_owned(),
    };
    let no_video = request.options.placeholders.no_video.as_str();
    let mut instructions = Vec::new();
    let mut input = Vec::new();
    for item in request.items {
        // Provider data from another model means nothing to this one.
        let raw = item.opaque_from(&source);
        match &item.kind {
            ItemKind::System { text } => instructions.push(text.as_str()),
            ItemKind::User { parts } => input.push(Input::Message {
                role: "user",
                content: match plain_user(parts) {
                    Some(text) => Content::Text(text),
                    None => Content::Parts(wire(parts, no_video)),
                },
            }),
            ItemKind::Assistant { text } => input.push(match raw {
                Some(raw) => Input::Raw(raw),
                None => Input::Message {
                    role: "assistant",
                    content: Content::Text(text.into()),
                },
            }),
            // Without its encrypted content, reasoning can't be replayed.
            ItemKind::Reasoning { .. } => input.extend(raw.map(Input::Raw)),
            ItemKind::ToolCall(call) => input.push(match raw {
                Some(raw) => Input::Raw(raw),
                None => Input::Typed(Typed::FunctionCall {
                    call_id: &call.id,
                    name: &call.name,
                    arguments: &call.arguments,
                }),
            }),
            ItemKind::ToolResult { call, parts, .. } => {
                let output = match texts(parts) {
                    Some(texts) => Content::Text(Joined(texts, "\n").to_string().into()),
                    None => Content::Parts(wire(parts, no_video)),
                };
                input.push(Input::Typed(Typed::FunctionCallOutput {
                    call_id: call,
                    output,
                }));
            }
        }
    }
    // Strict is the default here, and it would make every optional
    // parameter required.
    let tools: Vec<Tool<'_>> = request
        .tools
        .iter()
        .map(|tool| Tool {
            kind: "function",
            name: &tool.name,
            description: &tool.description,
            parameters: &tool.parameters,
            strict: false,
        })
        .collect();
    let options = &request.options;
    Body {
        model: request.model,
        instructions: (!instructions.is_empty()).then_some(Joined(instructions, "\n\n")),
        input,
        stream: true,
        store: false,
        include: ["reasoning.encrypted_content"],
        max_output_tokens: options.max_output,
        reasoning: options.effort.as_deref().map(|effort| Reasoning {
            effort,
            summary: "auto",
        }),
        temperature: options.temperature,
        top_p: options.top_p,
        tool_choice: (!tools.is_empty()).then_some("auto"),
        tools,
        prompt_cache_key: options.session.as_deref(),
    }
}

fn wire<'a>(parts: &'a [Part], no_video: &'a str) -> Vec<WirePart<'a>> {
    parts
        .iter()
        .map(|part| match part {
            Part::Text { text } => WirePart::InputText { text: text.into() },
            Part::Image { media } => WirePart::InputImage {
                image_url: DataUrl(media),
                detail: "auto",
            },
            Part::Video { .. } => WirePart::InputText {
                text: no_video.into(),
            },
        })
        .collect()
}

/// Reads a streamed Responses response.
#[derive(Debug)]
struct ResponsesParser {
    source: Source,
    started: bool,
    output: Option<Output>,
}

impl ResponsesParser {
    fn new(model: &str) -> Self {
        Self {
            source: Source {
                protocol: Protocol::Responses,
                model: model.to_owned(),
            },
            started: false,
            output: None,
        }
    }

    fn complete(&self, mut response: Value) -> Output {
        let usage = usage(&response["usage"]);
        let output = match response["output"].take() {
            Value::Array(output) => output,
            _ => Vec::new(),
        };
        let items = output
            .into_iter()
            .filter_map(|raw| {
                let kind = kind(&raw)?;
                Some(Item {
                    kind,
                    source: Some(self.source.clone()),
                    opaque: Some(raw),
                })
            })
            .collect();
        Output { items, usage }
    }
}

impl Parser for ResponsesParser {
    fn event(&mut self, data: &str) -> Result<Vec<Delta>, Error> {
        let mut event: Value = serde_json::from_str(data).map_err(Error::malformed)?;
        let text = |field: &str| event[field].as_str().unwrap_or_default().to_owned();
        let kind = event["type"].as_str().unwrap_or_default();
        self.started |= kind.starts_with("response.output_item.");
        match kind {
            "response.output_text.delta" => Ok(vec![Delta::Text(text("delta"))]),
            "response.reasoning_summary_text.delta" => Ok(vec![Delta::Reasoning(text("delta"))]),
            "response.completed" => {
                self.output = Some(self.complete(event["response"].take()));
                Ok(Vec::new())
            }
            "response.incomplete" => {
                let response = &event["response"];
                let reason = &response["incomplete_details"]["reason"];
                Err(Error::Incomplete {
                    reason: reason.as_str().unwrap_or("unknown").to_owned(),
                    usage: usage(&response["usage"]),
                })
            }
            "response.failed" => Err(Error::provider(&event["response"]["error"])),
            "error" => Err(Error::provider(&event)),
            _ => Ok(Vec::new()),
        }
    }

    fn started(&self) -> bool {
        self.started
    }

    fn finished(&self) -> bool {
        self.output.is_some()
    }

    fn finish(self: Box<Self>) -> Result<Output, Error> {
        self.output.ok_or(Error::Truncated)
    }
}

fn kind(raw: &Value) -> Option<ItemKind> {
    let texts = |list: &Value, types: &[&str], field: &str| -> Vec<String> {
        list.as_array()
            .map(Vec::as_slice)
            .unwrap_or_default()
            .iter()
            .filter(|part| types.iter().any(|t| part["type"] == *t))
            .filter_map(|part| part[field].as_str().map(str::to_owned))
            .collect()
    };
    match raw["type"].as_str().unwrap_or_default() {
        "reasoning" => {
            let mut text = texts(&raw["summary"], &["summary_text"], "text");
            if text.is_empty() {
                text = texts(&raw["content"], &["reasoning_text"], "text");
            }
            let text = Some(text.join("\n\n")).filter(|text| !text.is_empty());
            Some(ItemKind::Reasoning { text })
        }
        "message" => {
            let mut text = texts(&raw["content"], &["output_text"], "text");
            text.extend(texts(&raw["content"], &["refusal"], "refusal"));
            Some(ItemKind::Assistant {
                text: text.concat(),
            })
        }
        "function_call" => Some(ItemKind::ToolCall(ToolCall {
            id: raw["call_id"].as_str().unwrap_or_default().to_owned(),
            name: raw["name"].as_str().unwrap_or_default().to_owned(),
            arguments: raw["arguments"].as_str().unwrap_or_default().to_owned(),
        })),
        other => {
            warn!(
                r#type = other,
                "dropping an output item avouch doesn't model"
            );
            None
        }
    }
}

fn usage(usage: &Value) -> Usage {
    Usage {
        input: count(&usage["input_tokens"]),
        cache_read: count(&usage["input_tokens_details"]["cached_tokens"]),
        cache_write: None,
        output: count(&usage["output_tokens"]),
        reasoning: maybe_count(&usage["output_tokens_details"]["reasoning_tokens"]),
    }
}

#[cfg(test)]
mod tests;
