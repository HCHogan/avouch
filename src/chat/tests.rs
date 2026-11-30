#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use crate::{Breakpoint, Codec, Extensions, Options, Ttl};

use super::*;

fn sent(request: &Request<'_>) -> Value {
    serde_json::from_slice(&Chat.body(request).unwrap().body).unwrap()
}

fn model(name: &str) -> Source {
    Source {
        protocol: Protocol::Chat,
        model: name.into(),
    }
}

fn from(source: &Source, kind: ItemKind, raw: Option<Value>) -> Item {
    Item {
        kind,
        source: Some(source.clone()),
        opaque: raw,
    }
}

fn call(id: &str) -> ItemKind {
    ItemKind::ToolCall(ToolCall {
        id: id.into(),
        name: "run_code".into(),
        arguments: "{}".into(),
    })
}

fn result(id: &str, parts: Vec<Part>) -> Item {
    Item::new(ItemKind::ToolResult {
        call: id.into(),
        parts,
        error: false,
    })
}

#[test]
fn a_request() {
    let deepseek = model("deepseek-pro");
    let flash = model("gemini-3.8-flash");
    let signed = json!({ "extra_content": { "google": { "thought_signature": "sig" } } });
    let png = Media {
        mime: "image/png".into(),
        data: b"shot".as_slice().into(),
    };
    let items = [
        Item::system("You are Max."),
        Item::user("[1] a: work it out"),
        // This model's call: reasoning fields go back on the message.
        from(
            &deepseek,
            ItemKind::Reasoning {
                text: Some("first".into()),
            },
            Some(json!({ "message": { "reasoning_content": "first" } })),
        ),
        from(&deepseek, ItemKind::Assistant { text: "OK".into() }, None),
        from(&deepseek, call("c1"), None),
        result("c1", vec![Part::text("look:"), Part::Image { media: png }]),
        // Another model's: its reasoning and signature go.
        from(
            &flash,
            ItemKind::Reasoning { text: None },
            Some(json!({ "message": { "x": 1 } })),
        ),
        from(&flash, call("c2"), Some(signed)),
        result("c2", vec![Part::text("1")]),
        // Cut off midway: the caller's own item, no source.
        Item::new(ItemKind::Assistant {
            text: "It is".into(),
        }),
    ];
    let breakpoints = [Breakpoint {
        after: 1,
        ttl: Ttl::Short,
    }];
    let request = Request {
        breakpoints: &breakpoints,
        options: Options {
            effort: Some("high".into()),
            temperature: Some(0.6),
            ..Options::default()
        },
        ext: Extensions::default().with(Settings {
            explicit_breakpoints: true,
        }),
        ..Request::new("deepseek-pro", &items)
    };
    let body = sent(&request);
    let tool_call = |id: &str| json!({ "id": id, "type": "function", "function": { "name": "run_code", "arguments": "{}" } });
    assert_eq!(
        body["messages"],
        json!([
            { "role": "system", "content": "You are Max." },
            { "role": "user", "content": [{ "type": "text", "text": "[1] a: work it out",
                                            "prompt_cache_breakpoint": { "mode": "explicit" } }] },
            { "role": "assistant", "content": "OK", "reasoning_content": "first", "tool_calls": [tool_call("c1")] },
            { "role": "tool", "tool_call_id": "c1", "content": "look:\n[picture 1, below]" },
            { "role": "user", "content": [
                { "type": "text", "text": "[picture 1]" },
                { "type": "image_url", "image_url": { "url": "data:image/png;base64,c2hvdA==" } },
            ] },
            { "role": "assistant", "content": "", "tool_calls": [tool_call("c2")] },
            { "role": "tool", "tool_call_id": "c2", "content": "1" },
            { "role": "assistant", "content": "It is" },
        ])
    );
    assert_eq!(body["stream_options"], json!({ "include_usage": true }));
    assert_eq!(body["reasoning_effort"], "high");
    assert_eq!(body["temperature"], 0.6);
    assert!(body.get("max_tokens").is_none());
}

fn chunk(delta: &Value) -> String {
    json!({ "choices": [{ "index": 0, "delta": delta }] }).to_string()
}

fn read(pieces: &[&str]) -> (Vec<Delta>, Result<Output, Error>) {
    let mut parser = Chat.parser("qwen");
    let mut deltas = Vec::new();
    for piece in pieces {
        deltas.extend(parser.event(&chunk(&json!({ "content": piece }))).unwrap());
    }
    let finish = json!({ "choices": [{ "index": 0, "delta": {}, "finish_reason": "stop" }] });
    deltas.extend(parser.event(&finish.to_string()).unwrap());
    deltas.extend(parser.event("[DONE]").unwrap());
    (deltas, parser.finish())
}

/// An inline `<think>` block is reasoning however the content is split.
#[test]
fn inline_thinking() {
    let whole = "<think>\n2^64\n</think>\n\nIt is 18446744073709551616.";
    for split in 1..whole.len() {
        if !whole.is_char_boundary(split) {
            continue;
        }
        let (deltas, output) = read(&[&whole[..split], &whole[split..]]);
        let said: String = deltas
            .iter()
            .map(|delta| match delta {
                Delta::Text(text) => text.as_str(),
                Delta::Reasoning(_) => "",
            })
            .collect();
        assert_eq!(said, "It is 18446744073709551616.", "split at {split}");
        let output = output.unwrap();
        assert_eq!(
            output.items[0].kind,
            ItemKind::Reasoning {
                text: Some("2^64".into())
            }
        );
        assert_eq!(output.items[0].opaque, Some(json!({ "inline": true })));
    }
}

#[test]
fn reasoning_aloud_and_cut_offs() {
    let (deltas, output) = read(&["**Thinking Process", ":**\n1. read"]);
    assert!(deltas.is_empty());
    assert!(matches!(output, Err(Error::Aloud)));
    // A heading with nothing after it, and an answer that only starts
    // like one, are told apart at the end.
    let (_, output) = read(&["Thinking Process:"]);
    assert!(matches!(output, Err(Error::Aloud)));
    let (deltas, _) = read(&["  Thought"]);
    assert_eq!(deltas, [Delta::Text("Thought".into())]);

    let mut parser = Chat.parser("qwen");
    parser
        .event(&chunk(&json!({ "content": "It is" })))
        .unwrap();
    assert!(matches!(parser.finish(), Err(Error::Truncated)));
}
