#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use serde_json::json;

use super::*;
use crate::{Codec, Options};

const MODEL: &str = "gpt-5.6";

fn ours() -> Source {
    Source {
        protocol: Protocol::Responses,
        model: MODEL.into(),
    }
}

fn from(source: &Source, kind: ItemKind, raw: Value) -> Item {
    Item {
        kind,
        source: Some(source.clone()),
        opaque: Some(raw),
    }
}

fn call(id: &str) -> ItemKind {
    ItemKind::ToolCall(ToolCall {
        id: id.into(),
        name: "run_code".into(),
        arguments: r#"{"code":"return 1"}"#.into(),
    })
}

#[test]
fn a_request() {
    let other = Source {
        protocol: Protocol::Chat,
        model: "deepseek-pro".into(),
    };
    let reasoning =
        json!({ "type": "reasoning", "id": "rs_1", "summary": [], "encrypted_content": "gAAA" });
    let message = json!({
        "type": "message", "id": "msg_1", "role": "assistant", "status": "completed",
        "content": [{ "type": "output_text", "text": "morning", "annotations": [] }],
    });
    let items = [
        Item::system("You are Max."),
        Item::system("The rules."),
        Item::user("[1] a: morning"),
        from(
            &ours(),
            ItemKind::Reasoning { text: None },
            reasoning.clone(),
        ),
        from(
            &ours(),
            ItemKind::Assistant {
                text: "morning".into(),
            },
            message.clone(),
        ),
        // Another model's: its reasoning goes, its call is rebuilt.
        from(
            &other,
            ItemKind::Reasoning { text: None },
            json!({ "message": { "reasoning_content": "x" } }),
        ),
        from(&other, call("c1"), json!({ "extra": 1 })),
        Item::new(ItemKind::ToolResult {
            call: "c1".into(),
            parts: vec![Part::text("1"), Part::text("2")],
            error: false,
        }),
    ];
    let request = Request {
        options: Options {
            effort: Some("high".into()),
            session: Some("chat-7".into()),
            ..Options::default()
        },
        ..Request::new(MODEL, &items)
    };
    let body: Value = serde_json::from_slice(&Responses.body(&request).unwrap().body).unwrap();
    assert_eq!(body["instructions"], "You are Max.\n\nThe rules.");
    assert_eq!(
        body["input"],
        json!([
            { "role": "user", "content": "[1] a: morning" },
            reasoning,
            message,
            { "type": "function_call", "call_id": "c1", "name": "run_code",
              "arguments": "{\"code\":\"return 1\"}" },
            { "type": "function_call_output", "call_id": "c1", "output": "1\n2" },
        ])
    );
    assert_eq!(body["store"], false);
    assert_eq!(body["include"], json!(["reasoning.encrypted_content"]));
    assert_eq!(
        body["reasoning"],
        json!({ "effort": "high", "summary": "auto" })
    );
    assert_eq!(body["prompt_cache_key"], "chat-7");
}

#[test]
fn a_response() {
    let mut parser = Responses.parser(MODEL);
    let events = [
        json!({ "type": "response.output_item.added", "item": { "type": "reasoning" } }),
        json!({ "type": "response.reasoning_summary_text.delta", "delta": "think" }),
        json!({ "type": "response.output_text.delta", "delta": "mor" }),
        json!({ "type": "response.output_text.delta", "delta": "ning" }),
    ];
    let mut deltas = Vec::new();
    for event in &events {
        deltas.extend(parser.event(&event.to_string()).unwrap());
    }
    assert_eq!(
        deltas,
        [
            Delta::Reasoning("think".into()),
            Delta::Text("mor".into()),
            Delta::Text("ning".into()),
        ]
    );
    assert!(parser.started() && !parser.finished());
    let reasoning = json!({ "type": "reasoning", "id": "rs_1",
        "summary": [{ "type": "summary_text", "text": "think" }], "encrypted_content": "gAAA" });
    let completed = json!({ "type": "response.completed", "response": {
        "output": [
            reasoning,
            { "type": "message", "content": [{ "type": "output_text", "text": "morning" }] },
            { "type": "web_search_call" },
        ],
        "usage": { "input_tokens": 100, "input_tokens_details": { "cached_tokens": 80 },
                   "output_tokens": 30, "output_tokens_details": { "reasoning_tokens": 20 } },
    } });
    parser.event(&completed.to_string()).unwrap();
    assert!(parser.finished());
    let output = parser.finish().unwrap();
    assert_eq!(output.items.len(), 2);
    assert_eq!(output.items[0].opaque.as_ref(), Some(&reasoning));
    assert_eq!(
        output.items[1].kind,
        ItemKind::Assistant {
            text: "morning".into()
        }
    );
    assert_eq!(
        output.usage,
        Usage {
            input: 100,
            cache_read: 80,
            cache_write: None,
            output: 30,
            reasoning: Some(20),
        }
    );

    let mut parser = Responses.parser(MODEL);
    parser.event(&events[2].to_string()).unwrap();
    assert!(matches!(parser.finish(), Err(Error::Truncated)));
}
