#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use serde_json::json;

use super::*;
use crate::{Breakpoint, Codec, Options, Tool};

const MODEL: &str = "claude-opus-5-5";

/// The body as the provider reads it.
fn sent(request: &Request<'_>) -> Value {
    serde_json::from_slice(&Messages.body(request).unwrap().body).unwrap()
}

fn claude() -> Source {
    Source {
        protocol: Protocol::Messages,
        model: MODEL.into(),
    }
}

fn from(source: &Source, kind: ItemKind, raw: Option<Value>) -> Item {
    Item {
        kind,
        source: Some(source.clone()),
        opaque: raw,
    }
}

fn call(id: &str, arguments: &str) -> ItemKind {
    ItemKind::ToolCall(ToolCall {
        id: id.into(),
        name: "run_code".into(),
        arguments: arguments.into(),
    })
}

fn result(id: &str, error: bool) -> Item {
    Item::new(ItemKind::ToolResult {
        call: id.into(),
        parts: vec![Part::text("1")],
        error,
    })
}

fn tools() -> Vec<Tool> {
    let schema = r#"{"type":"object","properties":{"code":{"type":"string"}},"required":["code"]}"#;
    vec![Tool::new("run_code", "Runs JavaScript.", schema).unwrap()]
}

#[test]
fn a_request() {
    let other = Source {
        protocol: Protocol::Responses,
        model: "gpt-5.6".into(),
    };
    let thinking = json!({ "type": "thinking", "thinking": "先算", "signature": "sig" });
    let items = [
        Item::system("You are Max."),
        Item::user("[1] a: morning"),
        Item::user("[2] b: hi"),
        Item::user("[3] c: there?"),
        Item::user("12:00\n[4] d: work this out"),
        from(
            &claude(),
            ItemKind::Reasoning {
                text: Some("先算".into()),
            },
            Some(thinking.clone()),
        ),
        from(&claude(), ItemKind::Assistant { text: "OK".into() }, None),
        from(&claude(), call("c1", r#"{"code": "2**64"}"#), None),
        result("c1", true),
        // Another model's: its reasoning goes, its call is rebuilt, and
        // arguments that aren't an object become one.
        from(
            &other,
            ItemKind::Reasoning { text: None },
            Some(json!({ "type": "reasoning", "encrypted_content": "gAAA" })),
        ),
        from(&other, call("c2", r#"{"co"#), None),
        result("c2", false),
    ];
    let tools = tools();
    let hour = |after| Breakpoint {
        after,
        ttl: Ttl::Hour,
    };
    let breakpoints = [
        hour(0),
        hour(2),
        hour(3),
        Breakpoint {
            after: 11,
            ttl: Ttl::Short,
        },
    ];
    let request = Request {
        tools: &tools,
        breakpoints: &breakpoints,
        options: Options {
            effort: Some("high".into()),
            ..Options::default()
        },
        ..Request::new(MODEL, &items)
    };
    let body = sent(&request);
    let hour = json!({ "type": "ephemeral", "ttl": "1h" });
    assert_eq!(
        body["system"],
        json!([{ "type": "text", "text": "You are Max.", "cache_control": hour }])
    );
    assert_eq!(
        body["messages"],
        json!([
            { "role": "user", "content": [
                { "type": "text", "text": "[1] a: morning" },
                { "type": "text", "text": "[2] b: hi", "cache_control": hour },
                { "type": "text", "text": "[3] c: there?", "cache_control": hour },
                { "type": "text", "text": "12:00\n[4] d: work this out" },
            ] },
            { "role": "assistant", "content": [
                thinking,
                { "type": "text", "text": "OK" },
                { "type": "tool_use", "id": "c1", "name": "run_code", "input": { "code": "2**64" } },
            ] },
            { "role": "user", "content": [
                { "type": "tool_result", "tool_use_id": "c1", "content": "1", "is_error": true },
            ] },
            { "role": "assistant", "content": [
                { "type": "tool_use", "id": "c2", "name": "run_code", "input": {} },
            ] },
            { "role": "user", "content": [
                { "type": "tool_result", "tool_use_id": "c2", "content": "1",
                  "cache_control": { "type": "ephemeral" } },
            ] },
        ])
    );
    assert_eq!(body["max_tokens"], MAX_TOKENS);
    assert_eq!(body["stream"], true);
    assert_eq!(
        body["thinking"],
        json!({ "type": "adaptive", "display": "summarized" })
    );
    assert_eq!(body["output_config"], json!({ "effort": "high" }));
    assert_eq!(
        body["tools"][0]["input_schema"]["required"],
        json!(["code"])
    );
    assert!(body.get("temperature").is_none());

    let headers = Messages.headers(
        Some("sk-ant"),
        &Request {
            ext: crate::Extensions::default().with(Settings {
                betas: vec!["a-1".into(), "b-2".into()],
                ..Settings::default()
            }),
            ..Request::new(MODEL, &items)
        },
    );
    assert_eq!(
        headers,
        [
            ("anthropic-version", ANTHROPIC_VERSION.to_owned()),
            ("x-api-key", "sk-ant".to_owned()),
            ("anthropic-beta", "a-1,b-2".to_owned()),
        ]
    );
}

/// Marks the API would refuse aren't sent; two on one block are one.
#[test]
fn marks_it_would_refuse() {
    let items: Vec<Item> = (0..6).map(|n| Item::user(format!("{n}"))).collect();
    let at = |after, ttl| Breakpoint { after, ttl };
    let refused = |breakpoints: &[Breakpoint]| {
        let request = Request {
            breakpoints,
            ..Request::new(MODEL, &items)
        };
        matches!(Messages.body(&request), Err(Error::Unsupported(_)))
    };
    let five: Vec<Breakpoint> = (0..5).map(|n| at(n, Ttl::Hour)).collect();
    assert!(refused(&five));
    assert!(refused(&[at(1, Ttl::Short), at(2, Ttl::Hour)]));
    assert!(refused(&[at(6, Ttl::Short)]));
    assert!(!refused(&[at(1, Ttl::Hour), at(2, Ttl::Short)]));

    let both = [at(3, Ttl::Short), at(3, Ttl::Hour)];
    let request = Request {
        breakpoints: &both,
        ..Request::new(MODEL, &items)
    };
    let body = sent(&request);
    assert_eq!(
        body["messages"][0]["content"][3]["cache_control"],
        json!({ "type": "ephemeral", "ttl": "1h" })
    );
}

#[test]
fn tool_results_it_would_refuse() {
    let refused = |items: &[Item]| {
        matches!(
            Messages.body(&Request::new(MODEL, items)),
            Err(Error::Unsupported(_))
        )
    };
    let asked = || Item::user("go");
    let calls = |id| Item::new(call(id, "{}"));
    // Answered at once, in any order, before what else the user says.
    assert!(!refused(&[
        asked(),
        calls("a"),
        calls("b"),
        result("b", false),
        result("a", false),
        Item::user("and"),
    ]));
    // A call left unanswered, or answered after something else.
    assert!(refused(&[asked(), calls("a")]));
    assert!(refused(&[
        asked(),
        calls("a"),
        Item::user("wait"),
        result("a", false)
    ]));
    // A result for no call, or for one before the message before.
    assert!(refused(&[asked(), result("a", false)]));
    assert!(refused(&[
        asked(),
        calls("a"),
        result("a", false),
        Item::new(ItemKind::Assistant {
            text: "then".into(),
        }),
        result("a", false),
    ]));
}

#[test]
fn pictures() {
    let png = |data: &[u8]| Media {
        mime: "image/png".into(),
        data: data.into(),
    };
    let items = [
        Item::new(ItemKind::User {
            parts: vec![Part::text("look: "), Part::Image { media: png(b"row") }],
        }),
        from(&claude(), call("c1", r#"{"code":"shot()"}"#), None),
        Item::new(ItemKind::ToolResult {
            call: "c1".into(),
            parts: vec![
                Part::text("a screenshot:"),
                Part::Image {
                    media: png(b"shot"),
                },
            ],
            error: false,
        }),
    ];
    let body = sent(&Request::new(MODEL, &items));
    let picture = |data: &str| json!({ "type": "image", "source": { "type": "base64", "media_type": "image/png", "data": data } });
    assert_eq!(
        body["messages"][0]["content"],
        json!([{ "type": "text", "text": "look: " }, picture("cm93")])
    );
    assert_eq!(
        body["messages"][2]["content"],
        json!([{
            "type": "tool_result",
            "tool_use_id": "c1",
            "content": [{ "type": "text", "text": "a screenshot:" }, picture("c2hvdA==")],
        }])
    );
}

fn feed(parser: &mut dyn crate::Parser, events: &[Value]) -> Vec<Delta> {
    events
        .iter()
        .flat_map(|event| parser.event(&event.to_string()).unwrap())
        .collect()
}

#[test]
fn a_response() {
    let mut parser = Messages.parser(MODEL);
    let delta = |index: u64, delta: Value| json!({ "type": "content_block_delta", "index": index, "delta": delta });
    let said = feed(
        &mut *parser,
        &[
            json!({ "type": "message_start", "message": { "usage": {
                "input_tokens": 10, "cache_read_input_tokens": 900,
                "cache_creation_input_tokens": 90, "output_tokens": 1,
            } } }),
            json!({ "type": "content_block_start", "index": 0,
                    "content_block": { "type": "thinking", "thinking": "", "signature": "" } }),
            delta(0, json!({ "type": "thinking_delta", "thinking": "2" })),
            delta(0, json!({ "type": "thinking_delta", "thinking": "^64" })),
            delta(0, json!({ "type": "signature_delta", "signature": "EqQB" })),
            json!({ "type": "content_block_stop", "index": 0 }),
            json!({ "type": "ping" }),
            json!({ "type": "content_block_start", "index": 1,
                    "content_block": { "type": "text", "text": "" } }),
            delta(1, json!({ "type": "text_delta", "text": "Let me " })),
            delta(1, json!({ "type": "text_delta", "text": "work it out" })),
            json!({ "type": "content_block_start", "index": 2,
                    "content_block": { "type": "tool_use", "id": "toolu_1", "name": "run_code", "input": {} } }),
            delta(2, json!({ "type": "input_json_delta", "partial_json": "" })),
            delta(
                2,
                json!({ "type": "input_json_delta", "partial_json": "{\"code\": " }),
            ),
            delta(
                2,
                json!({ "type": "input_json_delta", "partial_json": "\"2n**64n\"}" }),
            ),
            json!({ "type": "message_delta", "delta": { "stop_reason": "tool_use" },
                    "usage": { "output_tokens": 60,
                               "output_tokens_details": { "thinking_tokens": 20 } } }),
            json!({ "type": "message_stop" }),
        ],
    );
    assert_eq!(
        said,
        [
            Delta::Reasoning("2".into()),
            Delta::Reasoning("^64".into()),
            Delta::Text("Let me ".into()),
            Delta::Text("work it out".into()),
        ]
    );
    assert!(parser.started() && parser.finished());
    let output = parser.finish().unwrap();
    assert_eq!(
        output.usage,
        Usage {
            input: 1000,
            cache_read: 900,
            cache_write: Some(90),
            output: 60,
            reasoning: Some(20),
        }
    );
    let kinds: Vec<&ItemKind> = output.items.iter().map(|item| &item.kind).collect();
    assert_eq!(
        kinds,
        [
            &ItemKind::Reasoning {
                text: Some("2^64".into())
            },
            &ItemKind::Assistant {
                text: "Let me work it out".into()
            },
            &call("toolu_1", r#"{"code": "2n**64n"}"#),
        ]
    );
    assert_eq!(
        output.items[0].opaque,
        Some(json!({ "type": "thinking", "thinking": "2^64", "signature": "EqQB" }))
    );
    assert!(output.items[1..].iter().all(|item| item.opaque.is_none()));

    // A call's input goes back as the model wrote it.
    let call = ToolCall {
        id: "c1".into(),
        name: "run_code".into(),
        arguments: r#"{"b":1, "a":"é"}"#.into(),
    };
    let written = serde_json::to_string(&tool_use(&call)).unwrap();
    assert!(written.ends_with(r#""input":{"b":1, "a":"é"}}"#));
}

#[test]
fn ends_that_are_not_complete() {
    let start = json!({ "type": "content_block_start", "index": 0,
                        "content_block": { "type": "text", "text": "" } });
    let mut parser = Messages.parser(MODEL);
    feed(&mut *parser, std::slice::from_ref(&start));
    assert!(matches!(parser.finish(), Err(Error::Truncated)));

    let mut parser = Messages.parser(MODEL);
    feed(
        &mut *parser,
        &[
            json!({ "type": "message_start", "message": { "usage": {
                "input_tokens": 5, "cache_read_input_tokens": 80, "output_tokens": 1,
            } } }),
            start,
            json!({ "type": "message_delta", "delta": { "stop_reason": "max_tokens" },
                    "usage": { "output_tokens": 32000 } }),
            json!({ "type": "message_stop" }),
        ],
    );
    let error = parser.finish().unwrap_err();
    assert_eq!(error.to_string(), "the response stopped early: max_tokens");
    // A call cut off at the limit is billed in full, so its usage comes with it.
    assert_eq!(
        error.usage(),
        Some(Usage {
            input: 85,
            cache_read: 80,
            cache_write: Some(0),
            output: 32000,
            reasoning: None,
        })
    );

    let mut parser = Messages.parser(MODEL);
    let overloaded = json!({ "type": "error",
        "error": { "type": "overloaded_error", "message": "Overloaded" } });
    assert!(
        parser
            .event(&overloaded.to_string())
            .unwrap_err()
            .is_retryable()
    );
    let invalid = json!({ "type": "error",
        "error": { "type": "invalid_request_error", "message": "bad" } });
    assert!(
        !parser
            .event(&invalid.to_string())
            .unwrap_err()
            .is_retryable()
    );
    let orphan = json!({ "type": "content_block_delta", "index": 3,
        "delta": { "type": "text_delta", "text": "x" } });
    assert!(matches!(
        parser.event(&orphan.to_string()),
        Err(Error::Malformed(_))
    ));
}
