//! Responses recorded from real providers with `examples/record.rs`: the
//! model is asked for 2⁶⁴, calls `run_code`, gets the number back and
//! answers. Each one is read the way a live call would be, and the first
//! step's items are lowered again to check what would be sent back.

#![cfg(feature = "http")]
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use avouch::chat::Chat;
use avouch::http::Call;
use avouch::messages::Messages;
use avouch::responses::Responses;
use avouch::{Codec, Delta, Item, ItemKind, Output, Part, Protocol, Request, Source, Tool};
use serde_json::Value;

/// What a recorded response said as it streamed, and what it came to.
struct Replayed {
    said: String,
    output: Output,
}

async fn replay(codec: &dyn Codec, model: &str, name: &str) -> Replayed {
    let path = format!("{}/tests/recorded/{name}.sse", env!("CARGO_MANIFEST_DIR"));
    let recorded = std::fs::read(&path).unwrap();
    let mut call = Call::replay(codec, model, recorded);
    let mut said = String::new();
    while let Some(delta) = call.next().await.unwrap() {
        if let Delta::Text(text) = delta {
            said.push_str(&text);
        }
    }
    let output = call.finish().unwrap();
    let source = Source {
        protocol: codec.protocol(),
        model: model.into(),
    };
    assert!(
        output
            .items
            .iter()
            .all(|item| item.source.as_ref() == Some(&source))
    );
    if let Some(reasoning) = output.usage.reasoning {
        assert!(reasoning <= output.usage.output, "{name}");
    }
    assert!(output.usage.cache_read <= output.usage.input, "{name}");
    Replayed { said, output }
}

/// Replays both steps of an exchange and returns the first step's output
/// and its items lowered back for the same model.
async fn exchange(codec: &dyn Codec, model: &str, name: &str) -> (Output, Value) {
    let first = replay(codec, model, &format!("{name}-1")).await;
    let calls: Vec<_> = first
        .output
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::ToolCall(call) => Some(call.clone()),
            _ => None,
        })
        .collect();
    let [call] = calls.as_slice() else {
        panic!("{name}: expected one call, got {calls:?}");
    };
    assert_eq!(call.name, "run_code");
    let arguments: Value = serde_json::from_str(&call.arguments).unwrap();
    assert!(arguments["code"].as_str().unwrap().contains("64"));
    assert_eq!(first.said, "");

    let second = replay(codec, model, &format!("{name}-2")).await;
    let answers: Vec<&str> = second
        .output
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Assistant { text } => Some(text.as_str()),
            _ => None,
        })
        .collect();
    let [answer] = answers.as_slice() else {
        panic!("{name}: expected one answer, got {answers:?}");
    };
    assert_eq!(second.said, *answer);
    assert!(answer.replace(',', "").contains("18446744073709551616"));

    let mut items = vec![Item::user("[1] Ming: what is 2 to the 64th?")];
    items.extend(first.output.items.iter().cloned());
    items.push(Item::new(ItemKind::ToolResult {
        call: call.id.clone(),
        parts: vec![Part::text("18446744073709551616")],
        error: false,
    }));
    let schema = r#"{"type":"object","properties":{"code":{"type":"string"}},"required":["code"]}"#;
    let tools = [Tool::new("run_code", "Runs JavaScript.", schema).unwrap()];
    let request = Request {
        tools: &tools,
        ..Request::new(model, &items)
    };
    let body = serde_json::from_slice(&codec.body(&request).unwrap().body).unwrap();
    (first.output, body)
}

#[tokio::test]
async fn gpt_through_cliproxy() {
    let (first, body) = exchange(&Responses, "gpt-5.6-luna", "responses-luna").await;
    let reasoning = &first.items[0];
    assert!(
        matches!(&reasoning.kind, ItemKind::Reasoning { text: Some(text) } if !text.is_empty())
    );
    // Back exactly as it came, encrypted reasoning and all.
    let input = body["input"].as_array().unwrap();
    assert_eq!(Some(&input[1]), reasoning.opaque.as_ref());
    assert!(input[1]["encrypted_content"].as_str().is_some());
    assert_eq!(input[2]["type"], "function_call");
    assert_eq!(input[3]["type"], "function_call_output");
}

#[tokio::test]
async fn claude_haiku() {
    let (first, body) = exchange(&Messages, "claude-haiku-5-5", "messages-haiku").await;
    let thinking = &first.items[0];
    assert!(matches!(&thinking.kind, ItemKind::Reasoning { text: Some(text) } if !text.is_empty()));
    assert!(first.usage.reasoning.is_some_and(|n| n > 0));
    // Back exactly as it came, signature and all, then the call and its
    // result.
    let messages = body["messages"].as_array().unwrap();
    let said = messages[1]["content"].as_array().unwrap();
    assert_eq!(Some(&said[0]), thinking.opaque.as_ref());
    assert!(
        said[0]["signature"]
            .as_str()
            .is_some_and(|sig| !sig.is_empty())
    );
    assert_eq!(said[1]["type"], "tool_use");
    assert_eq!(messages[2]["content"][0]["type"], "tool_result");
    // The second step read what the first wrote at its end.
    let second = replay(&Messages, "claude-haiku-5-5", "messages-haiku-2").await;
    assert!(second.output.usage.cache_read > 0);
}

#[tokio::test]
async fn deepseek() {
    let (first, body) = exchange(&Chat, "deepseek-v4-pro", "chat-deepseek").await;
    assert!(matches!(
        first.items[0].kind,
        ItemKind::Reasoning { text: Some(_) }
    ));
    let message = &body["messages"][1];
    assert_eq!(message["role"], "assistant");
    assert!(
        message["reasoning_content"]
            .as_str()
            .unwrap()
            .contains("64")
    );
    assert_eq!(message["tool_calls"][0]["function"]["name"], "run_code");
}

#[tokio::test]
async fn gemini_through_cliproxy() {
    let (first, body) = exchange(&Chat, "gemini-3.8-flash-high", "chat-gemini").await;
    assert!(matches!(
        first.items[0].kind,
        ItemKind::Reasoning { text: Some(_) }
    ));
    assert!(body["messages"][1]["reasoning_content"].is_string());
}

#[tokio::test]
async fn qwen_on_vllm() {
    let (first, body) = exchange(&Chat, "qwen3.8-27b", "chat-qwen").await;
    assert!(matches!(
        first.items[0].kind,
        ItemKind::Reasoning { text: Some(_) }
    ));
    assert_eq!(body["messages"][2]["role"], "tool");
    // The second step reused the cached prefix.
    let second = replay(&Chat, "qwen3.8-27b", "chat-qwen-2").await;
    assert!(second.output.usage.cache_read > 0);
}

#[test]
fn protocols_are_named() {
    assert_eq!(Messages.protocol(), Protocol::Messages);
}
