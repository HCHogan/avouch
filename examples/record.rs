//! Records a real provider's responses for the tests: a two-step exchange
//! where the model calls `run_code`, gets a made-up result back and
//! answers. The second request replays the first response's items, so a
//! provider that rejects how they're lowered fails here. Each response's
//! raw stream is saved as `<dir>/<name>-1.sse` and `<name>-2.sse`, with
//! the fields that identify the account behind it blanked.
//!
//! ```sh
//! AVOUCH_BASE_URL=https://api.anthropic.com/v1 AVOUCH_API_KEY=… \
//!   AVOUCH_MODEL=claude-haiku-5-5 AVOUCH_PROTOCOL=messages \
//!   cargo run --example record -- tests/recorded messages-haiku
//! ```

#![expect(
    clippy::print_stdout,
    reason = "reporting what was recorded is the point"
)]

use std::env::var;
use std::path::Path;
use std::time::Duration;

use avouch::chat::Chat;
use avouch::http::{Call, Client, Endpoint};
use avouch::messages::Messages;
use avouch::responses::Responses;
use avouch::{Breakpoint, Codec, Item, ItemKind, Options, Output, Part, Request, Tool, Ttl};

type Failure = Box<dyn std::error::Error>;

const SCHEMA: &str = r#"{"type":"object","properties":{"code":{"type":"string","description":"JavaScript; what it returns is the result"}},"required":["code"]}"#;

#[tokio::main(flavor = "current_thread")]
async fn main() -> Result<(), Failure> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [dir, name] = args.as_slice() else {
        return Err("usage: record <dir> <name>".into());
    };
    let codec: &dyn Codec = match var("AVOUCH_PROTOCOL")?.as_str() {
        "responses" => &Responses,
        "chat" => &Chat,
        "messages" => &Messages,
        other => return Err(format!("unknown protocol {other}").into()),
    };
    let model = var("AVOUCH_MODEL")?;
    let tools = [Tool::new(
        "run_code",
        "Runs JavaScript and returns its result.",
        SCHEMA,
    )?];
    let options = Options {
        effort: var("AVOUCH_EFFORT").ok(),
        max_output: Some(4000),
        ..Options::default()
    };
    let mut items = vec![
        Item::system(
            "You are Max, the assistant in a group chat. Use run_code for arithmetic; don't do it in your head.",
        ),
        Item::user("[1] Ming: what is 2 to the 64th?"),
    ];
    let client = Client::new(Endpoint {
        api_key: Some(var("AVOUCH_API_KEY")?),
        idle_timeout: Duration::from_secs(120),
        ..Endpoint::new(var("AVOUCH_BASE_URL")?)
    })?;

    let first = step(
        &client,
        codec,
        &model,
        &items,
        &tools,
        &options,
        dir,
        &format!("{name}-1"),
    )
    .await?;
    items.extend(first.items.iter().cloned());
    for item in &first.items {
        if let ItemKind::ToolCall(call) = &item.kind {
            items.push(Item::new(ItemKind::ToolResult {
                call: call.id.clone(),
                parts: vec![Part::text("18446744073709551616")],
                error: false,
            }));
        }
    }
    step(
        &client,
        codec,
        &model,
        &items,
        &tools,
        &options,
        dir,
        &format!("{name}-2"),
    )
    .await?;
    Ok(())
}

/// Sends one request, saves the raw stream and reads it back.
#[expect(clippy::too_many_arguments, reason = "an example's plumbing")]
async fn step(
    client: &Client,
    codec: &dyn Codec,
    model: &str,
    items: &[Item],
    tools: &[Tool],
    options: &Options,
    dir: &str,
    name: &str,
) -> Result<Output, Failure> {
    let breakpoints = [
        Breakpoint {
            after: 0,
            ttl: Ttl::Short,
        },
        Breakpoint {
            after: items.len() - 1,
            ttl: Ttl::Short,
        },
    ];
    let request = Request {
        tools,
        breakpoints: &breakpoints,
        options: options.clone(),
        ..Request::new(model, items)
    };
    let raw = client.record(codec, &request).await?;
    let raw = redact(&String::from_utf8(raw)?);
    let path = Path::new(dir).join(format!("{name}.sse"));
    std::fs::write(&path, &raw)?;

    let output = Call::replay(codec, model, raw.into_bytes())
        .output()
        .await?;
    println!("{}:", path.display());
    for item in &output.items {
        println!("  {:?}", item.kind);
    }
    println!("  {:?}", output.usage);
    Ok(output)
}

/// Fields the tests don't need that would say whose account this was.
const IDENTIFYING: [&str; 3] = ["safety_identifier", "prompt_cache_key", "user"];

fn redact(text: &str) -> String {
    let mut text = text.to_owned();
    for field in IDENTIFYING {
        let key = format!(r#""{field}":""#);
        let mut from = 0;
        while let Some(start) = text[from..].find(&key).map(|at| from + at + key.len()) {
            let Some(length) = text[start..].find('"') else {
                break;
            };
            text.replace_range(start..start + length, "redacted");
            from = start;
        }
    }
    text
}
