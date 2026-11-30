#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use serde_json::{Value, json};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

use super::*;
use crate::chat::Chat;
use crate::{Item, ItemKind, Options};

/// How long a test's provider pauses: long against the rest of a call on
/// localhost.
const PAUSE: Duration = Duration::from_millis(30);

async fn serve() -> (TcpListener, Client) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let endpoint = Endpoint {
        base_url: format!("http://{}/v1/", listener.local_addr().unwrap()),
        api_key: Some("sk-test".into()),
        headers: vec![("x-team".into(), "max".into())],
        idle_timeout: Duration::from_millis(300),
    };
    (listener, Client::new(endpoint).unwrap())
}

/// Accepts one request: its head and its JSON body.
async fn accept(listener: &TcpListener) -> (TcpStream, String, Value) {
    let (mut socket, _) = listener.accept().await.unwrap();
    let mut seen = Vec::new();
    let mut buffer = [0; 4096];
    let head_end = loop {
        let n = socket.read(&mut buffer).await.unwrap();
        seen.extend_from_slice(&buffer[..n]);
        if let Some(end) = seen.windows(4).position(|w| w == b"\r\n\r\n") {
            break end + 4;
        }
    };
    let head = String::from_utf8_lossy(&seen[..head_end]).to_lowercase();
    let length: usize = head
        .lines()
        .find_map(|line| line.strip_prefix("content-length: "))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    while seen.len() < head_end + length {
        let n = socket.read(&mut buffer).await.unwrap();
        seen.extend_from_slice(&buffer[..n]);
    }
    let body = serde_json::from_slice(&seen[head_end..]).unwrap();
    (socket, head, body)
}

async fn respond(socket: &mut TcpStream, status: &str, content_type: &str) {
    let head =
        format!("HTTP/1.1 {status}\r\ncontent-type: {content_type}\r\nconnection: close\r\n\r\n");
    socket.write_all(head.as_bytes()).await.unwrap();
}

async fn send(socket: &mut TcpStream, text: &str) {
    socket.write_all(text.as_bytes()).await.unwrap();
    socket.flush().await.unwrap();
}

fn data(chunk: &Value) -> String {
    format!("data: {chunk}\n\n")
}

fn items() -> [Item; 1] {
    [Item::user("morning")]
}

#[tokio::test]
async fn a_streamed_call() {
    let (listener, client) = serve().await;
    let server = async {
        let (mut socket, head, body) = accept(&listener).await;
        assert!(head.starts_with("post /v1/chat/completions "), "{head}");
        assert!(head.contains("authorization: bearer sk-test"));
        assert!(head.contains("x-team: max"));
        assert!(head.contains("x-session-id: chat-7"));
        assert_eq!(body["stream"], true);
        respond(&mut socket, "200 OK", "text/event-stream").await;
        // A keep-alive comment, a pause, then an event split across writes.
        send(&mut socket, ": keep-alive\n\n").await;
        tokio::time::sleep(PAUSE).await;
        let delta = json!({ "choices": [{ "index": 0, "delta": { "content": "hi" } }] });
        let text = data(&delta);
        let (first, second) = text.split_at(10);
        send(&mut socket, first).await;
        send(&mut socket, second).await;
        let finish = json!({ "choices": [{ "index": 0, "delta": {}, "finish_reason": "stop" }] });
        send(&mut socket, &data(&finish)).await;
        send(&mut socket, "data: [DONE]\n\n").await;
    };
    let items = items();
    let call = async {
        let request = Request {
            options: Options {
                session: Some("chat-7".into()),
                ..Options::default()
            },
            ..Request::new("deepseek-pro", &items)
        };
        let mut call = client.call(&Chat, &request).await.unwrap();
        let mut deltas = Vec::new();
        while let Some(delta) = call.next().await.unwrap() {
            deltas.push(delta);
        }
        let timing = call.timing();
        (deltas, timing, call.finish().unwrap())
    };
    let ((deltas, timing, output), ()) = tokio::join!(call, server);
    assert_eq!(deltas, [Delta::Text("hi".into())]);
    // The keep-alive isn't output, and the pause is the longest quiet.
    let first = timing.first.unwrap();
    assert!(first >= PAUSE && timing.quiet >= PAUSE, "{timing:?}");
    assert!(
        timing.took >= first && timing.took >= timing.quiet,
        "{timing:?}"
    );
    assert_eq!(
        output.items[0].kind,
        ItemKind::Assistant { text: "hi".into() }
    );
}

#[tokio::test]
async fn silence_and_cut_offs() {
    let (listener, client) = serve().await;
    let delta = json!({ "choices": [{ "index": 0, "delta": { "content": "hi" } }] });
    let server = async {
        // Stops sending, without closing.
        let (mut socket, ..) = accept(&listener).await;
        respond(&mut socket, "200 OK", "text/event-stream").await;
        send(&mut socket, &data(&delta)).await;
        let silent = socket;
        // Closes before the response completes.
        let (mut socket, ..) = accept(&listener).await;
        respond(&mut socket, "200 OK", "text/event-stream").await;
        send(&mut socket, &data(&delta)).await;
        drop(socket);
        // Open until the test is done with it.
        silent
    };
    let items = items();
    let calls = async {
        let request = Request::new("deepseek-pro", &items);
        let hi = Some(Delta::Text("hi".into()));
        let mut silent = client.call(&Chat, &request).await.unwrap();
        assert_eq!(silent.next().await.unwrap(), hi);
        let idle = silent.next().await.unwrap_err();

        let mut cut = client.call(&Chat, &request).await.unwrap();
        assert_eq!(cut.next().await.unwrap(), hi);
        assert_eq!(cut.next().await.unwrap(), None);
        (idle, cut.finish().unwrap_err())
    };
    let ((idle, cut), _socket) = tokio::join!(calls, server);
    assert!(matches!(idle, Error::Idle(_)), "{idle:?}");
    assert!(matches!(cut, Error::Truncated), "{cut:?}");
    assert!(idle.is_retryable() && cut.is_retryable());
}

#[tokio::test]
async fn an_error_status() {
    let (listener, client) = serve().await;
    let server = async {
        let (mut socket, ..) = accept(&listener).await;
        respond(&mut socket, "529 Overloaded", "application/json").await;
        send(
            &mut socket,
            r#"{"type":"error","error":{"type":"overloaded_error"}}"#,
        )
        .await;
    };
    let items = items();
    let call = async { client.call(&Chat, &Request::new("m", &items)).await };
    let (result, ()) = tokio::join!(call, server);
    let error = result.unwrap_err();
    assert!(
        matches!(error, Error::Status { status: 529, .. }),
        "{error:?}"
    );
    assert!(error.is_retryable());
}
