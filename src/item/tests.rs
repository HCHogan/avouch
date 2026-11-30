#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use serde_json::{Value, json};

use super::*;

fn source(protocol: Protocol) -> Option<Source> {
    Some(Source {
        protocol,
        model: "m/é".into(),
    })
}

/// Items written out and read back are the items, every kind of each
/// with what is easy to lose: empty texts and files, no reasoning text,
/// provider data of any JSON, `null` among it.
#[test]
fn items_read_back_as_written() {
    let media = |mime: &str, data: &[u8]| Media {
        mime: mime.into(),
        data: Arc::from(data),
    };
    let kinds = [
        ItemKind::System {
            text: String::new(),
        },
        ItemKind::User {
            parts: vec![
                Part::text("[1] 甲：\u{0}\n"),
                Part::Image {
                    media: media("image/png", &[0, 255, 1]),
                },
                Part::Video {
                    media: media("video/mp4", &[]),
                },
            ],
        },
        ItemKind::User { parts: Vec::new() },
        ItemKind::Assistant { text: "好".into() },
        ItemKind::Reasoning { text: None },
        ItemKind::Reasoning {
            text: Some(String::new()),
        },
        ItemKind::ToolCall(ToolCall {
            id: String::new(),
            name: "run".into(),
            arguments: r#"{"co"#.into(),
        }),
        ItemKind::ToolResult {
            call: "c1".into(),
            parts: vec![Part::text("")],
            error: true,
        },
    ];
    let opaques = [
        None,
        Some(Value::Null),
        Some(json!({ "signature": "s", "n": [1, 2.5, null], "": {} })),
        Some(json!("raw")),
    ];
    for kind in kinds {
        for opaque in &opaques {
            for source in [None, source(Protocol::Messages)] {
                let item = Item {
                    kind: kind.clone(),
                    source,
                    opaque: opaque.clone(),
                };
                let written = serde_json::to_string(&item).unwrap();
                let read: Item = serde_json::from_str(&written).unwrap();
                assert_eq!(read, item, "{written}");
            }
        }
    }
}
