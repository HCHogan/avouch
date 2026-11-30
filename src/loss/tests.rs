#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use std::sync::Arc;

use serde_json::json;

use super::*;
use crate::chat::{self, Chat};
use crate::messages::Messages;
use crate::responses::Responses;
use crate::{Breakpoint, Codec, Extensions, Media, ToolCall, Ttl};

fn from(
    protocol: Protocol,
    model: &str,
    kind: ItemKind,
    opaque: Option<serde_json::Value>,
) -> Item {
    Item {
        kind,
        source: Some(Source {
            protocol,
            model: model.into(),
        }),
        opaque,
    }
}

fn call(id: &str, arguments: &str) -> ItemKind {
    ItemKind::ToolCall(ToolCall {
        id: id.into(),
        name: "run".into(),
        arguments: arguments.into(),
    })
}

/// What each protocol says it left out of one request, which has some of
/// everything that can be.
#[test]
fn what_each_protocol_leaves_out() {
    let clip = Media {
        mime: "video/mp4".into(),
        data: Arc::from(&b"clip"[..]),
    };
    let items = [
        // 0: another model's reasoning, and 1: its signed call.
        from(
            Protocol::Chat,
            "flash",
            ItemKind::Reasoning { text: None },
            Some(json!({ "message": {} })),
        ),
        from(
            Protocol::Chat,
            "flash",
            call("c1", "{}"),
            Some(json!({ "extra_content": {} })),
        ),
        // 2: a result with a video in it.
        Item::new(ItemKind::ToolResult {
            call: "c1".into(),
            parts: vec![Part::text("shot"), Part::Video { media: clip }],
            error: false,
        }),
        // 3: a call cut off midway, of no model's, and its result.
        Item::new(call("c2", r#"{"co"#)),
        Item::new(ItemKind::ToolResult {
            call: "c2".into(),
            parts: vec![Part::text("cut off")],
            error: true,
        }),
        Item::user("go on"),
    ];
    let breakpoints = [
        Breakpoint {
            after: 0,
            ttl: Ttl::Short,
        },
        Breakpoint {
            after: 5,
            ttl: Ttl::Short,
        },
    ];
    let request = |model| crate::Request {
        breakpoints: &breakpoints,
        ext: Extensions::default().with(chat::Settings {
            explicit_breakpoints: true,
        }),
        ..crate::Request::new(model, &items)
    };
    let losses = |codec: &dyn Codec, model| codec.body(&request(model)).unwrap().losses;
    let foreign = [Loss::Reasoning { item: 0 }, Loss::Opaque { item: 1 }];

    // Responses takes no video, and caches without marks.
    let mut expected = foreign.to_vec();
    expected.push(Loss::Video { item: 2 });
    assert_eq!(losses(&Responses, "luna"), expected);

    // Chat marks only user items.
    let mut expected = foreign.to_vec();
    expected.insert(1, Loss::Breakpoint { after: 0 });
    assert_eq!(losses(&Chat, "qwen"), expected);

    // Messages: the first breakpoint ends where there is no block yet,
    // and the cut-off call goes as an empty object.
    let expected = [
        Loss::Reasoning { item: 0 },
        Loss::Breakpoint { after: 0 },
        Loss::Opaque { item: 1 },
        Loss::Video { item: 2 },
        Loss::Arguments { item: 3 },
    ];
    assert_eq!(losses(&Messages, "haiku"), expected);

    // Its own reasoning, replayed as it came, is nothing lost; a mark on
    // its thinking block is.
    let thinking = json!({ "type": "thinking", "thinking": "t", "signature": "s" });
    let own = [
        Item::user("hi"),
        from(
            Protocol::Messages,
            "haiku",
            ItemKind::Reasoning { text: None },
            Some(thinking),
        ),
    ];
    let marks = [Breakpoint {
        after: 1,
        ttl: Ttl::Short,
    }];
    let request = crate::Request {
        breakpoints: &marks,
        ..crate::Request::new("haiku", &own)
    };
    assert_eq!(
        Messages.body(&request).unwrap().losses,
        [Loss::Breakpoint { after: 1 }]
    );
}
