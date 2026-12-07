# avouch

LLM provider protocols that give back exactly what they were given.

avouch speaks three wire protocols: OpenAI's Responses, Chat Completions
(as OpenAI, DeepSeek, vLLM, llama.cpp and many gateways serve it), and
Anthropic's Messages. Each one is a `Codec`, with no I/O: a request
written in the protocol's terms, and a parser that reads its stream one
server-sent event at a time. A small client sends the request and reads
the stream.

```rust,no_run
use avouch::http::{Client, Endpoint};
use avouch::messages::Messages;
use avouch::{Delta, Item, Request};

# async fn run() -> Result<(), avouch::Error> {
let client = Client::new(Endpoint::new("https://api.anthropic.com/v1").key("sk-ant-…"))?;
let items = [Item::system("Be brief."), Item::user("What is 2 to the 64th?")];
let mut call = client.call(&Messages, &Request::new("claude-haiku-5-5", &items)).await?;
while let Some(delta) = call.next().await? {
    if let Delta::Text(text) = delta {
        print!("{text}");
    }
}
let output = call.finish()?; // the items to append to the conversation, and the usage
# Ok(()) }
```

## What it promises

- **What a model produced goes back to it byte for byte.** A conversation
  is a list of neutral `Item`s. What a provider sends that they don't model
  (Anthropic's signed thinking, OpenAI's encrypted reasoning, Gemini's
  thought signatures) is kept raw in `Item::opaque` and replayed unchanged
  to the same model. Another model never sees it.
- **A truncated response is never a complete one.** `finish` succeeds only
  after the protocol's final event. A stream that stops early is
  `Error::Truncated`, whatever came before it. So is one cut off at the
  output limit, which is `Error::Incomplete`; it still says what the call
  cost, since the provider bills it.
- **What streams is what is kept.** The text deltas put together are the
  final item's text.
- **A request the provider would refuse isn't sent.** For example, five
  cache marks to Messages, a one-hour mark after a five-minute one, or a
  tool call whose result isn't at the start of the next message.
- **What a request loses, it says.** Whatever else a protocol can't
  carry, it lowers as best it can and reports in `Lowered::losses` (and
  `Call::losses`): another model's reasoning left out, a video replaced by
  its placeholder, a cut-off tool call's arguments, a breakpoint that marks
  nothing. Each is typed, so a caller that expects one, such as reasoning
  dropped on a change of model, can pass over it.
- **The protocols need no runtime.** Without the default `http` feature,
  avouch is the codecs alone, with no I/O, async or runtime, and builds
  for `wasm32-unknown-unknown`: bring a transport, such as `fetch`.
- **One call is one attempt.** There are no retries and no background
  tasks. Dropping a call cancels it. The timeout is on silence, not on the
  whole call: a model may think for minutes, but a stalled connection
  fails in seconds. `Error::is_retryable` says whether trying again might
  help, and the caller decides.

## Common terms, protocol settings

What means the same everywhere is said once, and each codec writes it in
its own protocol's terms:

- `Breakpoint`: where the stable prefix of a request ends. Messages turns
  each one into a `cache_control` mark. Chat turns it into NInfer's
  `prompt_cache_breakpoint` when asked to. Responses ignores breakpoints,
  since OpenAI caches any prefix.
- `Options::effort`: how hard the model thinks.
- `Usage`: what a call cost, with cache reads, cache writes and reasoning
  counted separately.

What only one protocol has goes in `Request::ext`, typed. Examples are
`messages::Settings`, with its beta headers and thinking display, and
`chat::Settings`. A codec reads its own settings and ignores the rest, and
a `&dyn Codec` chosen at run time still sees them.

## Tested against real providers

`tests/recorded/` holds real streams from Claude, GPT, DeepSeek, Gemini
and Qwen. Each is a two-step tool-calling exchange, recorded with
`examples/record.rs` and replayed by `tests/replay.rs`.

## Proven

Three things are proven in Lean, on the Rust itself as
[Aeneas](https://github.com/AeneasVerif/aeneas) translates it. Where
Messages puts its cache marks: for any breakpoints, the marks are those
they ask for and the API takes, or the request is refused for a reason
that holds. Which message Messages puts each item in: no message is
empty, roles alternate, the tool results it sends are where the API takes
them or the request is refused for a reason that holds, and a longer
conversation keeps the request of a shorter one as its prefix. And where
a Chat answer's text is, apart from reasoning written inline in `<think>`
or as a heading: whatever deltas the content comes in, the text is what
the whole content says it is. See [`verify/`](verify/).

## License

MIT
