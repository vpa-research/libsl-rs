use wasm_minimal_protocol::{initiate_protocol, wasm_func};

initiate_protocol!();

#[wasm_func]
pub fn highlight(input: &[u8]) -> Vec<u8> {
    todo!()
}
