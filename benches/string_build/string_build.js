// String building: makes texts and binaries of 100 to 200 KB by putting parts on
// the end, a byte, a word, a number and a thousand bytes at a time. JavaScript adds
// to a string, and puts bytes in an array. Written for this suite.

const ROUNDS = 20;
const LETTERS = 100000;
const WORDS = 20000;
const NUMBERS = 20000;
const BLOCKS = 200;
const BLOCK_SIZE = 1000;
const BYTES = 100000;
const FRAMES = 10000;
const ALPHABET = ["a", "e", "i", "l", "n", "o", "r", "s", "t", "\n"];
const VOCABULARY = ["amber", "birch", "cedar", "delta", "ember", "flint", "grove", "heath"];

function next(seed) {
  return (seed * 1309 + 13849) % 65536;
}

function mix(h, v) {
  return (h * 31 + v) % 1000000007;
}

function spell(n, seed) {
  let out = "";
  for (let k = 0; k < n; k++) {
    out += ALPHABET[seed % 10];
    seed = next(seed);
  }
  return out;
}

function list(n, seed) {
  let out = "";
  for (let k = 0; k < n; k++) {
    out += "," + VOCABULARY[seed % 8];
    seed = next(seed);
  }
  return out;
}

function count(n, seed) {
  let out = "";
  for (let k = 0; k < n; k++) {
    out += `${seed};`;
    seed = next(seed);
  }
  return out;
}

function paste(n, block) {
  let out = "";
  for (let k = 0; k < n; k++) out += block;
  return out;
}

function encode(n, seed) {
  const out = [];
  for (let k = 0; k < n; k++) {
    out.push(seed % 256);
    seed = next(seed);
  }
  return Uint8Array.from(out);
}

function frame(n, payload) {
  const out = [];
  for (let k = n; k > 0; k--) {
    out.push(k >> 8, k & 255);
    for (const b of payload) out.push(b);
  }
  return Uint8Array.from(out);
}

// Reads every 97th byte and the length.
function check(h, b) {
  for (let i = 0; i < b.length; i += 97) h = mix(h, b[i]);
  return mix(h, b.length);
}

function checkText(h, text) {
  return check(h, Buffer.from(text));
}

function main() {
  let seed = 42;
  let h = 7;
  for (let n = 0; n < ROUNDS; n++) {
    const block = spell(BLOCK_SIZE, seed);
    const payload = Buffer.from(VOCABULARY[seed % 8]);
    h = checkText(h, spell(LETTERS, seed));
    h = checkText(h, list(WORDS, seed));
    h = checkText(h, count(NUMBERS, seed));
    h = checkText(h, paste(BLOCKS, block));
    h = check(h, encode(BYTES, seed));
    h = check(h, frame(FRAMES, payload));
    seed = next(seed);
  }
  console.log(String(h));
}

main();
