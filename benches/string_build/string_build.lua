-- String building: makes texts and binaries of 100 to 200 KB by putting parts on
-- the end, a byte, a word, a number and a thousand bytes at a time. Lua puts the
-- parts in a table and joins that. Written for this suite.

local ROUNDS = 20
local LETTERS = 100000
local WORDS = 20000
local NUMBERS = 20000
local BLOCKS = 200
local BLOCK_SIZE = 1000
local BYTES = 100000
local FRAMES = 10000
local ALPHABET = { "a", "e", "i", "l", "n", "o", "r", "s", "t", "\n" }
local VOCABULARY = { "amber", "birch", "cedar", "delta", "ember", "flint", "grove", "heath" }

local byte, char, concat, floor = string.byte, string.char, table.concat, math.floor

local function next_seed(seed)
  return (seed * 1309 + 13849) % 65536
end

local function mix(h, v)
  return (h * 31 + v) % 1000000007
end

local function spell(n, seed)
  local parts = {}
  for k = 1, n do
    parts[k] = ALPHABET[seed % 10 + 1]
    seed = next_seed(seed)
  end
  return concat(parts)
end

local function list(n, seed)
  local parts, size = {}, 0
  for _ = 1, n do
    parts[size + 1] = ","
    parts[size + 2] = VOCABULARY[seed % 8 + 1]
    size = size + 2
    seed = next_seed(seed)
  end
  return concat(parts)
end

local function count(n, seed)
  local parts = {}
  for k = 1, n do
    parts[k] = seed .. ";"
    seed = next_seed(seed)
  end
  return concat(parts)
end

local function paste(n, block)
  local parts = {}
  for k = 1, n do
    parts[k] = block
  end
  return concat(parts)
end

local function encode(n, seed)
  local parts = {}
  for k = 1, n do
    parts[k] = char(seed % 256)
    seed = next_seed(seed)
  end
  return concat(parts)
end

local function frame(n, payload)
  local parts, size = {}, 0
  for k = n, 1, -1 do
    parts[size + 1] = char(floor(k / 256), k % 256)
    parts[size + 2] = payload
    size = size + 2
  end
  return concat(parts)
end

-- Reads every 97th byte and the length.
local function check(h, b)
  for i = 1, #b, 97 do
    h = mix(h, byte(b, i))
  end
  return mix(h, #b)
end

local function main()
  local seed, h = 42, 7
  for _ = 1, ROUNDS do
    local block = spell(BLOCK_SIZE, seed)
    local payload = VOCABULARY[seed % 8 + 1]
    h = check(h, spell(LETTERS, seed))
    h = check(h, list(WORDS, seed))
    h = check(h, count(NUMBERS, seed))
    h = check(h, paste(BLOCKS, block))
    h = check(h, encode(BYTES, seed))
    h = check(h, frame(FRAMES, payload))
    seed = next_seed(seed)
  end
  print(string.format("%d", h))
end

main()
