# String building: makes texts and binaries of 100 to 200 KB by putting parts on
# the end, a byte, a word, a number and a thousand bytes at a time. Python joins a
# list for a text, and appends to a bytearray. Written for this suite.

ROUNDS = 20
LETTERS = 100000
WORDS = 20000
NUMBERS = 20000
BLOCKS = 200
BLOCK_SIZE = 1000
BYTES = 100000
FRAMES = 10000
ALPHABET = ["a", "e", "i", "l", "n", "o", "r", "s", "t", "\n"]
VOCABULARY = ["amber", "birch", "cedar", "delta", "ember", "flint", "grove", "heath"]


def next_seed(seed):
    return (seed * 1309 + 13849) % 65536


def mix(h, v):
    return (h * 31 + v) % 1000000007


def spell(n, seed):
    parts = []
    for _ in range(n):
        parts.append(ALPHABET[seed % 10])
        seed = next_seed(seed)
    return "".join(parts)


def listed(n, seed):
    parts = []
    for _ in range(n):
        parts.append(",")
        parts.append(VOCABULARY[seed % 8])
        seed = next_seed(seed)
    return "".join(parts)


def count(n, seed):
    parts = []
    for _ in range(n):
        parts.append(f"{seed};")
        seed = next_seed(seed)
    return "".join(parts)


def paste(n, block):
    parts = []
    for _ in range(n):
        parts.append(block)
    return "".join(parts)


def encode(n, seed):
    out = bytearray()
    for _ in range(n):
        out.append(seed % 256)
        seed = next_seed(seed)
    return out


def frame(n, payload):
    out = bytearray()
    for k in range(n, 0, -1):
        out += k.to_bytes(2, "big")
        out += payload
    return out


# Reads every 97th byte and the length.
def check(h, b):
    for i in range(0, len(b), 97):
        h = mix(h, b[i])
    return mix(h, len(b))


def check_text(h, text):
    return check(h, text.encode())


def main():
    seed = 42
    h = 7
    for _ in range(ROUNDS):
        block = spell(BLOCK_SIZE, seed)
        payload = VOCABULARY[seed % 8].encode()
        h = check_text(h, spell(LETTERS, seed))
        h = check_text(h, listed(WORDS, seed))
        h = check_text(h, count(NUMBERS, seed))
        h = check_text(h, paste(BLOCKS, block))
        h = check(h, encode(BYTES, seed))
        h = check(h, frame(FRAMES, payload))
        seed = next_seed(seed)
    print(h)


main()
