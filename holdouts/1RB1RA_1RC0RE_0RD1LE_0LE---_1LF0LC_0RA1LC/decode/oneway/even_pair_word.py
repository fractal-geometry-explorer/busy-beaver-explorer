#!/usr/bin/env python3
"""Two words with separated walls that make an even pair (plain simulation, under a second).

    python3 even_pair_word.py

The front part of each word uses only 1 and 3 and sends a chosen order of passing trips to the walls behind it:
w = plain pass (W, p = 2), a = S with x = 2, b = S with x = 4. For the first word the order is a a www a w^6 a, then plain passes.
"""
from separated import SEPARATED, START, step

WORDS = [
    ("1131313131313131313131313131313131313131313131313131313131313131313131311131313131313131313111311", "434333"),
    ("113131313131313131313131313131313131313131313131313131313131313131313111313131313131313111313", "41141111111"),
]


def main():
    for front, walls in WORDS:
        q = 0
        for a in front + walls:
            q = SEPARATED[q][int(a)]  # fails if the word is not of the separated form
        word = [int(a) for a in front + walls + "13" * 60]
        for trip in range(1, 1000):
            state, out = START, []
            for a in word:
                state, new = step(state, a)
                out += new
            word = out  # an unfinished last entry is dropped; it lies far to the right
            at = next((i for i in range(len(word) - 1) if word[i] % 2 == word[i + 1] % 2 == 0), None)
            if at is not None:
                print(f"{len(front + walls)} entries: even pair {word[at]} {word[at + 1]} after trip {trip}, at entry {at + 1}")
                break
        else:
            raise SystemExit("no even pair")


if __name__ == "__main__":
    main()
