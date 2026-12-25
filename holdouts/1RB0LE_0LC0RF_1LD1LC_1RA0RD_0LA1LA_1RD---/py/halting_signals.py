#!/usr/bin/env python3
"""Three signals that make the left half halt (README, "Can the left half halt at all?").

The left half starts as in the machine's own run at the boundary -3: a single 1 next to the boundary, blank beyond.  Token 0
sends the head in as E (answer F) and E (answer A); token 1 first sends C (answer D) and D (answer A).  Every answer before the
halt is the one a settled level gives.  The signals were found by c/halting_signal_search.cpp; they are not the machine's own.
"""
TM = "1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---".split("_")
SIGNALS = [
    (
        "10110111110101111111111010100110100110110000101011000100001111100110001000001001000011100100101101"
    ),
    (
        "1011000111100000101111001111100010111100110111101011100011011000111101101011000001101100100010111010"
        "0101111111"
    ),
    (
        "0001111011100110001001001000110100000111001011010110110011011110010000010110001111111111001000000001"
        "0011100111010001010001011011111010100000000101011011010100111011111010101010100000111110000101010100"
        "110011000010101100010011000001010101011001011001"
    ),
]


def feed(signal):
    """Number of tokens read when the machine halts, with the halting state, or None."""
    tape = {0: 1}                                       # cell -> symbol, counted leftwards from the boundary
    for n, token in enumerate(signal, 1):
        for q, answer in [("C", "D"), ("D", "A")] * int(token) + [("E", "F"), ("E", "A")]:
            pos = 0
            while pos >= 0:
                b = tape.get(pos, 0)
                move = TM[ord(q) - 65][3 * b:3 * b + 3]
                if move == "---":
                    return n, q
                tape[pos] = int(move[0])
                pos += 1 if move[1] == "L" else -1
                q = move[2]
            assert q == answer, (n, q, answer)
    return None


for signal in SIGNALS:
    end = feed(signal)
    print(f"signal of {len(signal)} tokens: halt at token {end[0]} in state {end[1]}")
