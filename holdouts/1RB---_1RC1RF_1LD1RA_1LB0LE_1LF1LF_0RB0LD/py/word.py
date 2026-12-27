"""One round of 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD as a map on binary words (lean/Word.lean: pass, next).

At the start of a round B is on the first cell of a word w, with blank tape on both sides.  w is read in pieces 10 and
010 up to the first 11 or 00, where the head turns; 011 halts.  On the way back the pieces are rewritten from right to
left in state E or D.  From blank tape the first round starts on 101.

usage: python3 py/word.py --check    50,000 random words against the machine, one round each
       python3 py/word.py N [WORD]   print the first N words from WORD (default 101)
"""
import random
import sys


def next_word(w):
    """The word one round later; None where the machine halts."""
    pieces, i = [], 0
    while True:
        a, b, c = (w[i:i + 3] + "000")[:3]
        if a + b == "10":
            pieces.append("10")
            i += 2
        elif a + b == "01":
            if c == "1":
                return None
            pieces.append("010")
            i += 3
        else:
            break
    out, st = ["00" if a == "1" else "01"], "E"
    for p in reversed(pieces):
        if p == "010":
            out.append("001" if st == "E" else "010")
        else:
            out.append("01" if st == "E" else "00")
            st = "D" if st == "E" else "E"
    return ("1" if st == "E" else "01") + "".join(reversed(out)) + w[i + 2:]


TB = {"A": [("1", 1, "B"), None], "B": [("1", 1, "C"), ("1", 1, "F")], "C": [("1", -1, "D"), ("1", 1, "A")],
      "D": [("1", -1, "B"), ("0", -1, "E")], "E": [("1", -1, "F"), ("1", -1, "F")], "F": [("0", 1, "B"), ("0", -1, "D")]}


def machine_round(w):
    """The same round on the machine: up to B on the first cell of the next word."""
    t, p, s = list("00000" + w + "0" * 60), 5, "B"
    while True:
        e = TB[s][int(t[p])]
        if e is None:
            return None
        left = p < 5
        t[p] = e[0]
        p += e[1]
        s = e[2]
        if left and s == "B":
            return "".join(t[p:])


def check():
    rnd, halts = random.Random(1), 0
    for _ in range(50000):
        w = "".join(rnd.choice(["010", "10", "00", "11", "1", "010"]) for _ in range(rnd.randint(0, 8)))
        a, b = next_word(w), machine_round(w)
        assert (a is None and b is None) or (a and b and a.rstrip("0") == b.rstrip("0")), w
        halts += a is None
    print(f"50,000 random words: one round of the map equals the machine every time ({halts} halts)")


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        check()
    elif len(sys.argv) > 1:
        w = sys.argv[2] if len(sys.argv) > 2 else "101"
        for n in range(int(sys.argv[1])):
            print(n, w)
            w = next_word(w)
            if w is None:
                print(n + 1, "HALT")
                break
    else:
        print(__doc__)
