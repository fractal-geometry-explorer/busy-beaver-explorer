"""The rule one read of the tail applies to it (1RB1R?_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- twins).

Right of the last place where F turns, the tape is a string of 3-cell digits, least significant on the left:
    '.' = 000 (zero)   'X' = 101 (one)   'b' = 001 (two)   'a' = 100 (a hole)
A read of the tail (D entering it at its left end) adds one, as a base-3 counter whose holes swallow an increment:
    . w -> X w        X w -> b w        a w -> . w                    (no carry)
    b^k . w -> .^k X w          b^k X w -> .^(k-1) a b w          b^k a w -> .^(k-1) a . w     (k >= 1, carry)
and a carry over the whole string appends a digit:  b^k -> .^k X.
Each line is a theorem in lean/Tail.lean (py/gen_tail.py), for every k and any tape to the right.

The tail can also hold markers 0101 ('|' below) between stretches of digits. A carry that runs over a whole stretch
b^k (k >= 1) up to a marker leaves .^(k-1) X before it and goes on as a read of the stretch after it:
    b^k | w -> .^(k-1) X | inc(w)
(lean/Tail.lean: marker_in takes D over b^k and the marker to the next stretch with the cells 0 1 0 to its left,
the context every rule above starts from; marker_out brings C back and writes .^(k-1) X.)
"""


def inc(w):
    """One read of the tail; w is a string over . X a b."""
    if not w:
        return "X"
    c = w[0]
    if c == ".":
        return "X" + w[1:]
    if c == "X":
        return "b" + w[1:]
    if c == "a":
        return "." + w[1:]
    k = len(w) - len(w.lstrip("b"))
    rest = w[k:]
    if not rest or rest[0] == ".":
        return "." * k + "X" + rest[1:]
    if rest[0] == "X":
        return "." * (k - 1) + "ab" + rest[1:]
    return "." * (k - 1) + "a." + rest[1:]


def inc_marked(w):
    """One read of a tail written with markers '|' between stretches of digits."""
    head, sep, rest = w.partition("|")
    if sep and head and set(head) == {"b"}:
        return "." * (len(head) - 1) + "X|" + inc_marked(rest)
    return inc(head) + sep + rest


DIGIT = {"000": ".", "101": "X", "001": "b", "100": "a"}


def read(cells):
    """Cells as digits and markers ('|' for 0101), or None if they do not parse."""
    out = []
    i = 0
    while i + 3 <= len(cells):
        d = DIGIT.get(cells[i:i + 3])
        if d is not None:
            out.append(d); i += 3
        elif cells[i:i + 4] == "0101":
            out.append("|"); i += 4
        else:
            return None
    return "".join(out) if cells[i:].strip("0") == "" else None


if __name__ == "__main__":
    import sys
    w = sys.argv[1] if len(sys.argv) > 1 else ""
    for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 30):
        print(w)
        w = inc(w)
