"""Checks the theorems of lean/Macro.lean, Events.lean and Sweeps.lean against the real run: at every E-record of the
first STEPS steps, the tape at the next E-record must be the one the theorems give.

usage: python3 check_events.py [STEPS]      (default 2*10^7)
"""
import collections
import sys

M = "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---"
S = "01100"
# name, cells left of the signal, the cells they and the first zone block `y` turn into
b = lambda n: "10" * n
TURNS = [  # longest context first
    ("turn_S1110", S + "10" + "1100", lambda y: S + "0" + b(3) + S + b(y)),
    ("turn_S110", S + "1100", lambda y: "00" + b(4) + S + b(y)),
    ("turn_x110", b(2) + "1100", lambda y: b(1) + "0" + b(3) + S + b(y)),
    ("turn_frozen3", "0111", lambda y: "0110" + "10" * (y + 2) + "10"),
    ("turn_S1_0", S + "100", lambda y: "01" + b(y + 6)),
    ("turn_S000", S + "00", lambda y: "01" + b(3) + S + b(y)),
    ("turn_S0_0", S + "0", lambda y: "0111010" + S + b(y)),
    ("turn0 (generic)", b(2) + "0", lambda y: "1" + b(y + 5)),
    ("turn_a010", "0100", lambda y: b(y + 5)),
    ("turn_a00", "1000", lambda y: "11010" + S + b(y)),
    ("turn_frozen", "011", lambda y: "0" + b(y + 4)),
    ("turn1 (generic)", "1", lambda y: "0" + b(y + 3)),
]

EDGE = ("turn_edge (no defect)", "", lambda y: b(2) + S + b(y))


def records(steps):
    """The cells left of the final `1 E>0` at every E-record, leading blanks cut."""
    tm = [(int(r[3 * s]), 1 if r[3 * s + 1] == "R" else -1, ord(r[3 * s + 2]) - 65) if r[3 * s] != "-" else None
          for r in M.split("_") for s in (0, 1)]
    size = 1 << 16
    t = bytearray(2 * size)
    p = lo = hi = size
    q = 0
    for _ in range(steps):
        w, d, q = tm[2 * q + t[p]]
        t[p] = w
        p += d
        if p < lo:
            lo = p
        elif p > hi:
            hi = p
            if q == 4 and t[p - 1]:
                yield t[lo:p - 1].translate(bytes([48, 49]) + bytes(254)).decode().lstrip("0")


def predict(x):
    """(theorems used, next record), or (reason, None) where the theorems do not apply."""
    left, zone = "0" * 12 + x, []
    while True:                 # the zone is the longest suffix `<y> S <w1> S ... S <z>`
        n = 0
        while left.endswith("10", 0, len(left) - 2 * n):
            n += 1
        zone.insert(0, n)
        left = left[:len(left) - 2 * n]
        if not left.endswith(S):
            break
        left = left[:-5]
    for name, cells, result in [EDGE] if not left.strip("0") else TURNS:
        if left.endswith(cells):
            break
    else:
        return "other defect: ..." + left[-8:], None
    base = left[:-len(cells)]
    if len(zone) == 1:
        if zone[0] < 2:
            return "zone of one block below 2", None
        return (name, "sweep_single"), base + result(zone[0] - 2)
    y, z = zone[0], zone[-1]
    new = base + result(y) + "".join(S + b(w) for w in zone[1:-1])
    if z >= 2:
        return (name, "sweep_two"), new + S + b(z - 2)
    return (name, "sweep_one" if z else "sweep_zero"), new + (b(2) if z else "011")


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 2 * 10 ** 7
    count, bad, last = collections.Counter(), collections.Counter(), None
    for x in records(steps):
        if last is not None:
            key, y = last
            count[key] += 1
            bad[key] += y is not None and y.lstrip("0") != x
        last = predict(x)
    for key, n in count.most_common():
        print(n, *([key] if isinstance(key, str) else key), "  MISMATCHES %d" % bad[key] if bad[key] else "")
    print("records", sum(count.values()), "mismatches", sum(bad.values()))


if __name__ == "__main__":
    main()
