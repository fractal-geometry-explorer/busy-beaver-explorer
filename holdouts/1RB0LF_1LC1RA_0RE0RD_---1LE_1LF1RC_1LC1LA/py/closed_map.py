"""The closed form G of a reset (lean/ClosedMap.lean) against the loop of lean/Reset.lean (lean_map.py).

usage: python3 closed_map.py check N      G against F, restarts followed, for 6 <= t < N
       python3 closed_map.py orbit N      N resets from 44
"""
import sys


def G(t):
    """The next solid block after 1^t A>, t >= 6; None: the machine halts."""
    if t % 2 == 0:
        return 3 * (t // 2) + 1 + 2 * (t // 2 % 2)
    e = (t + 11) // 2
    s = e.bit_length() - 3
    if e + s + 2 > 1 << (s + 3):
        s += 1
    p, b = e + s, 1 << (s + 2)
    if p == b:
        return None
    if p + 2 == 2 * b:
        return 6 * b + s - 5 + 2 * (s % 2)
    return p + 2 * b - 7 + 2 * (p % 2)


def check(n):
    from lean_map import F
    halts = restarts = 0
    for t in range(6, n):
        s = F(("z", t))
        if s is not None and s[0] == "rs":
            restarts += 1
            s = F(s)
        assert G(t) == (None if s is None else s[1]), t
        halts += s is None
    print(f"6 <= t < {n}: no mismatch, {halts} halting, {restarts} restarts")


def orbit(n):
    t = 44
    for _ in range(n):
        t = G(t)
        if t is None:
            print("HALT")
            return
    print(f"{n} resets, no halt; the block has a length of {t.bit_length()} bits")


if __name__ == "__main__":
    {"check": check, "orbit": orbit}[sys.argv[1]](int(sys.argv[2]))
