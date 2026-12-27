"""The cycle map of DeepMind's cryptids PR 121 (cycleList, cycleValue) for this machine, and the race it leaves.

Port of the Lean definitions in M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA.lean (PR 121 head): chain starts
C(0, 2, L, 0, [0]) with every entry of L odd, first L = [5, 5, 1]; the machine halts during a cycle iff 1 + V(L) is a
power of two, V(L) = sum c_i 2^i + 2^|L|. A halt needs the cascade to carry through the whole tail (the stack after
its leading ones) and leave B = 2^j - 2; the script counts those full carries and the nearest miss. Trusted Python, checked against the two `example`s of the Lean file.

usage: python3 cycle_pr121.py CYCLES     (40,000 cycles take about a minute)
"""
import math
import sys


def cascade(B, L, R):
    L, R = list(L), list(R)
    while True:
        if B % 2 == 1:
            return B, L, R
        if not L:
            if B <= 2:
                return None
            R.insert(0, B // 2)
            B = B // 2 - 1
            continue
        c = L.pop(0)
        R.insert(0, B // 2)
        B = c + B // 2


def shift(b, r, R, L):
    for e in R:
        L.insert(0, b)
        b, r = r, e
    return b, L, r


def cycle_list(L):
    x = cascade(2, L, [0])
    if x is None or not x[2]:
        return None
    B, Lr, R = x
    b = (Lr[0] + 1 if Lr else 0) + 1
    return shift(b, B + 2, [R[0] - 1] + R[1:], list(Lr[1:]))[1]


def value(L):
    v = 1
    for c in reversed(L):
        v = c + 2 * v
    return v


def main(n):
    assert cycle_list([5, 5, 1]) == [3, 3, 7, 1] and cycle_list([1, 1, 19, 5]) == [1, 1, 9, 17, 1]
    L, expected, full, best = [5, 5, 1], 0.0, 0, (10 ** 9, 0, 0)
    for i in range(1, n + 1):
        k = 0
        while k < len(L) and L[k] == 1:
            k += 1
        T = L[k:]
        assert value(L) + 1 == 2 ** k * (1 + value(T))
        t = 1 + value(T)
        b = t.bit_length()
        if i > 20:
            expected += 1 / (t * math.log(2))
        B, j = 2, 0                      # the cascade on the tail: does it carry through every entry?
        while j < len(T) and B % 2 == 0:
            B, j = T[j] + B // 2, j + 1
        if B % 2 == 0:
            full += 1
            near = min(abs(B + 2 - 2 ** e) for e in range(2, B.bit_length() + 2))
            if near < best[0] and B > 100:
                best = (near, i, B)
        if i % (n // 8) == 0:
            print(f"cycle {i}: |L| = {len(L)}, leading ones {k}, tail {len(T)} entries, 1 + V(tail) has {b} bits, "
                  f"sum(L) = {sum(L)}, full carries {full}, nearest miss |B + 2 - 2^j| = {best[0]} (cycle {best[1]}, B = {best[2]}), "
                  f"random-model expected hits so far {expected:.2f}", flush=True)
        L = cycle_list(L)
        if L is None:
            print(f"HALT in cycle {i}")
            return
    print(f"{n} cycles, no halt")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 40000)
