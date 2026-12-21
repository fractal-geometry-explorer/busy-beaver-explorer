"""Word-level visit law of 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- (rules of lean/Visit.lean, H28035).
A round: X = 1 0 S receives one visit at offset 0 and becomes X'; the next round's X is 1 0 X'.
n visits to the stream at p are processed block by block, left to right (nested visits act only to the right)."""
import sys
class Halt(Exception): pass
class Outside(Exception): pass

def visits(w, p, n, ev):
    """n visits to the stream at offset p of the bytearray w (extended with 0s as needed). Returns stop offset."""
    while True:
        if p + 6 > len(w): w.extend(b'\0' * (p + 64 - len(w)))
        a, b, c, d, e = w[p], w[p+1], w[p+2], w[p+3], w[p+4]
        if a == 0:
            w[p] = 1; n -= 1
            if n == 0: return p
            continue
        if b == 0 and c == 0:          # 100: n visits -> 000 (n odd) / 100 (n even), ceil(n/2) nested
            w[p] = 1 if n % 2 == 0 else 0
            n = (n + 1) // 2; p += 3; continue
        if b == 1 and c == 0:          # 110: first visit -> 000 + 1 nested, then as 000
            w[p] = 0; w[p+1] = 0
            # remaining n-1 visits to 000: odd count 2k+1 -> 100, k nested; even 2k+2 -> 000, k+1 nested
            r = n - 1
            nested = 1 + (r // 2)
            w[p] = 1 if r % 2 == 1 else 0
            n = nested; p += 3; continue
        if b == 0 and c == 1 and d == 0:   # 1010: 2 nested per visit
            n = 2 * n; p += 4; continue
        if b == 0 and c == 1 and d == 1:   # 1011 -> 0001, no nested
            ev.append(p)
            w[p] = 0; w[p+1] = 0; w[p+2] = 0; w[p+3] = 1; n -= 1
            if n == 0: return p
            continue
        if b == 1 and c == 1 and d == 1: raise Halt(p)
        if b == 1 and c == 1 and d == 0 and e == 1:   # 11101 -> 10101
            w[p+1] = 0; n -= 1
            if n == 0: return p
            continue
        raise Outside(p)

def run(word, R, trace=None):
    S = bytearray(word)
    ev = []
    for r in range(1, R + 1):
        X = bytearray([1, 0]) + S
        F = visits(X, 0, 1, ev)
        S = X
        if trace is not None: trace(r, X, F)
    return S, ev

if __name__ == '__main__':
    w = [int(ch) for ch in sys.argv[1]]; R = int(sys.argv[2])
    try:
        S, ev = run(w, R); print('SURVIVE', R, 'n1011', len(ev))
    except Halt as h: print('HALT', h)
    except Outside as o: print('OUTSIDE', o)
