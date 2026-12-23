"""The D/E system of 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC as one row of digits 0, 1, 2 and a token b.

Left of the head the pairs 0 = 01 and 1 = 11 are the digits 0 and 1; right of the head a = 10, 0 = 01, 1 = 11 are the
digits 0, 1, 2 and b = 00 is a token (the blank is b too).  Then the twelve pair moves are

    D (moving left):   1 -> 2, go on;      0 -> 1, turn into E
    E (moving right):  0, 1: pass;         a 2 with x on its left:   1 2 -> 0 0     0 2 -> 2 b     then D, left of the pair
                       the token b with y on its right:   b 0 -> 2 b    b 2 -> 2 1    b b -> 2 1    b 1 -> HALT   then D, left of the pair

A round starts with E at the blank end (b b -> 2 1) and ends when every digit is 0 or 1 again.

usage: python3 digits.py check [rounds]     the digit system against the pair moves of the README, cell by cell
       python3 digits.py random [regions] [rounds]   gain/loss words that never occur, on random regions
"""
import sys, random, re, os

def digit_round(T):
    """T: list of digits 0/1 (the whole tape left of E).  One round of the digit system; returns the trace of
    (tape, head, state) if trace else None; 'H' on a halt, 'E' if the head leaves on the left."""
    T.append('b'); T.append('b')
    p = len(T) - 2; st = 'E'
    while True:
        if st == 'D':
            if p < 0: return 'E'
            if T[p] == 1: T[p] = 2; p -= 1
            else: T[p] = 1; p += 1; st = 'E'
        else:
            if p == len(T): return T
            y = T[p]
            if y in (0, 1): p += 1
            elif y == 2:
                if p == 0: return 'E'
                if T[p - 1] == 1: T[p - 1] = 0; T[p] = 0
                else: T[p - 1] = 2; T[p] = 'b'
                p -= 2; st = 'D'
            else:
                z = T[p + 1] if p + 1 < len(T) else 'b'
                if z == 1: return 'H'
                if p + 1 == len(T): T.append('b')
                if z == 0: T[p] = 2; T[p + 1] = 'b'
                else: T[p] = 2; T[p + 1] = 1
                p -= 1; st = 'D'

def pair_round(L):
    """The same round with the pair moves, as two stacks (B's moves composed as in the README)."""
    W = ['0', '1']; st = 'D'                           # E> b b -> <D 1 0 at the blank end
    while st == 'D' or W:
        if st == 'D':
            if not L: return 'E'
            x = L.pop()
            if x == '1': W.append('1')                 # 1 <D -> <D 1
            else: L.append('1'); st = 'E'              # 0 <D -> 1 E>
        else:
            x = W.pop()
            if x == 'a': L.append('0')                 # E> a -> 0 E>
            elif x == '0': L.append('1')               # E> 0 -> 1 E>
            elif x == '1':
                if not L: return 'E'
                y = L.pop()                            # 1 E> 1 -> <D a a        0 E> 1 -> <D 1 b
                W.extend('aa' if y == '1' else 'b1'); st = 'D'
            else:
                y = W.pop() if W else 'b'              # E> b 1, E> b b -> <D 1 0        E> b a -> <D 1 b        E> b 0 halts
                if y == '0': return 'H'
                W.extend('b1' if y == 'a' else '01'); st = 'D'
    return L

def check(rounds):
    random.seed(2); s = ''.join(random.choice('01') for _ in range(600)) + '0011' * 3
    A = [int(c) for c in s]; B = list(s)
    for t in range(rounds):
        A = digit_round(A); B = pair_round(B)
        assert isinstance(A, list) and isinstance(B, list), (t, A if not isinstance(A, list) else '', B if not isinstance(B, list) else '')
        assert ''.join(map(str, A)) == ''.join(B), t
    print("digit system = pair moves for %d rounds, tape of %d digits" % (rounds, len(A)))

def rnd(nreg, rounds):
    random.seed(1); words = {}; tot = 0
    for r in range(nreg):
        L = [random.choice('01') for _ in range(3000)] + list('0011') * 40
        k = 40; s = ''
        for t in range(rounds):
            L = pair_round(L)
            if not isinstance(L, list): break
            k2 = 0; i = len(L)
            while i >= 4 and L[i - 4:i] == list('0011'): i -= 4; k2 += 1
            assert -1 <= k2 - k, (k, k2)
            s += 'L0G'[max(-1, min(1, k2 - k)) + 1] if k2 - k <= 1 else 'P'
            k = k2
        s = s[3:]; tot += len(s)
        for pat in ('L0', '00', 'LLLL', 'LGLL', '0GLL', 'P'):
            words[pat] = words.get(pat, 0) + s.count(pat)
    print(tot, "rounds on", nreg, "random regions (first 3 rounds of each dropped):", words)

if __name__ == "__main__":
    if sys.argv[1] == 'check': check(int(sys.argv[2]) if len(sys.argv) > 2 else 400)
    else: rnd(int(sys.argv[2]) if len(sys.argv) > 2 else 200, int(sys.argv[3]) if len(sys.argv) > 3 else 40)
