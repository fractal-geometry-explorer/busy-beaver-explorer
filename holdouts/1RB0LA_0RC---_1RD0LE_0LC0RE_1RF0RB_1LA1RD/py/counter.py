"""The digit zone of 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD is an exact base-3/2 counter (27 December 2026).

Model: a chain of digits that starts blank. A blank digit 000 absorbs its first call and becomes 100; after that it is
the gear 100 -> 010 -> 110 -> 100 passing 1, 0, 1 calls. If N calls in total have entered a digit, it shows
['100','010','110'][(N-1) % 3] and has passed V(N) = (N-1) - N//3 calls to the next one (V(0) = 0).

Every round word ends in a single 1, the digit 100 that has had exactly one call (the next digit is still blank).
Walking left from it, each digit's phase fixes N mod 3, and V(N) = N_next then fixes N uniquely, but only if a parity
condition holds; a random digit string fails it with probability 1/2 per digit. This script counts how many digits
from the right end pass, for rounds 10..N-1, and where the walk stops (at the doubler zone).

Usage: python3 counter.py 300 20
"""
import sys
from rounds import rounds

PH = {'100': 0, '010': 1, '110': 2}

def walk(w):
    """Digits from the right end consistent with one total count; returns (digits, index where the walk stopped, N)."""
    s = w + '00'; j = len(s) - 3; N = 1; n = 0
    assert s[j:] == '100'
    while j >= 3:
        d = s[j-3:j]
        if d not in PH: break
        r = (PH[d] + 1) % 3
        if (r == 1) == (N % 2 == 1): break          # V(3q+1) = 2q is even; V(3q+2) = 2q+1 and V(3q) = 2q-1 are odd
        q = N // 2 if r == 1 else (N - 1) // 2 if r == 2 else (N + 1) // 2
        N = 3 * q + r; j -= 3; n += 1
    return n, j, N

if __name__ == '__main__':
    n, step = (int(a) for a in sys.argv[1:3]) if len(sys.argv) > 2 else (300, 20)
    for k, t, w in rounds(n):
        if k >= 10 and k % step == 0:
            d, j, N = walk(w)
            print('round %d: %d cells, the last %d digits (cells %d..%d) hold one count N ~ 2^%d; the walk stops at %r'
                  % (k, len(w), d, j, len(w), N.bit_length(), w[max(0, j - 8):j]))
