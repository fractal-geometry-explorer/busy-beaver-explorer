"""Is the copy-bit stream a 2-automatic sequence?  (README, "The copy-bit stream is not automatic".)

  gcc -O2 -o copybits ../c/copybits.c
  ./copybits 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD 200000000000 > main.txt
  ./copybits 1LB1LD_1RC0RC_0LD0RB_1LF0RE_0LD---_0LA1LC 30000000000 > sibling.txt    # the sibling, mirrored
  python3 stream.py main.txt            # or: python3 stream.py ../data/copybits_main.txt

Input: the output of copybits (one line per sweep, last field the bit) or a file holding one string of 0/1.
The first 200 sweeps are dropped (the zone explorer starts there).  Prints:
  - the number of distinct b-kernel subsequences s(b^i n + j) by depth i (first 64 terms compared); a b-automatic
    sequence has a finite kernel, so the count must level off; 2^(i+1)-1 (base 2) is the largest possible value;
  - distinct blocks and block entropy per bit (an automatic sequence has O(n) distinct blocks of length n);
  - run lengths, autocorrelation, and the linear complexity over GF(2) (Berlekamp-Massey; N/2 for a random
    sequence, bounded for a linear recurrence).
"""
import collections, math, sys

def load(fn):
    txt = open(fn).read().split('\n')
    if len(txt[0].split()) == 1:
        return [int(c) for c in txt[0].strip()]
    rows = [l.split() for l in txt if l and not l.startswith('HALT')]
    return [int(r[4]) for r in rows[200:] if r[4] != '-1']

def kernel(s, b, minlen=64, maxdepth=16):
    out = []; seen = set()
    for i in range(maxdepth):
        p = b ** i
        if len(s) // p < minlen: break
        for j in range(p): seen.add(tuple(s[j::p][:minlen]))
        out.append(len(seen))
    return out

def linear_complexity(s):
    C = 1; B = 1; L = 0; m = 1; S = 0
    for i, x in enumerate(s):
        S = (S << 1) | x
        if bin(C & S).count('1') & 1:
            T = C; C ^= B << m
            if 2 * L <= i: L = i + 1 - L; B = T; m = 1
            else: m += 1
        else: m += 1
    return L

def main():
    s = load(sys.argv[1]); N = len(s)
    print('bits', N, 'ones', sum(s), 'zeros', N - sum(s))
    for b in (2, 3): print('base', b, 'kernel classes by depth', kernel(s, b))
    st = ''.join(map(str, s))
    for k in (4, 8, 12, 16):
        cnt = collections.Counter(st[i:i + k] for i in range(N - k + 1)); tot = sum(cnt.values())
        H = -sum(v / tot * math.log2(v / tot) for v in cnt.values())
        print('blocks of length', k, ': distinct', len(cnt), 'of', 2 ** k, ', entropy per bit %.4f' % (H / k))
    runs = {0: collections.Counter(), 1: collections.Counter()}; cur = s[0]; n = 0
    for x in s:
        if x == cur: n += 1
        else: runs[cur][n] += 1; cur = x; n = 1
    for c in (1, 0):
        print('runs of', c, '(1 = copy):', ' '.join('%d:%d' % kv for kv in sorted(runs[c].items())))
    v = [2 * x - 1 for x in s]
    lags = list(range(1, 9)) + [2 ** k for k in range(4, 14)] + [3 ** k for k in range(2, 8)]
    ac = [(d, sum(v[i] * v[i + d] for i in range(N - d)) / (N - d)) for d in lags if d < N // 2]
    print('largest |autocorrelation| over lags 1..8, 2^k, 3^k: %.4f at lag %d (noise level 2/sqrt(N) = %.4f)'
          % (max(abs(a) for _, a in ac), max(ac, key=lambda t: abs(t[1]))[0], 2 / N ** .5))
    M = min(N, 40000)
    print('linear complexity of the first', M, 'bits:', linear_complexity(s[:M]))

if __name__ == '__main__':
    main()
