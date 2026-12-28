"""nearby.py: tapes almost equal to the real ones on which a level of the 3/2 stack runs out of blocks.

    python3 py/nearby.py [BITS ...]    main blocks of about so many bits (default 40 180 590 1760)

A stage starts with m blocks and the word 1 (nest32.py).  Only the parity of the main block reaches the prefix, so the parities of
the next K stages are the residue of m mod 2^K, and those of the last J stages belong to m mod 3^J.  For a real stage this looks
for T < 2^K such that m + 3^J T climbs K times in a row.  Then it follows this tape by the proved rules until a level runs out,
starting J stages earlier, and checks that the words of these J stages are the real ones.  Exact integers; trusted computation.
"""
import sys

import nest32 as N


def stage(m, e, M, L):
    """One stage by the rules: blocks, left end and word after the next conversion of the main block."""
    lv, M = ([(2, 0)], 3 * m - 1 + M) if e else ([(0, 1)], 3 * m + 3 + M)
    L = list(L); knee = None
    while knee is None:
        M, L, knee = N.step(lv, N.eats(lv, M, L), L)
    return knee, lv[0][1], M, tuple(L)


def climbing(m, e, M, L, J, K):
    """T < 2^K such that the K stages from m + 3^J T take the longer of the two possible words each time."""
    s = (m + 3 ** J * 2 ** K * 4 ** (K + 40), e, M, L)      # the same residues, and never short of blocks
    T = 0
    for i in range(K):
        a, b = (stage(s[0] + t * 3 ** (J + i), *s[1:]) for t in (0, 1))
        t = b[2] + sum(b[3]) > a[2] + sum(a[3])
        T += t << i; s = b if t else a
    return T


def fate(s, limit):
    """The number of stages until a level runs out, or None."""
    for k in range(limit):
        if s[1] and s[0] < 3:
            return k
        try:
            s = stage(*s)
        except N.Empty:
            return k


def main(sizes):
    for q, at, m, e in N.STARTS:
        run = [(m, e, 1, ())]
        while run[-1][0].bit_length() < max(sizes) + 60:
            run.append(stage(*run[-1]))
        for bits in sizes:
            s = next(k for k, x in enumerate(run) if x[0].bit_length() >= bits and x[2:] == (1, ()))
            m, e, M, L = run[s]; b = m.bit_length()
            for J in (0, b * 3 // 20):
                for K in range(b // 2, b, max(1, b // 50)):
                    T = climbing(m, e, M, L, J, K)
                    past = [(run[s - u][0] + 3 ** (J - u) * 2 ** u * T,) + run[s - u][2:] for u in range(J + 1)]
                    x = (past[J][0], run[s - J][1]) + past[J][1:]          # J stages earlier; the left end may be another later on
                    for u in range(J, 0, -1):
                        x = stage(*x)
                        if x[:1] + x[2:] != past[u - 1]:
                            sys.exit('the past differs')
                    k = fate(x, K + 5)
                    if k is not None:
                        break
                else:
                    sys.exit('nothing found')
                print('start %s, stage %d, m of %d bits: m + d with d < 2^%d has the same last %d stages and runs out after %d more'
                      % (q, s, b, (3 ** J * T).bit_length(), J, k), flush=True)


if __name__ == '__main__':
    main([int(x) for x in sys.argv[1:]] or [40, 180, 590, 1760])
