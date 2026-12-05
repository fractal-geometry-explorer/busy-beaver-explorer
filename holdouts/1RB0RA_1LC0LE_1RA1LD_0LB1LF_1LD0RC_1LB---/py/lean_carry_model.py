"""The carry of lean/Carry.lean (carry_run: right pass, tick, the six left steps `lstep`) in Python, compared with
the carry rule of carry.py on a run of the counter D alone (python3 lean_carry_model.py [carries]).

Every carry into L2 whose crossed levels have a >= 6 and that ends in a tick (tG, tO or tQ) is computed both ways;
L2's own final value, which the level before it finishes, is taken as for a level with b = 0 in front of it
(Bv n -> (2, n - 1), Bz n -> (6, n - 5)), as in the rule.  The rest are end-of-tape events (counted)."""
import sys
import frontmap as F
import carry as C


def lstep(z, s):
    (b, c), (sig, Fs) = z, s
    kind, n = sig
    if kind == 'C':
        return (('Bv', c + 7), Fs) if b else (('Bz', c + 6), Fs)
    if kind == 'Bv':
        if b:
            return ('C', None), [(c + 6, 0), (0, n + 1)] + Fs
        assert n >= 1
        return ('Bv', c + 5), [(2, n - 1)] + Fs
    if b:
        assert n >= 1
        return ('C', None), [(c + 6, 0), (0, 0), (0, 0), (0, 0), (0, n - 1)] + Fs
    assert n >= 6
    return ('Bv', c + 5), [(6, n - 5)] + Fs


def lean_carry(E):
    """The carry into the level list E by the Lean model, or None (end of tape or a crossed level with a < 6)."""
    Zs, j = [], 0
    while j < len(E):
        a, b = E[j]
        if j + 3 < len(E) and E[j] == E[j + 1] == E[j + 2] == (0, 0) and E[j + 3][0] == 0 and E[j + 3][1] >= 4:
            s0, rest = (('C', None), [(6, E[j + 3][1] - 4)]), E[j + 4:]
            break
        if b >= 2:
            s0, rest = (('C', None), [(a + 2, b - 2)]), E[j + 1:]
            break
        if a < 6:
            return None
        Zs.append((b, a - 6))
        j += 1
    else:
        return None
    s = s0
    for z in reversed(Zs):
        s = lstep(z, s)
    (kind, n), Fs = s
    head = [] if kind == 'C' else [(2, n - 1)] if kind == 'Bv' else [(6, n - 5)]
    return head + Fs + rest


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
    ls = F.level_state(F.START)
    E, tail = ls[3][1:], ls[4]
    same = ends = 0
    for k in range(n):
        r = C.rulecarry(E, tail)
        m = lean_carry(E)
        if m is None:
            ends += 1
        else:
            assert r is not None and C.lbits(m, tail) == C.lbits(*r), (k, E, m, r)
            same += 1
        E, tail = r if r is not None else C.tmcarry(E, tail)
    print(f'{n} carries: {same} equal to the carry rule, {ends} left to the end of the tape')
