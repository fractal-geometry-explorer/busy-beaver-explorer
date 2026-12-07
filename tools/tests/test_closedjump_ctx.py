"""closedjump with return context (cjk.py, verify_cjk.py).

1. The counter 1RB1LA_0LA0RB is certified with k = 0 and K = 6 and verified; every tampered table entry (returns of
   the hub and of every level) is rejected.
2. Random 4-state machines and cut holdouts (one transition of a BB(6) holdout replaced by a halt): every certificate
   found passes verify_cjk.py, and none of those machines halts within 2*10^6 direct steps. Prints how many
   certificates needed k > 0.

    python3 tools/tests/test_closedjump_ctx.py [N]
"""
import copy, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'py', 'closedjump'))
import cj  # noqa: E402
import cjk  # noqa: E402
import verify_cjk  # noqa: E402

HOLD = os.path.join(HERE, '..', '..', 'holdouts')


def mutants(c):
    for side in ('L', 'R'):
        for i, L in enumerate(c[side]['levels']):
            for j, row in enumerate(L['rout']):
                d = copy.deepcopy(c); d[side]['levels'][i]['rout'][j][2] = (row[2] + 1) % 6; yield d
    for r in ('retL', 'retR'):
        for j, row in enumerate(c[r]):
            d = copy.deepcopy(c); d[r][j][2] = (row[2] + 1) % 6; yield d


def halts_within(m, n):
    return cjk.direct(cjk.parse(m), {}, 0, 0, n)[3]


def maxk(c):
    return max([c['k']] + [L['k'] for s in 'LR' for L in c[s]['levels']])


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for K in (0, 6):
        c = cjk.search('1RB1LA_0LA0RB', K)
        assert c and 'W' in c, 'counter not certified'
        verify_cjk.check(c)
        for d in mutants(c):
            try:
                verify_cjk.check(d)
            except Exception:
                continue
            raise AssertionError('tampered certificate accepted')
    # machines cj.py cannot certify; cjk.py certifies them with contexts (k >= 1 at the hub or at the levels)
    for m, kmin in (('1RB0RC_1LA1LB_---0LA', 1), ('1RB0RD_0LE---_1RD0LD_0RE1RD_1LE0LC', 1)):
        assert cj.search(m, checkpoints=(1000, 10000)) is None, m
        c = cjk.search(m, 6, checkpoints=(1000, 10000))
        assert c and maxk(c) >= kmin, m
        verify_cjk.check(c)
        assert not halts_within(m, 2 * 10**6)
    rng = random.Random(36)
    hold = sorted(d for d in os.listdir(HOLD) if d.startswith('1RB'))
    found = ctx = 0
    for i in range(2 * n):
        if i % 2 == 0:
            rows = ['1RB' + ''.join(rng.choice('01') + rng.choice('LR') + rng.choice('ABCD') for _ in range(1))]
            rows += [''.join(rng.choice('01') + rng.choice('LR') + rng.choice('ABCD') for _ in range(2)) for _ in range(3)]
            k = rng.randrange(1, 8)
        else:
            rows = rng.choice(hold).split('_')
            k = rng.randrange(1, 2 * len(rows))
        q, b = divmod(k, 2)
        rows[q] = rows[q][:3 * b] + '---' + rows[q][3 * b + 3:]
        m = '_'.join(rows)
        c = cjk.search(m, 6, checkpoints=(1000, 10000))
        if c and 'W' in c:
            found += 1; ctx += maxk(c) > 0
            verify_cjk.check(c)
            assert not halts_within(m, 2 * 10**6), 'certified machine halts: ' + m
    print('test_closedjump_ctx: counter ok, tampering rejected, %d certificates (%d with k > 0) in %d machines, '
          'all verified, none halt' % (found, ctx, 2 * n))


if __name__ == '__main__':
    main()
