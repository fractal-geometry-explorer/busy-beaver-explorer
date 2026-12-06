"""closedjump: certificates must verify, tampered ones must be rejected, and no certified machine may halt.

1. 1RB1LA_0LA0RB (a binary counter) gets a certificate that verify_cert.py accepts; changing any assumed return in
   it makes the checker reject it.
2. Random machines (4 states, one halt) and cut holdouts (a BB(6) holdout with one transition replaced by a halt):
   every certificate found must pass verify_cert.py and the machine must not halt within 2*10^6 direct steps.

    python3 tools/tests/test_closedjump.py [N_RANDOM]
"""
import copy, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'py', 'closedjump'))
import cj  # noqa: E402
import verify_cert  # noqa: E402

HOLD = os.path.join(HERE, '..', '..', 'holdouts')


def mutants(c):
    for side in ('L', 'R'):
        for i, L in enumerate(c[side]['levels']):
            for k in L['rout']:
                d = copy.deepcopy(c); d[side]['levels'][i]['rout'][k] = (L['rout'][k] + 1) % 6; yield d
    for r in ('retL', 'retR'):
        for k in c[r]:
            d = copy.deepcopy(c); d[r][k] = (c[r][k] + 1) % 6; yield d


def halts_within(m, n):
    T = cj.parse(m)
    return cj.direct(T, {}, 0, 0, n)[3]


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    c = cj.search('1RB1LA_0LA0RB')
    assert c and 'W' in c, 'counter not certified'
    verify_cert.check(c)
    for d in mutants(c):
        try:
            verify_cert.check(d)
        except Exception:
            continue
        raise AssertionError('tampered certificate accepted')
    rng = random.Random(26)
    hold = sorted(d for d in os.listdir(HOLD) if d.startswith('1RB'))
    found = 0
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
        c = cj.search(m, checkpoints=(1000, 10000))
        if c and 'W' in c:
            found += 1
            verify_cert.check(c)
            assert not halts_within(m, 2 * 10**6), 'certified machine halts: ' + m
    print('test_closedjump: counter ok, tampering rejected, %d certificates in %d machines, all verified, none halt' % (found, 2 * n))


if __name__ == '__main__':
    main()
