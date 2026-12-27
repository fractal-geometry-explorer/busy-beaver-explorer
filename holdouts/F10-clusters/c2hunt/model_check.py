"""Check model.py against exact runs of the machine.

    ./c2hunt table 5 200000 | python3 model_check.py     f(n) against the accelerator's table
    python3 model_check.py lists 1500                    random lists against the stepper lists.py:
                                                         same next single tape, or a halt on both sides
"""
import sys, collections, random, model

def lists_mode(N):
    import lists
    G = {'|': 0, 'y': 2, 'x': 3}; random.seed(3); C = collections.Counter(); ex = {}
    for it in range(N):
        t = []
        for i in range(random.randint(0, 3)): t += [random.randint(1, 12), random.choice(['|', '|', 'y'])]
        t += [random.randint(1, 12)] + random.choice([[], [], ['x']])
        g = []
        for u in t: g += [1] * u if isinstance(u, int) else [G[u]]
        st = (2, tuple(g)); o = None
        for i in range(400):
            st = lists.step(*st, maxm=10**6)
            if isinstance(st, str): o = st; break
            if st[0] == 2 and set(st[1]) <= {1}: o = len(st[1]); break
        s = ('EV2', t); m = None
        try:
            for i in range(100000):
                s = model.step(s)
                if s[0] == 'HALT': m = 'HALT'; break
                if s[0] == 'EV2' and len(s[1]) == 1: m = s[1][0]; break
        except model.Unknown as e: m = 'no rule: ' + str(e.args[0])
        key = ('machine: ' + (o if isinstance(o, str) else 'single'), 'model: ' + (m if isinstance(m, str) else 'same single' if m == o else 'DIFFERENT'))
        C[key] += 1; ex.setdefault(key, t)
    for k, v in sorted(C.items()): print(v, k, 'e.g.', ' '.join(map(str, ex[k])))

if len(sys.argv) > 2 and sys.argv[1] == 'lists': lists_mode(int(sys.argv[2])); sys.exit()
ok = bad = 0; unk = collections.Counter(); ex = {}
for line in sys.stdin:
    n, fn, _ = map(int, line.split())
    try: g = model.f(n)
    except model.Unknown as e:
        unk[e.args[0]] += 1; ex.setdefault(e.args[0], (n, e.args)); continue
    if g == fn: ok += 1
    else:
        bad += 1
        if bad < 10: print('MISMATCH n=%d model %d exact %d' % (n, g, fn))
print('agree', ok, 'mismatch', bad, 'no rule', sum(unk.values()))
for k, v in unk.most_common(): print('  no rule:', k, v, 'first at', ex[k])
