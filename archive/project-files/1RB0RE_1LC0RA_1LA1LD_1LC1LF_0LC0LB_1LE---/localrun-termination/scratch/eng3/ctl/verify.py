import random, sys
from collections import defaultdict
import pdsL
from sample import run
k = int(sys.argv[1])
dfa = pdsL.SuffixDFA0(k)
inits = pdsL.initial_states(dfa)
word = ['1'] + list('10101010') + ['W']
auto = []; prev = 'S'
for i, a in enumerate(word):
    nxt = 'F' if i == len(word) - 1 else f's{i}'
    auto.append((prev, a, nxt)); prev = nxt
rel, exits, halts = pdsL.poststar(dfa, inits, 'B', auto)
fwd = defaultdict(list)
for (p, g, q) in rel: fwd[p].append((g, q))
def accepts(state, stack):
    cur = {state}
    def eps(S):
        S = set(S); fr = list(S)
        while fr:
            x = fr.pop()
            for g, y in fwd.get(x, []):
                if g is None and y not in S: S.add(y); fr.append(y)
        return S
    cur = eps(cur)
    for a in stack:
        cur = eps({y for x in cur for g, y in fwd.get(x, []) if g == a})
    return 'F' in cur
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
bad = 0; tot = 0
for it in range(300):
    T = [random.choice([0, 1, 1, 2, 2, 3, 4, 5]) for _ in range(random.randint(0, 10))]
    def cb(tape, pos, q):
        global bad, tot
        right = tape[pos + 1:]
        rw = ''.join(map(str, right))
        d = ('0' * k + rw[::-1].lstrip('0'))[-k:] if True else None
        # nearest k right cells, far->near
        near = (rw + '0' * k)[:k]
        d = near[::-1]
        stack = [str(tape[pos])] + [str(x) for x in tape[:pos][::-1]] + ['W']
        tot += 1
        if not accepts(('c', d, q), stack): bad += 1
    run(T, cb)
print('checked', tot, 'not accepted', bad)
