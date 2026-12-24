"""Check model.py against the exact accelerator on random lists with very long blocks.

    g++ -O2 -w -o c2lists c2lists.cpp
    python3 model_big.py N BITS [SEED]     N random lists, block lengths up to 2^BITS

Each list is run from the model's EV2 state to the next single tape (or a halt) by the model and by c2lists.
"""
import sys, random, subprocess, collections, os, model
N = int(sys.argv[1]); BITS = int(sys.argv[2]); random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
here = os.path.dirname(os.path.abspath(__file__))
def rnd():
    b = random.randint(1, BITS); return random.randint(1, 1 << b)
lists = []
for i in range(N):
    t = []
    for j in range(random.randint(0, 5)): t += [rnd(), random.choice(['|', '|', 'y'])]
    t += [rnd()] + random.choice([[], [], ['x']])
    lists.append(t)
out = subprocess.run([os.path.join(here, 'c2lists')], input='\n'.join(' '.join(map(str, t)) for t in lists) + '\n',
                     capture_output=True, text=True).stdout.split('\n')
C = collections.Counter(); ex = {}
for t, o in zip(lists, out):
    s = ('EV2', t)
    try:
        for i in range(10**6):
            s = model.step(s)
            if s[0] == 'HALT': m = 'HALT'; break
            if s[0] == 'EV2' and len(s[1]) == 1: m = str(s[1][0] + 1); break
    except model.Unknown as e: m = 'no rule'
    key = 'model has no rule' if m == 'no rule' else 'accelerator stopped' if o == 'STOP' else ('agree on a halt' if m == 'HALT' else 'agree on the single tape') if m == o else 'DIFFERENT'
    C[key] += 1; ex.setdefault(key, (' '.join(map(str, t)), m, o))
for k, v in sorted(C.items()): print(v, k, '' if k.startswith('agree') else ex[k])
