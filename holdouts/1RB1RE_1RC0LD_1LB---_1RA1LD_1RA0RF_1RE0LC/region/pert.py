"""Perturbation and random-region tests. usage: python3 pert.py DUMP BATCH
DUMP: a region dump of rounds.c (region word followed by '(k)'), e.g. after 10^5 rounds.
Runs the exact pair machine (batch.c, stops if the head reaches the left end) for 2000 rounds from
  - the dump with one pair of the region flipped, at distance j from the block (513 values of j up to 19,500);
  - the dump with its last j pairs replaced by random bits (40 runs for each j in 4 ... 4096)."""
import subprocess, random, sys
R = open(sys.argv[1]).read().strip(); k = int(R[R.index('(') + 1:-1]); R = R[:R.index('(')]
def run(words, rounds=2000):
    inp = ''.join(f'{w} {k} {rounds}\n' for w in words)
    return subprocess.run([sys.argv[2]], input=inp, capture_output=True, text=True).stdout.split('\n')[:len(words)]
random.seed(1)
js = list(range(1, 200)) + list(range(200, 3000, 10)) + list(range(3000, 20000, 500))
flips = [R[:len(R) - j] + ('1' if R[len(R) - j] == '0' else '0') + R[len(R) - j + 1:] for j in js]
res = run(flips)
print('single flips:', len(js), 'runs;', {x: sum(1 for l in res if l.startswith(x)) for x in ('OK', 'H', 'E', 'M')})
for j in [4, 8, 16, 32, 64, 128, 256, 1024, 4096]:
    ws = [R[:len(R) - j] + ''.join(random.choice('01') for _ in range(j)) for t in range(40)]
    res = run(ws)
    print(f'random last {j} pairs:', {x: sum(1 for l in res if l.startswith(x)) for x in ('OK', 'H', 'E', 'M')})
