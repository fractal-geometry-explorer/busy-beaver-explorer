"""Writes starts.txt (the ends of the real words after rounds 40 to 120) and compares tail.cpp with bbtools.tokens.

usage: g++ -O2 -o tail tail.cpp && python3 test_tail.py && ./tail 13 6 0.06 1 90 starts.txt 6
       python3 test_tail.py counts ROUNDS    how far the real counts are from the weights (700: about a minute)
"""
import math, os, random, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../../tools/py'))
from bbtools import tokens as t
M = '1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---'
text = lambda w: ''.join('S' if x == t.S else str(x) for x in w)

def weights(w):
    ws = [1.0]
    for x in w:
        ws.append(ws[-1] * 2 if x == t.S else ws[-1] / 3)
    return ws

def counts(rounds):
    w, worst, places = [2], 0, 0
    for r in range(1, rounds + 1):
        old = w
        w, path = t.visits(M, old, 1)
        if r < 10:
            continue
        lw, pos = 0.0, 0        # log of the weight in the new word: 1, 6 or 36 times the old one, by mode
        for i, mode, n, _ in path:
            while pos < i and pos < len(w):
                lw += math.log(2) if w[pos] == t.S else -math.log(3)
                pos += 1
            if lw >= math.log(39) and i < len(old):
                places += 1
                worst = max(worst, abs(math.exp(math.log(max(n, 1)) - lw) - 1) - math.exp(-lw))
    print('rounds 10 to %d, %d places of weight 39 or more: count within 1 + %.6f x weight' % (rounds, places, worst))

def main():
    w = [2]
    with open(os.path.join(HERE, 'starts.txt'), 'w') as f:
        for r in range(1, 121):
            w, _ = t.visits(M, w, 1)
            if r >= 40:
                ws = weights(w)
                j = max(i for i, x in enumerate(ws) if x >= 1e5)
                first = min(i for i, x in enumerate(ws) if x >= 39)
                assert min(ws[first:j + 1]) >= 39 and set(w[:first]) == {t.S}, r   # no other low piece
                print(text(w[j:]), ws[j], file=f)
    random.seed(1)
    cases = [([random.choice([0, 0, 1, 2, 2, t.S]) for _ in range(random.randint(0, 12))], int(3 ** random.uniform(0, 8)) - 1,
              random.choice('FZOW')) for _ in range(200000)]
    out = subprocess.run([os.path.join(HERE, 'tail'), 'run', '-', '-', '-'], text=True, stdout=subprocess.PIPE, check=True,
                         input=''.join('%s %d %s\n' % (text(w), n, m) for w, n, m in cases if w)).stdout.split('\n')
    stops = 0
    for (w, n, m), o in zip([c for c in cases if c[0]], out):
        try:
            e = text(t.visits(M, w, n, m)[0])
        except t.Stop:
            e = 'stop'
            stops += 1
        assert e == o, (text(w), n, m, e, o)
    print('OK: %d random visits agree, %d of them stops' % (len(cases), stops))

counts(int(sys.argv[2])) if sys.argv[1:2] == ['counts'] else main()
