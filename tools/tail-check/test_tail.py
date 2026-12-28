"""Compares tail.cpp with bbtools.tokens and writes the starting words for it.

usage: g++ -O2 -o tail tail.cpp && python3 test_tail.py            200,000 random visits for every rule (seconds)
       python3 test_tail.py start MACHINE FILE                     the words after rounds 40 to 44, behind the fixed beginning
       python3 test_tail.py counts MACHINE ROUNDS                  how far the real counts are from the weights
       python3 test_tail.py all                                    the check itself for all the machines (some minutes)
"""
import concurrent.futures, math, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
from bbtools import push, tokens as t
RULE = dict(zip(t.ONE, 'e c2 g f d1 d2 a b c1 c1 a'.split()))
text = lambda w: ''.join('S' if x == t.S else str(x) for x in w)

def weights(w):
    ws = [1.0]
    for x in w:
        ws.append(ws[-1] * 2 if x == t.S else ws[-1] / 3)
    return ws

def words(name, first, last):
    w = t.read(push.TABLES[name][3])
    for r in range(1, last + 1):
        w, _ = t.visits(name, w, 1)
        if r >= first:
            yield w

def frozen(name, first=40, last=44):
    """The beginning of the word up to the first place where the front has a million visits: it depends on nothing behind it, so once a
    round leaves it unchanged it stays.  Returns it, the visits n of the front there."""
    prefix, n0 = None, None
    for w in words(name, first, last):
        new, path = t.visits(name, w, 1)
        i, n = next((i, n) for i, mode, n, _ in path if n >= 10 ** 6)
        assert all(mode == 'F' for j, mode, _, _ in path if j <= i) and new[:i] == w[:i] and prefix in (None, w[:i]), name
        prefix, n0 = w[:i], n
    assert promised(name, prefix, n0) == (n0 if RULE[name] == 'a' else 0), name
    return prefix, n0

def promised(name, prefix, n0):
    """The visits that the front sends ahead of itself past the beginning (rule a: one more at every digit 1), in every round."""
    out, n, rest = [], 1, list(prefix) + [0] * 99
    while len(out) < len(prefix):
        if rest[0] == 1:
            p, (mode, n, rest) = t.ONE[name](n - 1, rest[1:])
        else:
            p, (mode, n, rest) = t.step(t.ONE[name], 'F', n, rest[0], rest[1:])
        out += p
        assert mode == 'F'
    assert out == prefix and n == n0
    return sum(d * 3 ** i for i, d in enumerate(rest))

def start(name, file):
    prefix, n0 = frozen(name)
    with open(file, 'w') as f:
        for w in words(name, 40, 44):
            print(text(w[len(prefix):]), n0, file=f)
    return text(prefix)

def counts(name, rounds):
    """The largest e such that the count at a place of weight 39 or more is off by e x weight + 1 (the weight starts at n0)."""
    prefix, n0 = frozen(name)
    w, worst, places = t.read(push.TABLES[name][3]), 0, 0
    for r in range(1, rounds + 1):
        old = w
        w, path = t.visits(name, old, 1)
        if r <= 40:
            continue
        lw, pos = math.log(n0), len(prefix)
        for i, mode, n, _ in path:
            while pos < i and pos < len(w):
                lw += math.log(2) if w[pos] == t.S else -math.log(3)
                pos += 1
            if i >= len(prefix) and lw >= math.log(39) and i < len(old):
                places += 1
                worst = max(worst, abs(math.exp(math.log(max(n, 1)) - lw) - 1) - math.exp(-lw))
    return places, worst

def compare():
    for name, rule in RULE.items():
        random.seed(rule)
        cases = [([random.choice([0, 0, 1, 1, 2, 2, t.S]) for _ in range(random.randint(0, 12))], int(3 ** random.uniform(0, 8)) - 1,
                  random.choice('FZOW')) for _ in range(200000)]
        out = subprocess.run([os.path.join(HERE, 'tail'), rule, 'run'], text=True, stdout=subprocess.PIPE, check=True,
                             input=''.join('%s %d %s\n' % (text(w) or '-', n, m) for w, n, m in cases)).stdout.split('\n')[:-1]
        out = [x.strip() for x in out]
        assert len(out) == len(cases)
        stops = 0
        for (w, n, m), o in zip(cases, out):
            try:
                e = text(t.visits(name, w, n, m)[0]) or '-'
            except t.Stop:
                e = 'stop'
                stops += 1
            assert e == o, (name, text(w), n, m, e, o)
        print('OK %s rule %s: %d random visits agree, %d of them stops' % (name, rule, len(cases), stops))

def runs_of_any_length():
    """A word with runs of any length (a, b, c) covers what the program does on every word it stands for."""
    letter = dict(zip('abc', '012'))
    for rule, name in {r: n for n, r in RULE.items() if r != 'a'}.items():   # rule a: such a run can branch for ever
        random.seed(rule)
        cases = []
        for _ in range(20000):
            w = ''.join(random.choice('001122SSabcabc') for _ in range(random.randint(1, 8)))
            cases.append((w, int(3 ** random.uniform(0, 6)) - 1, random.choice('FZOW')))
        out = subprocess.run([os.path.join(HERE, 'tail'), rule, 'run'], text=True, stdout=subprocess.PIPE, check=True,
                             input=''.join('%s %d %s\n' % c for c in cases)).stdout.split('\n')
        for (w, n, m), o in zip(cases, out):
            for _ in range(5):
                x = ''.join(letter[c] * random.choice([0, 1, 2, 5, 9]) if c in letter else c for c in w)
                try:
                    e = text(t.visits(name, [t.S if c == 'S' else int(c) for c in x], n, m)[0])
                except t.Stop:
                    assert 'stop' in o, (name, w, x, n, m)
                    continue
                assert any(re.fullmatch(re.sub('[abc]', lambda k: letter[k[0]] + '*', q if q != '-' else ''), e) for q in o.split()), \
                    (name, w, x, n, m, e, o)
        print('OK rule %s: 100000 random words with runs of any length' % rule)

ARGS = {'g': '13 12 0.03 1 300', 'a': '40 24 0.01 1 60', 'e': '30 24 0.01 1 60', 'f': '30 24 0.01 1 200'}     # else 13 6 0.06 1

def check(name):
    args = ARGS.get(RULE[name], '13 6 0.06 1 300')
    with tempfile.TemporaryDirectory() as d:
        prefix = start(name, d + '/s')
        out = subprocess.run([os.path.join(HERE, 'tail'), RULE[name], *args.split(), d + '/s', '6'], text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL).stdout
    return '%s rule %s, beginning %s\n  %s' % (name, RULE[name], prefix, out.strip().replace('\n', '\n  '))

if __name__ == '__main__':
    cmd = sys.argv[1:2] or ['']
    if cmd == ['start']:
        print(start(*sys.argv[2:4]))
    elif cmd == ['counts']:
        print(sys.argv[2], '%d places, count within 1 + %.6f x weight' % counts(sys.argv[2], int(sys.argv[3])))
    elif cmd == ['all']:
        with concurrent.futures.ThreadPoolExecutor(4) as e:
            for x in e.map(lambda n: check(n), RULE):
                print(x, flush=True)
    else:
        compare()
        runs_of_any_length()
