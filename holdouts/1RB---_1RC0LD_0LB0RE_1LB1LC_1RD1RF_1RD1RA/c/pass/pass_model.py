#!/usr/bin/env python3
"""Closed form of one pass (see README: "The pass, decoded"). A left-end tape is given as (head, segs, c):
head = ('a', x) for a^x or ('ab', m, x) for a^2 b^m a^x; segs = [(y, z), ...] for 0 a b^y a^z; the tail is 0 a b^c 1.
pass_(...) returns the next left-end tape as a word string, or None where the model does not apply.

  pass_model.py random N [SEED]   compare with direct simulation on N random tapes
  pass_model.py real STEPS        compare on every left-end tape of the real run from blank tape
  pass_model.py loops             check the two loops against the model and direct simulation
Needs ../fourones/one_step built as ./one_step (g++ -O2 -o one_step ../fourones/one_step.cpp)."""
import collections, random, re, subprocess, sys
def word(lead0, x, segs, c):
    return ('0' if lead0 else '') + 'a' * x + ''.join('0a' + 'b' * y + 'a' * z for y, z in segs) + '0a' + 'b' * c + '1'
def unwind(k, X, segs, c):
    # 1^k C1 a^X 0 a b^Y ...: three 1s per round, each round adds one b to the first block
    q, r = divmod(k, 3)
    if segs: segs = [(segs[0][0] + q + 1, segs[0][1])] + segs[1:]
    else: c = c + q + 1
    return word(r == 2, X - (r == 0), segs, c)
def pass_(head, segs, c):
    segs = list(segs)
    if head[0] == 'ab':
        m, x = head[1], head[2]
        if m % 2 == 0: x = 3 * m // 2 + x + 2
        else:
            if x < 2: return None
            segs = [(0, x - 2)] + segs; x = (3 * m + 5) // 2
    else: x = head[1]
    y = segs[0][0] if segs else c
    rest = word(False, 0, segs[1:], c) if segs else '1'
    if x == 1: return 'aa' + 'b' * (y + 1) + ('a' * segs[0][1] if segs else '') + rest
    if x == 3: return '0aa' + 'b' * (y + 2) + ('a' * segs[0][1] if segs else '') + rest
    if x % 2 == 0:
        n = (x - 2) // 2; k = n - 4
        if segs: segs[0] = (y + n + 2, segs[0][1])     # the closing round adds two b
        else: c = y + n + 2
        return unwind(k, 1, segs, c)
    n = (x - 1) // 2; k = n - 5; Y = y + n
    if not segs:                                        # the first block is the tail
        return unwind(k, (3 * Y + 9) // 2, [], 0)
    z = segs[0][1]
    if Y % 2 == 0:
        if z < 2: return None                           # the sweep runs on into the next block: outside this model
        return unwind(k, 3 * Y // 2 + 4, [(1, z - 2)] + segs[1:], c)
    X = (3 * Y + 7) // 2 + z                             # the segment is absorbed; the next block gets one more b
    return _merge(k, X, segs[1:], c)
def _merge(k, X, segs, c):
    if segs: segs = [(segs[0][0] + 1, segs[0][1])] + segs[1:]
    else: c += 1
    return unwind(k, X, segs, c)
W = {'a': '10', 'b': '110', '0': '0', '1': '1'}
def parse(w):
    m = re.fullmatch(r'(?:(a*)|aa(b+)(a*))((?:0ab*a*)*)0a(b*)1', w)
    if not m: return None
    head = ('a', len(m.group(1))) if m.group(1) is not None else ('ab', len(m.group(2)), len(m.group(3)))
    return head, [(len(y), len(z)) for y, z in re.findall(r'0a(b*)(a*)', m.group(4))], len(m.group(5))
def sim(words, K=1, all_=0, steps=100000000):
    inp = '\n'.join(w if w == 'A' else '0' + ''.join(W[ch] for ch in w) for w in words) + '\n'
    return subprocess.run(['./one_step', str(steps), str(K), str(all_)], input=inp, capture_output=True, text=True).stdout.split()
def model(w, K):
    for _ in range(K):
        p = parse(w); w = pass_(*p) if p else None
        if w is None: return None
    return w
def cmd_random(n, seed):
    random.seed(seed); cases = []
    for _ in range(n):
        head = ('a', random.randint(1, 80)) if random.random() < 0.6 else ('ab', random.randint(2, 30), random.randint(0, 40))
        segs = [(random.randint(0, 20), random.randint(0, 30)) for _ in range(random.choice([0, 1, 1, 2, 3]))]
        cases.append((head, segs, random.randint(0, 20)))
    src = [('a' * h[1] if h[0] == 'a' else 'aa' + 'b' * h[1] + 'a' * h[2]) + word(False, 0, s, c) for h, s, c in cases]
    n = ok = 0
    for cs, o in zip(cases, sim(src)):
        p = pass_(*cs)
        if p is not None: n += 1; ok += p == o
    print('%d random tapes, the model applies to %d and is exact on %d' % (len(cases), n, ok))
def cmd_real(steps):
    ev = [o for o in sim(['A'], K=10**7, all_=1, steps=steps) if o not in ('END', 'HALT')]
    n = cov = ok = 0; unc = collections.Counter()
    for a, b in zip(ev, ev[1:]):
        n += 1; p = parse(a)
        if p is None: unc['other head form'] += 1; continue
        q = pass_(*p)
        if q is None: unc['sweep runs on'] += 1; continue
        cov += 1; ok += q == b
    print('%d steps between left-end tapes; the model applies to %d and is exact on %d; not covered: %s' % (n, cov, ok, dict(unc)))
def cmd_loops():
    ok = tot = 0
    for j in range(1, 30):
        for z in (2, 3, 10, 17):
            for rest in ([], [(3, 5)]):
                w = word(True, 6 * j + 4, [(j, z)] + rest, 4); t = word(True, 6 * j + 10, [(j + 1, z - 2)] + rest, 4)
                tot += 1; ok += sim([w], K=6)[0] == t == model(w, 6)
    print('segment loop (x = 6j+4, y = j): 6 steps give (x+6, y+1, z-2): %d of %d' % (ok, tot))
    ok = tot = 0
    for j in range(3, 40):
        w = word(True, 6 * j, [], j - 2); t = word(True, 6 * j + 6, [], j - 1); tot += 1; ok += sim([w], K=7)[0] == t == model(w, 7)
    print('tail loop (x = 6j, c = j-2): 7 steps give (x+6, c+1): %d of %d' % (ok, tot))
if __name__ == '__main__':
    a = sys.argv
    if a[1] == 'random': cmd_random(int(a[2]), int(a[3]) if len(a) > 3 else 1)
    elif a[1] == 'real': cmd_real(int(float(a[2])))
    elif a[1] == 'loops': cmd_loops()
