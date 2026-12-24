"""The right end of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC as a conveyor: what the next visits will do.

After a visit to the blank right end the right side of the tape, read as run lengths of 1s, is a resting word:
tokens `5`, `9` and the pair `3 3` (never two tokens other than `5` next to each other), then a short top that ends
in a run of 6. The left side only ever enters the right side at its left edge in state B, so the right side can be
run alone (c/stepb.c). Doing that on a window of the last runs shows that a visit that ends in B leaves the word
below the top unchanged and removes 0, 1 or 2 runs at the top: the top eats the word, one token at a time.

So the visits to come are decided by the word already on the tape. This script walks down a word: at each step it
runs the window (the 14 runs below the top, more if the match fails, plus the top) alone until the next visit that ends in B, reads off
which visits happened (B, or D then B, or a halt), how many runs were eaten and what the new top is.

usage:
  python3 conveyor.py pass [FILE] [LOOK]  walk down the word in FILE (default data/right_word_3.6e4095.txt)
  python3 conveyor.py validate            the two checks against tapes of the deep run
  python3 conveyor.py words N [ALPHABET]  every word of N tokens (default alphabet 59P: 5, 9, pair), no two
                                          tokens other than 5 adjacent and no `9 5 9`, on top of sixteen 5s

A step is "unresolved" when the window's new tape cannot be matched to the old one; the walk stops there. The
matching uses the offset the lowest runs of the window move by (7, 6 or 5 runs, by the first two runs of the
window), found by experiment.
"""
import collections
import itertools
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
_BIN = None
_SIM = {}
_MACRO = {}


def binary():
    global _BIN
    if _BIN is None:
        _BIN = os.path.join(tempfile.mkdtemp(), 'stepb')
        subprocess.run(['gcc', '-O2', '-o', _BIN, os.path.join(HERE, '..', 'c', 'stepb.c')], check=True)
    return _BIN


def stepb(runs):
    """Run the word with these run lengths alone until the first visit that ends in B: (visits, new run lengths)."""
    key = tuple(runs)
    if key not in _SIM:
        word = '0'.join('1' * r for r in runs)
        out = subprocess.run([binary(), word], capture_output=True, text=True).stdout.split()
        _SIM[key] = (out[0], [int(x) for x in out[1:]])
    return _SIM[key]


def macro(look, top):
    """One step: (visits, runs eaten from `look`, new top), or (visits, None, ...) if halted or unresolved."""
    key = (tuple(look), tuple(top))
    if key in _MACRO:
        return _MACRO[key]
    out, new = stepb(list(look) + list(top))
    res = (out, None, tuple(new))
    if 'H' not in out:
        cands = []
        for c in range(0, 14):
            seg = look[4:len(look) - c]
            if len(seg) < 4:
                break
            for k in range(1, 22):
                st = len(new) - k - len(seg)
                if st >= 0 and new[st:st + len(seg)] == seg:
                    cands.append((c, tuple(new[-k:]), st))
        if look[0] in (5, 9):
            want = 7
        elif look[0] == 3 and look[1] == 5:
            want = 6
        elif look[0] == 3 and look[1] == 3:
            want = 5
        else:
            want = collections.Counter(x[2] for x in cands).most_common(1)[0][0] if cands else None
        fam = [x for x in cands if x[2] == want]
        if fam:
            c, top2, _ = min(fam, key=lambda x: x[0])
            res = (out, c, top2)
    _MACRO[key] = res
    return res


def walk(body, top, look=14, floor=None, limit=10 ** 7):
    """Walk down `body` (run lengths below the top). Returns (visit string, runs left, top, why it stopped,
    transition counts, tape tails after each step)."""
    floor = look if floor is None else floor
    pos, top, seq = len(body), tuple(top), []
    trans = collections.Counter()
    tails = []
    why = 'end of word'
    while pos > floor and pos >= look and len(seq) < limit:
        size = look
        while True:
            out, c, top2 = macro(body[max(0, pos - size):pos], top)
            if c is not None or 'H' in out or size >= look + 10 or pos - size <= 0:
                break
            size += 2                                   # unresolved: try a deeper window
        if 'H' in out:
            seq.append(out)
            why = 'HALT'
            break
        if c is None or len(top2) > 16:
            why = 'unresolved at run %d: %s + %s' % (pos, body[pos - 8:pos], list(top))
            break
        trans[(top, tuple(body[pos - 3:pos]), out, c, top2)] += 1
        pos, top = pos - c, top2
        seq.append(out)
        tails.append((sum(len(s) for s in seq), tuple(body[max(0, pos - 12):pos]) + top))
    return ''.join(seq), pos, top, why, trans, tails


def read_word(path):
    runs = []
    for line in open(path):
        if not line.startswith('#'):
            runs += [int(x) for x in line.split()]
    return runs


def cmd_pass(path, look):
    w = read_word(path)
    seq, pos, top, why, trans, _ = walk(w[:-1], (w[-1],), look)
    print(f"{len(w) - 1} runs below the top; window {look} runs + top")
    print(f"visits: {len(seq)} ({seq.count('B')} end in B, {seq.count('D')} in D, {seq.count('H')} halts); "
          f"{pos} runs left; stopped: {why}; {len(_SIM)} window simulations")
    print("first visits:", seq[:60])
    tops = collections.Counter()
    for (t, _, _, _, _), n in trans.items():
        tops[t] += n
    print("tops met:", ', '.join('%s x%d' % (' '.join(map(str, t)), n) for t, n in tops.most_common()))
    print("steps (top | three runs below it -> visits, runs eaten, new top : times):")
    for (t, ctx, out, c, t2), n in sorted(trans.items(), key=lambda x: -x[1])[:24]:
        print(f"  {' '.join(map(str, t)):>12} | {' '.join(map(str, ctx))} -> {out:2} {c} {' '.join(map(str, t2)):<12} : {n}")
    return 1 if 'H' in seq else 0


# Resting right ends at two cuts of the deep run (tools/py/chain2): after the visit near 2.119e12 steps, and at
# 5.43e152 steps; and the last nine runs at the later cuts up to 5.54e122.
W_2E12 = [3, 5, 9, 5, 5, 5, 3, 3, 5, 5, 5, 5, 9, 5, 5, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 5, 9, 5, 5,
          9, 5, 5, 5, 3, 3, 5, 5, 5, 6]
LATER = [('2.948e15', (9, 5, 5, 5, 3, 3, 5, 5, 6)), ('5.354e23', (5, 9, 5, 5, 5, 3, 3, 5, 6)),
         ('7.508e31', (5, 5, 9, 5, 5, 5, 3, 3, 6)), ('5.912e38', (5, 9, 5, 5, 9, 5, 5, 5, 6)),
         ('3.983e47', (5, 5, 9, 5, 5, 9, 5, 5, 6)), ('6.717e67', (5, 5, 5, 9, 5, 5, 9, 5, 6)),
         ('2.796e88', (9, 5, 5, 5, 9, 5, 5, 9, 6)), ('5.539e122', (5, 9, 5, 5, 5, 9, 5, 7, 6))]
W_5E152 = [5, 5, 5, 5, 5, 5, 3, 3, 5, 9, 5, 5, 5, 3, 3, 5, 5, 5, 5, 9, 5, 5, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
           9, 5, 5, 5, 9, 5, 7, 6]


def cmd_validate():
    bad = 0
    seq, pos, top, why, _, tails = walk(W_2E12[:-1], (6,), 14)
    print("from the tape after the visit near 2.119e12 steps:", seq)
    j = 0
    for t, real in LATER:
        hit = next((i for i in range(j, len(tails)) if tails[i][1][-9:] == real), None)
        print(f"  real top at {t}: {' '.join(map(str, real))} -> " +
              (f"the walk has it after {tails[hit][0]} visits" if hit is not None else "NOT FOUND"))
        bad += hit is None
        j = hit if hit is not None else j
    big = read_word(os.path.join(HERE, '..', 'data', 'right_word_3.6e4095.txt'))
    seq, pos, top, why, _, tails = walk(W_5E152[:-2], (7, 6), 14)
    print("from the tape at 5.43e152 steps:", seq)
    hit = None
    for n, tail in tails:
        if list(tail[-10:]) == big[-10:]:
            hit = n
            break
    if hit is None:
        bad += 1
        print("  the top at 3.622e4095 is NOT reached")
    else:
        s = seq[:hit]
        print(f"  the top at 3.622e4095 ({' '.join(map(str, big[-10:]))}) is reached after {hit} visits, "
              f"{s.count('B')} of them ending in B (the deep run lists 12 rebuilds from 3.258e163 to 3.622e4095)")
    return bad


TOK = {'5': [5], '9': [9], 'P': [3, 3], 'X': [3, 3, 3, 1, 3]}


def cmd_words(n, alphabet):
    def valid(w):
        return (w[0] == '5' and not any(w[i] != '5' and w[i + 1] != '5' for i in range(len(w) - 1))
                and '959' not in w)
    words = [w for w in (''.join(x) for x in itertools.product(alphabet, repeat=n)) if valid(w)]
    halts = unresolved = visits = 0
    tops = collections.Counter()
    for w in words:
        body = [5] * 16 + [u for t in w for u in TOK[t]]
        seq, pos, top, why, trans, _ = walk(body, (6,), 14, floor=16)
        visits += len(seq)
        if why == 'HALT':
            halts += 1
            print('HALT', w, seq)
        elif why.startswith('unresolved'):
            unresolved += 1
        for (t, _, _, _, _), k in trans.items():
            tops[t] += k
    print(f"{len(words)} words of {n} tokens over {alphabet}: {visits} visits, {halts} halts, "
          f"{unresolved} walks stopped unresolved, {len(tops)} different tops, {len(_SIM)} window simulations")
    return halts


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'pass':
        f = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, '..', 'data', 'right_word_3.6e4095.txt')
        sys.exit(cmd_pass(f, int(sys.argv[3]) if len(sys.argv) > 3 else 14))
    elif cmd == 'validate':
        sys.exit(1 if cmd_validate() else 0)
    elif cmd == 'words':
        sys.exit(1 if cmd_words(int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else '59P') else 0)
    else:
        print(__doc__)
