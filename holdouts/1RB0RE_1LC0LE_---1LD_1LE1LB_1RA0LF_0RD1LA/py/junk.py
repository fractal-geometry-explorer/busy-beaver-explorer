"""The tables for the junk behind the ones: writes lean/Junk1.lean to lean/Junk4.lean and lean/Junk.lean.
usage: python3 junk.py DIR ; diff -r DIR/ ../lean/ (or: python3 junk.py ../lean to write them)   (2 s)

A kind of junk is (pre, g, tail): the numbers `pre`; then g + 2, g + 4, ... pieces, or none for g = None; then the next block
of words (tail None) or the last numbers `tail` and blank tape.  Kinds seen in a run to numbers of 6,000 bits (py/junkruns.py)."""
import sys
from endings import rows, turn, lean, it

T1, T2, T3 = [15, 6, 0, 0, 5], [6, 6, 10, 6, 0, 0, 5], [0, 0, 8, 5, 5, 0, 0, 10]
KINDS = [
    [([], None, None), ([5], None, None), ([5, 5], None, None), ([6, 10], None, None), ([0, 0, 5], None, None),
     ([0, 0, 10], None, None), ([4, 5], None, None), ([6, 0, 0, 8, 5, 5], None, None), ([0, 0, 5, 0, 0, 10, 0, 0, 5], None, None)],
    [([0, 0], 1, None), ([0, 0], 2, None), ([6], 0, None), ([6], 1, None), ([4], 1, None), ([0, 0, 10], 0, None),
     ([5, 5], None, [0, 0, 5, 0, 0, 5, 6, 0, 0, 5]), ([6, 15, 6, 0, 0, 5], None, []), ([0, 0, 10, 6, 0, 0, 5], None, [])],
    [([0, 0], 5, T2), ([0, 0], 6, T2), ([6], 4, T2), ([6], 5, T2), ([4], 5, T2), ([0, 0], 4, T3), ([0, 0], 5, T3),
     ([6], 3, T3), ([6], 4, T3), ([4], 4, T3)],
    [([0, 0], 16, T1), ([0, 0], 17, T1), ([6], 16, T1), ([6], 17, T1), ([4], 16, T1)]]
FAR = [[4], [6, 4], [6, 0, 0, 5]]


def items(k):
    pre, g, tail = k
    return pre + ([5] * g + [('F', 1)] if g is not None else []) + (
        [6, 6, 6, ('W', 'c'), 0, 0, ('L', 1, 0, 0, 0)] if tail is None else tail)


def opt(x): return 'none' if x is None else f'(some {x})'


HEAD = '''import JunkBase

/-!
# Junk behind the ones, tables %s

Written by `py/junk.py`; every row is one evaluation of `play`, checked by the kernel.
-/

namespace H39050.Endings

'''
CHECK = 'set_option maxRecDepth 1000000 in\ntheorem %s_covers : covers %s = true := by decide +kernel\n\n'


def main(d):
    names = []
    for i, ks in enumerate(KINDS, 1):
        out = HEAD % i
        for n, k in enumerate(ks, 1):
            name = f'junk{i}_{n}'
            Q, t = lean(name, items(k), k[2] is None)
            kind = f'⟨{k[0]}, {opt(k[1])}, {opt(k[2])}⟩'
            out += t + '\n' + CHECK % (name, f'{"true" if k[2] is None else "false"} (Kind.its {kind}) {Q} 0 0 {name}')
            names.append((kind, Q, name))
        if i == 1:
            for n, J in enumerate(FAR, 1):
                Q, t = lean(f'far{n}', J, True)
                out += t + '\n' + CHECK % (f'far{n}', f'true ({J}.map .n) 9 17 1 far{n}')
        open(f'{d}/Junk{i}.lean', 'w').write(out + 'end H39050.Endings\n')
    here = __file__.rsplit('/', 1)[0] if '/' in __file__ else '.'
    s = open(here + '/junk_list.txt').read()
    s = s.replace('LIST', '  ' + ',\n  '.join(f'⟨{k}, {Q}, {n}⟩' for k, Q, n in names))
    s = s.replace('PROOFS', ', '.join(f'{n}_covers' for _, _, n in names))
    s = s.replace('MAXQ', str(max(Q for _, Q, _ in names)))
    open(d + '/Junk.lean', 'w').write(s)


if __name__ == '__main__': main(sys.argv[1])
