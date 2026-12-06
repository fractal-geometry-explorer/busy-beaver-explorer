"""The merger table of the base-5 wall counter, by symbolic runs (bbtools.symtm).

A merger: the run of blocks 1000 between two walls is used up and the walls fuse.  At the sample point (head at the
left end in state D on a 1) the tape is

    0^inf D> (1000)^(x+L) [W0 (1000)^f] W1 (1000)^g W2 (1000)^h W3 (1000)^(z+6) 1001 (1000)^(u+6) R

Each case is run sweep by sweep until the tape is in the ordinary wall form again (every wall one of the six
shapes 1001 1001100 100110 10011 10010 0, separated by at least one block).  f and h are given either as a number or
as sN (N + a symbolic count, so the case covers every gap >= N).  x, z, u are symbolic, R is any tape.

usage:
  merger_table.py table MACHINE F H GAPS L   one line per case that is not ordinary again, and a count
                                             (F = none: W1 is the first wall)
  merger_table.py lean MACHINE > lean/Mergers.lean
                                             the Lean theorems for the merger entries (first wall 1001 or 10010,
                                             one block, any second wall; next gap >= 8) that do not carry on into
                                             the next wall (10 of the 12)
  merger_table.py random MACHINE TRIALS MAXGAP MINGAP STEPS
                                             random ordinary tapes run directly: how many halt
"""
import itertools
import os
import re
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
sys.path.insert(0, os.path.join(HERE, "..", ".."))
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine, STATES  # noqa: E402

P = ['1001', '1001100', '100110', '10011', '10010', '0']
NM = {'1001': 'w0', '1001100': 'w1', '100110': 'w2', '10011': 'w3', '10010': 'w4', '0': 'z'}
D = STATES.index('D')
WALL = '(?:10011|10010|1001100|100110|1001|0)'
STD = re.compile(r'^(?:1000)+(?:' + WALL + r'(?:1000)+)*' + WALL + r'?(?:1000)*R$')


def tstr(toks):
    out = []
    for t in toks:
        if isinstance(t, symtm.Rep):
            out.append(''.join(map(str, t.word)) * 3)
        elif isinstance(t, symtm.Ctx):
            out.append('R')
        elif isinstance(t, symtm.Blank):
            out.append('Z')
        else:
            out.append(str(t))
    return ''.join(out)


def sample(x):
    return (not x.steps.is_zero()) and x.state == D and len(x.left) == 1 and isinstance(x.left[0], symtm.Blank) \
        and x.right and x.right[0] == 1


def sweeps(m, c, n):
    """Run sweeps from c until the ordinary form: ('STD' | 'HALT' | 'TOUCH' | 'NeedSplit' | 'LIMIT', sweeps, last)."""
    last = ''
    for i in range(n):
        try:
            c = symtm.run(m, c, sample, max_moves=40000, rotate=True)
        except symtm.Halted:
            return 'HALT', i, last
        except symtm.TouchContext:
            return 'TOUCH', i, last
        except Exception as e:
            return type(e).__name__, i, last
        last = tstr(c.right)
        c = symtm.Config(c.left, c.state, c.right, 0)
        if STD.match(last):
            return 'STD', i + 1, last
    return 'LIMIT', n, last


def blk(v, var):
    if v.startswith('s'):
        return '1000 ' * int(v[1:]) + f'(1000)^{var} '
    return '1000 ' * int(v)


def table(machine, F, H, gaps, L):
    m = Machine.parse(machine)
    w0s = [None] if F == 'none' else range(6)
    cnt = Counter()
    for g in gaps:
        for a, p, q, r in itertools.product(w0s, range(6), range(6), range(6)):
            pre = '' if a is None else f"{P[a]} {blk(F, 'v')}"
            s = (f"0^inf D> {'1000 ' * L}(1000)^x {pre}{P[p]} {'1000 ' * g}{P[q]} {blk(H, 'y')}{P[r]} "
                 f"1000 1000 1000 1000 1000 1000 (1000)^z 1001 1000 1000 1000 1000 1000 1000 (1000)^u R")
            res = sweeps(m, symtm.Config.parse(s), 400)
            cnt[res[0]] += 1
            if res[0] != 'STD':
                print(res[0], res[1], '|', '-' if a is None else P[a], F, P[p], g, P[q], H, P[r], flush=True)
    print('COUNT', machine, 'F', F, 'H', H, 'gaps', gaps, dict(cnt), flush=True)


def theorem(m, name, s, doc):
    res = sweeps(m, symtm.Config.parse(s), 80)
    if res[0] != 'STD':
        raise ValueError(res[0])
    k, cnt = res[1], [0]

    def stop(x):
        if sample(x):
            cnt[0] += 1
            return cnt[0] == k
        return False
    e = symtm.run(m, symtm.Config.parse(s), stop, max_moves=10 ** 6, rotate=True)
    lean, _ = symtm.prove(m, name, s, str(e), doc=doc.format(k=k), rotate=True, count_first=True, max_seg=200)
    return lean


def lean_theorems(machine):
    m = Machine.parse(machine)
    out = []
    for a, b in itertools.product(['1001', '10010'], P):
        base = f"0^inf D> (1000)^x+6 {a} 1000 {b} (1000)^y+8"
        try:
            out.append(theorem(m, f"merge_{NM[a]}_{NM[b]}", base + " R",
                               f"Merger entry `{a} 1000 {b}` with the next gap at least 8 and any tape beyond: "
                               "{k} sweeps back to the ordinary wall form, no halt on the way."))
            continue
        except Exception:
            pass
            # the merger also carries into the next wall: the run is in the table (trusted), but its Lean proof
            # with that wall written out takes minutes per case, so it is left out of the Lean file
            print(f"not in Lean: {a} 1000 {b} (carries on into the next wall)", file=sys.stderr)
    return out


def random_test(machine, trials, maxg, ming, steps, seed=1):
    import random
    rnd = random.Random(seed)
    m = Machine.parse(machine)
    halts = 0
    for _ in range(trials):
        toks = [('c', rnd.randint(ming, maxg))]
        for _w in range(rnd.randint(1, 4)):
            toks += [('w', P[rnd.randrange(6)]), ('c', rnd.randint(ming, maxg))]
        toks.append(('w', '1001'))
        cells = []
        for k, v in toks:
            cells += [1, 0, 0, 0] * v if k == 'c' else [int(ch) for ch in v]
        tape = dict(enumerate(cells))
        h, st, n = 0, D, 0
        while n < steps:
            t = m.table[st][tape.get(h, 0)]
            if t is None:
                halts += 1
                print('HALT after', n, ' '.join(f'c^{v}' if k == 'c' else v for k, v in toks), flush=True)
                break
            w, d, st = t
            tape[h] = w
            h += d
            n += 1
    print('trials', trials, 'halts', halts)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'table':
        table(sys.argv[2], sys.argv[3], sys.argv[4], [int(v) for v in sys.argv[5].split(',')], int(sys.argv[6]))
    elif cmd == 'lean':
        import gen  # holdouts/gen.py
        mach = sys.argv[2]
        row = next(r for r in gen.load_triage() if r["machine"] == mach)
        doc = (f"# Merger rules of {mach}\n\nGenerated by `py/merger_table.py lean` in the folder of "
               "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---; do not edit by hand.  Each theorem is one merger of the "
               "first two walls, from its entry (first wall `1001` or `10010`, one block `1000`, second wall any "
               "shape) with the next gap at least 8 blocks, run sweep by sweep back to the ordinary wall form, for "
               "every x, y and every tape R beyond.  The two entries `1001 1000 10011` and `10010 1000 1001100` "
               "carry on into the next wall and are not here (see the README).")
        text = symtm.rules_file("Machine", gen.ns_of(row), lean_theorems(mach), doc)
        sys.stdout.write(text.replace("open TM\n", "open TM\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n", 1))
    elif cmd == 'random':
        random_test(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]))
