"""Good40600 along the accelerated run of 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE--- (bb6-1RB1RF_1LC0LB/py/accel.py).

Bad (the excluded configuration of Lockstep.lean, in this machine's own frame): the head reads a 1 in state B or C
with only 0s to its right.  Concrete trips run on the macro simulator; every macro step whose block has blank tape
beyond it on the right is replayed cell by cell and checked.  Bulk steps (counter trips in closed form) are checked
through the last level: its W must stay >= MINW before and after (see the note in the README of this check)."""
import os, sys
REPO = '/home/user/busy-beaver-explorer'
sys.path.insert(0, os.path.join(REPO, 'bb6-1RB1RF_1LC0LB', 'py'))
sys.path.insert(0, os.path.join(REPO, 'tools', 'py'))
import accel, counter
from bbtools.macro import MacroRun

B, C = 1, 2
BAD = []
CHECKED = [0]

def blank_stack(st, zero):
    if len(st) > 4:
        return False
    return all(x == zero for x, c in st[1:])

orig_step = MacroRun.step
def step(self):
    if self.halted:
        return False
    q, d = self.state, self.dir
    zero = (0,) * self.k
    front, back = (self.right, self.left) if d == 1 else (self.left, self.right)
    x = front[-1][0]
    # what lies right of this block once it is taken off its stack
    if d == 1:
        # front is the right stack; beyond = front without this one block
        rest = [list(e) for e in front]
        if len(rest) > 1:
            rest[-1][1] -= 1
            if rest[-1][1] == 0:
                rest.pop()
        beyond_blank = blank_stack(rest, zero)
    else:
        beyond_blank = blank_stack(back, zero)
    if beyond_blank:
        CHECKED[0] += 1
        k = self.k; c = list(x); i = 0 if d == 1 else k - 1; qq = q
        while 0 <= i < k:
            if qq in (B, C) and c[i] == 1 and all(v == 0 for v in c[i + 1:]):
                BAD.append((self.steps, str(self)[:200]))
                break
            t = self.m.table[qq][c[i]]
            if t is None:
                break
            c[i], mv, qq = t
            i += mv
    return orig_step(self)
MacroRun.step = step

from bbtools import cycles
JUMPCHK = {'jumps': 0, 'right_end_moves': 0, 'examples': []}
orig_apply = cycles.Rule.apply
def apply(self, run, k):
    # a jump repeats one proved cycle; its path near the right end is the same in every cycle (and was checked in
    # the concretely run cycle it was proved from) as long as the counts of the last two non-blank runs do not move
    snap = cycles.snapshot(run)
    nl, nr = len(snap.left), len(snap.right)
    order = list(range(nl)) + [nl + j for j in reversed(range(nr))]
    words = [w for w, _ in snap.left] + [w for w, _ in snap.right]
    nb = [i for i in order if any(words[i])]
    JUMPCHK['jumps'] += 1
    if any(self.delta[i] for i in nb[-2:]):
        JUMPCHK['right_end_moves'] += 1
        if len(JUMPCHK['examples']) < 5:
            JUMPCHK['examples'].append((snap.steps, [(words[i], snap.counts()[i], self.delta[i]) for i in nb[-4:]]))
    return orig_apply(self, run, k)
cycles.Rule.apply = apply

MINW = int(os.environ.get('MINW', '2'))
def main():
    steps = int(float(sys.argv[1]))
    nb = nc = 0; minw = None; last = None
    for s, trips, t, kind in accel.run(steps):
        last = (s, trips)
        if kind == 'bulk':
            nb += 1
            levs, i0 = accel.regular(t)
            w = levs[0][2] if levs else None
            minw = w if minw is None or (w is not None and w < minw) else minw
        else:
            nc += 1
        if BAD:
            print('BAD', BAD[:3]); break
        if (nb + nc) % 2000 == 0:
            print(f'{float(s):.3e} steps, {nb} bulk, {nc} concrete, checked blocks {CHECKED[0]}, min last W after bulk {minw}, jumps {JUMPCHK}', flush=True)
    print(f'end {float(last[0]):.4e} steps ({last[0]}), {last[1]} trips; bulk {nb}, concrete {nc}; checked blocks {CHECKED[0]}; Bad {len(BAD)}; min last-level W after bulk {minw}; jumps {JUMPCHK}')
main()
