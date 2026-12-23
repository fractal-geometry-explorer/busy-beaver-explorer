#!/usr/bin/env python3
"""The run of a sweeping machine as two sweep transducers, a fast gap-list simulator, and halts-iff in Lean.

General form of `holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/py/sweeps.py` (first written for that machine):
the machine is an argument, and the halting frames are read off the table.

A *frame* is (direction, state, window, the tape behind, the tape ahead): the window is the last cells written,
at most two.  `cell()` computes one move from the machine by a bounded run on the window, the input cell and
nothing else: `adv` (the head steps onto the next input cell), `turn` (it leaves the window on the far side and
sweeps the other way) or `halt`.  `table()` closes the reachable entries from blank tape.  The table is finite
for every machine; it is a useful description when the machine sweeps (few turns per step).

Each side of the tape is kept as a list of runs (gap word, count): a gap word (g1, g2, ...) is the cells
0^g1 1 0^g2 1 ..., nearest cell first.  `Sim` crosses a whole run in one move when every copy of the word is
crossed without a turn.

Usage:
  sweeps.py MACHINE table              the transducer table
  sweeps.py MACHINE check N            compare with direct simulation after every move up to N steps
  sweeps.py MACHINE events MAXSTEPS    turns at an end of the tape (at most 3 cells behind), with step counts
  sweeps.py MACHINE lean               write holdouts/MACHINE/lean/Sweeps.lean (the table and the halts-iff proof)

The Lean file needs every halting entry of the table to be the machine's undefined transition met in one
direction of sweep (true for the machines it was run on; the script stops otherwise).
"""
import os
import re
import sys
from functools import lru_cache

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")

MACHINE = sys.argv[1]
T = {}
for _i, _s in enumerate(MACHINE.split('_')):
    for _r in (0, 1):
        _t = _s[3 * _r:3 * _r + 3]
        T[('ABCDEF'[_i], _r)] = None if _t == '---' else (int(_t[0]), 1 if _t[1] == 'R' else -1, _t[2])
W = 2


@lru_cache(None)
def cell(d, q, w, b):
    """One move.  d = 'R' or 'L'.  Coordinates along the sweep: input cell b at 0, window w at -1, -2 (nearest
    first), the next input cell at +1.  Returns
      ('adv', q', w', out, n): head on the next input cell; out = cells that left the window (nearest first),
      ('turn', q', w', extra, n): head on the first cell behind the window, now sweeping the other way; the
          new window w' and then extra (nearest first) are in front of the old input,
      ('halt', n)."""
    sg = 1 if d == 'R' else -1
    tape = {0: b}
    for i, c in enumerate(w):
        tape[-1 - i] = c
    pos, n = 0, 0
    while True:
        t = T[(q, tape[pos])]
        if t is None:
            return ('halt', n)
        wr, mv, q = t
        tape[pos] = wr
        pos += mv * sg
        n += 1
        if pos == 1:
            cells = tuple(tape[-i] for i in range(len(w) + 1))
            return ('adv', q, cells[:W], cells[W:], n)
        if pos < -len(w):
            cells = tuple(tape[i] for i in range(pos + 1, 1))
            return ('turn', q, cells[:W], cells[W:], n)
        assert n < 1000


START = ('R', 'A', ())


def table():
    seen, todo, tab = set(), [START], {}
    while todo:
        s = todo.pop()
        if s in seen:
            continue
        seen.add(s)
        d, q, w = s
        for b in (0, 1):
            r = cell(d, q, w, b)
            tab[(s, b)] = r
            if r[0] == 'adv':
                todo.append((d, r[1], r[2]))
            elif r[0] == 'turn':
                todo.append(('L' if d == 'R' else 'R', r[1], r[2]))
    return tab


# ---------------------------------------------------------------- sides as runs of gap words
# A side is a list of [word, count], nearest first; a word is a tuple of gaps; its cells are 0^g1 1 0^g2 1 ...

def root(w, c):
    """The primitive root of the word w repeated c times."""
    L = len(w)
    for p in range(1, L + 1):
        if L % p == 0 and w[:p] * (L // p) == w:
            return w[:p], c * (L // p)
    return w, c


def norm(side):
    """Drop empty runs, take primitive roots, merge neighbouring runs of one word, and fold repeated short
    patterns of single words at the front into runs."""
    out = []
    for w, c in side:
        if c == 0 or not w:
            continue
        w, c = root(w, c)
        if out and out[-1][0] == w:
            out[-1][1] += c
        else:
            out.append([w, c])
    changed = True
    while changed:
        changed = False
        for p in range(1, 5):
            if len(out) > p and all(out[i][1] == 1 for i in range(p)):
                cat = sum((out[i][0] for i in range(p)), ())
                w2, c2 = out[p]
                cw, cc = root(cat, 1)
                if cw == w2:
                    out = [[w2, c2 + cc]] + out[p + 1:]
                    changed = True
                    break
            if len(out) >= 2 * p and all(out[i][1] == 1 for i in range(2 * p)):
                a = sum((out[i][0] for i in range(p)), ())
                b = sum((out[i][0] for i in range(p, 2 * p)), ())
                if a == b:
                    w, c = root(a, 2)
                    out = [[w, c]] + out[2 * p:]
                    changed = True
                    break
    return out


FRONT = 8


def front(new, side):
    """norm on the new runs and the first runs of the side only (the rest is already normal)."""
    return norm(new + side[:FRONT]) + side[FRONT:]


def pop_bit(side):
    """Read and remove the nearest cell; blank tape beyond the last run."""
    if not side:
        return 0, side
    w, c = side[0]
    rest = ([[w[1:], 1]] if len(w) > 1 else []) + ([[w, c - 1]] if c > 1 else []) + side[1:]
    g = w[0]
    if g > 0:
        return 0, [[(g - 1,), 1]] + rest
    return 1, rest


def gaps_of(cells):
    """cells (nearest first) -> (gaps of the complete tokens, trailing zeros)."""
    gs, z = [], 0
    for x in cells:
        if x:
            gs.append(z)
            z = 0
        else:
            z += 1
    return gs, z


def push(side, cells, m=1):
    """Put the cells (nearest first) m times in front of the side."""
    if m == 0 or not cells:
        return side
    cells = tuple(cells)
    if 1 not in cells:
        z = len(cells) * m
        if not side:
            return side
        w, c = side[0]
        rest = ([[w[1:], 1]] if len(w) > 1 else []) + ([[w, c - 1]] if c > 1 else []) + side[1:]
        return [[(w[0] + z,), 1]] + rest
    p = cells.index(1)
    x = cells[p + 1:]
    gy, q = gaps_of(x)
    new = [[(p,), 1]]
    if m > 1:
        new.append([tuple(gy) + (q + p,), m - 1])
    if gy:
        new.append([tuple(gy), 1])
    side = push(side, (0,) * q) if q else side
    return front(new, side)


def show(side):
    s = []
    for w, c in side:
        ws = ' '.join(map(str, w))
        s.append(ws if c == 1 else (f'{ws}^{c}' if len(w) == 1 else f'({ws})^{c}'))
    return ' '.join(s)


def side_cells(side):
    out = []
    for w, c in side:
        for _ in range(c):
            for g in w:
                out += [0] * g + [1]
    return out


# ---------------------------------------------------------------- the simulator
class Sim:
    def __init__(self):
        self.d, self.q, self.w = START
        self.side = {'L': [], 'R': []}   # side['R'] = tape right of the window region (input when d == 'R')
        self.steps = 0
        self.halted = False
        self.wordcache = {}

    def feed_word(self, s, word):
        key = (s, word)
        if key in self.wordcache:
            return self.wordcache[key]
        d, q, w = s
        outs = []
        n = 0
        res = None
        for g in word:
            for b in [0] * g + [1]:
                r = cell(d, q, w, b)
                if r[0] != 'adv':
                    res = None
                    break
                _, q, w, o, k = r
                outs.append(o)
                n += k
            else:
                continue
            break
        else:
            out = tuple(c for o in reversed(outs) for c in o)   # nearest first
            res = ((d, q, w), out, n)
        self.wordcache[key] = res
        return res

    def move(self):
        """One move: a run of words crossed at once, or one cell."""
        d = self.d
        inp = 'R' if d == 'R' else 'L'
        beh = 'L' if d == 'R' else 'R'
        S = self.side
        s = (d, self.q, self.w)
        if S[inp] and S[inp][0][1] >= 2:
            word, cnt = S[inp][0]
            seq, seen = [s], {s: 0}
            outs, ns = [], []
            ok = True
            while len(seq) <= cnt:
                r = self.feed_word(seq[-1], word)
                if r is None:
                    ok = False
                    break
                s2, o, n = r
                outs.append(o)
                ns.append(n)
                if s2 in seen:
                    seq.append(s2)
                    break
                seen[s2] = len(seq)
                seq.append(s2)
            k = len(outs)   # words crossed so far, all valid
            if k >= 1:
                if ok and len(seq) - 1 == k and seq[-1] in seen and seen[seq[-1]] < k and k < cnt:
                    j = seen[seq[-1]]
                    P = k - j
                    m = (cnt - j) // P
                    rem = cnt - j - m * P
                    # prefix j words, m periods, rem words
                    total_words = j + m * P + rem
                    side = S[beh]
                    for i in range(j):
                        side = push(side, outs[i])
                    per = tuple(c for i in reversed(range(j, k)) for c in outs[i])
                    side = push(side, per, m)
                    for i in range(j, j + rem):
                        side = push(side, outs[i])
                    S[beh] = side
                    fs = seq[j + rem]
                    self.steps += sum(ns[:j]) + m * sum(ns[j:k]) + sum(ns[j:j + rem])
                    used = total_words
                else:
                    used = k
                    side = S[beh]
                    for i in range(k):
                        side = push(side, outs[i])
                    S[beh] = side
                    fs = seq[k]
                    self.steps += sum(ns[:k])
                rest = S[inp][1:]
                if cnt - used:
                    rest = [[word, cnt - used]] + rest
                S[inp] = rest
                self.d, self.q, self.w = fs
                return 'run'
        b, S[inp] = pop_bit(S[inp])
        r = cell(d, self.q, self.w, b)
        if r[0] == 'halt':
            self.halted = True
            self.steps += r[1]
            return 'halt'
        if r[0] == 'adv':
            _, self.q, self.w, o, n = r
            S[beh] = push(S[beh], o)
            self.steps += n
            return 'adv'
        _, self.q, self.w, extra, n = r
        # head moved onto the nearest cell of the old behind side; the consumed input cell is in the window
        S[inp] = push(S[inp], extra)
        self.d = 'L' if d == 'R' else 'R'
        self.steps += n
        return 'turn'

    def tape(self):
        """(left cells nearest first, head cell, right cells, state) as in a direct simulation."""
        S = self.side
        if self.d == 'R':
            left = list(self.w) + side_cells(S['L'])
            right = side_cells(S['R'])
        else:
            right = list(self.w) + side_cells(S['R'])
            left = side_cells(S['L'])
        if self.d == 'R':
            head = right[0] if right else 0
            right = right[1:]
        else:
            head = left[0] if left else 0
            left = left[1:]
        return left, head, right, self.q


def direct(maxsteps):
    tape, pos, q, n = {}, 0, 'A', 0
    while n < maxsteps:
        yield n, tape, pos, q
        t = T[(q, tape.get(pos, 0))]
        if t is None:
            return
        wr, mv, q = t
        tape[pos] = wr
        pos += mv
        n += 1


def strip(l):
    l = list(l)
    while l and l[-1] == 0:
        l.pop()
    return l


def check(N):
    sim = Sim()
    gen = direct(N + 1)
    cur = next(gen)
    k = 0
    while sim.steps < N:
        r = sim.move()
        if r == 'halt':
            raise SystemExit('halt?')
        if sim.steps > N:
            break
        while cur[0] < sim.steps:
            cur = next(gen)
        n, tape, pos, q = cur
        if n != sim.steps:
            break
        left, head, right, qq = sim.tape()
        dl = [tape.get(pos - 1 - i, 0) for i in range(len(left) + 3)]
        dr = [tape.get(pos + 1 + i, 0) for i in range(len(right) + 3)]
        assert q == qq and tape.get(pos, 0) == head and strip(dl) == strip(left) and strip(dr) == strip(right), n
        k += 1
    print('agree at', k, 'moves up to step', sim.steps)


def lean_bits(t):
    return '[' + ', '.join('true' if x else 'false' for x in t) + ']'


def namespace():
    import os
    path = os.path.join(ROOT, 'holdouts', MACHINE, 'lean', 'Machine.lean')
    return re.search(r'^namespace (\S+)', open(path).read(), re.M).group(1)


def gen_lean():
    tab = table()
    d0, q0, b0 = halting()
    states = sorted({s for s, _ in tab}, key=str)
    lines = []
    for (s, b), r in sorted(tab.items(), key=str):
        d, q, w = s
        key = f"  | {'true' if d == 'R' else 'false'}, .{q}, {lean_bits(w)}, {'true' if b else 'false'}"
        if r[0] == 'adv':
            lines.append(f"{key} => some (.adv .{r[1]} {lean_bits(r[2])} {lean_bits(r[3])} {r[4]})")
        elif r[0] == 'turn':
            lines.append(f"{key} => some (.turn .{r[1]} {lean_bits(r[2])} {lean_bits(r[3])} {r[4]})")
    good = ',\n    '.join(f"({'true' if d == 'R' else 'false'}, .{q}, {lean_bits(w)})" for d, q, w in states)
    return TEMPLATE.replace('@ENTRIES@', '\n'.join(lines)).replace('@GOOD@', good).replace(
        '@NSTATES@', str(len(states))).replace('@NENT@', str(len(lines))).replace(
        '@M@', MACHINE).replace('@NS@', namespace()).replace('@SIDE@', 'right' if d0 == 'R' else 'left').replace(
        '@DIR@', 'true' if d0 == 'R' else 'false').replace('@Q@', q0).replace('@B@', 'true' if b0 else 'false').replace(
        '@BD@', str(b0)).replace('@SDIR@', 's.1' if d0 == 'R' else '!s.1').replace(
        '@SB@', 'b' if b0 else '!b').replace('@SIMP@', '' if d0 == 'R' else 'Bool.false_eq_true, ').replace(
        '@RW@', 'app_ht A, ' if d0 == 'R' else '').replace('@H1@', 'h1.1.1' if d0 == 'R' else 'by simpa using h1.1.1').replace(
        '@H3@', 'h1.2' if b0 else 'by simpa using h1.2')



def events(maxsteps, cb):
    """Turns at an end of the tape: after the turn at most 3 cells are behind the head.  cb gets the step, the new
    direction and the gap word ahead."""
    sim = Sim()
    while sim.steps < maxsteps:
        r = sim.move()
        if r == 'halt':
            cb('HALT', sim.steps, '')
            return
        if r == 'turn':
            behind = sim.side['L' if sim.d == 'R' else 'R']
            if sum(c * (sum(w) + len(w)) for w, c in behind) <= 3:
                cb(sim.steps, sim.d, show(norm([list(x) for x in sim.side[sim.d]])))


def halting():
    """(direction, state, input cell) of the halting entries; they must agree."""
    hs = {(s[0], s[1], b) for (s, b), r in table().items() if r[0] == 'halt'}
    assert len(hs) == 1, hs
    (d, q, b), = hs
    assert T[(q, b)] is None
    assert all(r[0] == 'halt' for (s, bb), r in table().items() if s[1] == q and bb == b and s[0] == d)
    return d, q, b


TEMPLATE = r"""import Machine
import TM.ListFrame

/-!
# @M@: the run as two sweep transducers, and halting as a frame map

Generated by `py/sweeps.py lean`; do not edit by hand.

The head sweeps across the tape, right and left, and while it sweeps it never goes back more than two cells
behind the farthest cell of the current sweep.  So the run is a transducer: a frame `Fr` is the direction of the
sweep, the state, a *window* of at most two cells just behind the head (the last ones written, which the machine
may still change), the cells ahead (the input, the head on its first cell) and the cells behind the window (final
for this sweep).  One move (`ent`, @NENT@ entries on @NSTATES@ triples direction-state-window) reads one input cell and
either

* `adv`: the head steps onto the next input cell; the cells that left the window go behind, or
* `turn`: the head leaves the window on the far side, onto the first cell behind it, and sweeps the other way;
  the new window and some more cells go in front of the old input, which is now behind.

Each entry is checked (`table_ok`, by `decide`) by running the machine on the window, the input cell and the one or
two cells beside them (both values), with `TM.Sync.wrun`: the run never reads past these cells, so it holds for
every tape (`wrun_ok`).  A @SIDE@ sweep that reads @BD@ in state @Q@ halts; every other frame of the table moves on.

**`halts_iff`**: the machine halts from blank tape if and only if some iterate of the frame map `next` from the
blank frame is a `Stop` frame (sweeping @SIDE@ in state @Q@ with input cell @BD@).  The frames are lists of cells, so
`next` is a map on lists; `py/sweeps.py` runs the same map on run-length gap lists.
-/

namespace @NS@

open TM TM.Sync

/-- One move of the transducer: new state, new window (nearest first), cells that leave the window (nearest first)
and the number of machine steps. -/
inductive Mv where
  | adv (q : St) (w out : List Bool) (n : Nat)
  | turn (q : St) (w extra : List Bool) (n : Nat)
  deriving DecidableEq, Repr

/-- The table: sweeping right (`true`) or left, state, window, input cell. -/
def ent : Bool → St → List Bool → Bool → Option Mv
@ENTRIES@
  | _, _, _, _ => none

/-- The direction-state-window triples of the table. -/
def goodS : List (Bool × St × List Bool) := [
    @GOOD@]

/-- A frame.  Sweeping right: the window and then `behind` are left of the head, which is on the first cell of
`ahead`.  Sweeping left: the head is on the first cell of `ahead` (the cells on its left, nearest first), the
window and then `behind` are on its right.  Beyond the lists the tape is blank. -/
structure Fr where
  right : Bool
  q : St
  w : List Bool
  ahead : List Bool
  behind : List Bool
  deriving DecidableEq, Repr

def Fr.cfg (f : Fr) : Config :=
  if f.right then ⟨app f.w (app f.behind blank), app f.ahead blank, f.q⟩
  else ⟨app f.ahead.tail blank, cons (f.ahead.headD false) (app f.w (app f.behind blank)), f.q⟩

/-- One move of the frame map. -/
def next (f : Fr) : Option Fr :=
  match ent f.right f.q f.w (f.ahead.headD false) with
  | some (.adv q w out _) => some ⟨f.right, q, w, f.ahead.tail, out ++ f.behind⟩
  | some (.turn q w extra _) => some ⟨!f.right, q, w, f.behind, extra ++ f.ahead.tail⟩
  | none => none

/-- The frames the table covers. -/
def Good (f : Fr) : Prop := (f.right, f.q, f.w) ∈ goodS

/-- Sweeping @SIDE@ in state @Q@ onto a @BD@: the machine halts here. -/
def Stop (f : Fr) : Prop := f.right = @DIR@ ∧ f.q = .@Q@ ∧ f.ahead.headD false = @B@

/-- The frame of blank tape. -/
def f0 : Fr := ⟨true, .A, [], [], []⟩

/-! ## Checking the table -/

def isOk : WRes St → List Bool → List Bool → St → Bool
  | .ok ⟨l, r, s⟩, l', r', s' => l == l' && r == r' && s == s'
  | _, _, _, _ => false

theorem isOk_eq {x : WRes St} {l r : List Bool} {s : St} (h : isOk x l r s = true) : x = .ok ⟨l, r, s⟩ := by
  unfold isOk at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · simp at h

/-- The entry `m` for sweeping right in state `q` with window `w` onto `b`, for both values of the cell `a` behind
the window. -/
def okR (q : St) (w : List Bool) (b : Bool) : Mv → Bool
  | .adv q' w' out n => 0 < n && [false, true].all fun a =>
      isOk (wrun trans n ⟨w ++ [a], [b], q⟩) (w' ++ out ++ [a]) [] q'
  | .turn q' w' extra n => 0 < n && [false, true].all fun a =>
      isOk (wrun trans n ⟨w ++ [a], [b], q⟩) [] (a :: (w' ++ extra)) q'

/-- The same sweeping left, for both values of the next input cell `a` and of the cell `c` behind the window. -/
def okL (q : St) (w : List Bool) (b : Bool) : Mv → Bool
  | .adv q' w' out n => 0 < n && [false, true].all fun a => [false, true].all fun c =>
      isOk (wrun trans n ⟨[a], b :: (w ++ [c]), q⟩) [] (a :: (w' ++ out ++ [c])) q'
  | .turn q' w' extra n => 0 < n && [false, true].all fun a => [false, true].all fun c =>
      isOk (wrun trans n ⟨[a], b :: (w ++ [c]), q⟩) (w' ++ extra ++ [a]) [c] q'

def target : Bool → Mv → Bool × St × List Bool
  | d, .adv q w _ _ => (d, q, w)
  | d, .turn q w _ _ => (!d, q, w)

/-- Every entry of every triple is right, leads to a triple of the table, and only F onto 1 is missing. -/
def tableOk : Bool := goodS.all fun s => [false, true].all fun b =>
  match ent s.1 s.2.1 s.2.2 b with
  | some m => (if s.1 then okR s.2.1 s.2.2 b m else okL s.2.1 s.2.2 b m) && goodS.contains (target s.1 m)
  | none => @SDIR@ && s.2.1 == .@Q@ && @SB@

theorem table_ok : tableOk = true := by decide

/-! ## The frame map is the machine -/

theorem app_ht (l : List Bool) : app l blank = cons (l.headD false) (app l.tail blank) := by
  cases l with
  | nil => exact cons_false_blank.symm
  | cons a l => rfl

/-- What `okR` / `okL` give for one entry. -/
theorem entry_ok {d : Bool} {q : St} {w : List Bool} {b : Bool} {m : Mv} (hg : (d, q, w) ∈ goodS)
    (he : ent d q w b = some m) :
    (if d then okR q w b m else okL q w b m) = true ∧ (target d m) ∈ goodS := by
  have h := table_ok
  unfold tableOk at h
  rw [List.all_eq_true] at h
  have h1 := h _ hg
  rw [List.all_eq_true] at h1
  have h2 := h1 b (by cases b <;> simp)
  simp only [he, Bool.and_eq_true, List.contains_iff_mem] at h2
  exact ⟨h2.1, h2.2⟩

theorem all2 {p : Bool → Bool} (h : [false, true].all p = true) (a : Bool) : p a = true := by
  rw [List.all_eq_true] at h; exact h a (by cases a <;> simp)

/-- Split appended words and one-cell words into cells. -/
theorem app_split (x y : List Bool) (t : Tape) : app (x ++ y) t = app x (app y t) := (app_app x y t).symm

theorem cfgR (q : St) (w A B : List Bool) : Fr.cfg ⟨true, q, w, A, B⟩ =
    emb ⟨w ++ [B.headD false], [A.headD false], q⟩ (app B.tail blank) (app A.tail blank) := by
  simp only [Fr.cfg, ↓reduceIte, emb, app_split, app_cons, app_nil]
  simp only [← app_ht]

theorem cfgL (q : St) (w A B : List Bool) : Fr.cfg ⟨false, q, w, A, B⟩ =
    emb ⟨[A.tail.headD false], A.headD false :: (w ++ [B.headD false]), q⟩ (app A.tail.tail blank)
      (app B.tail blank) := by
  simp only [Fr.cfg, Bool.false_eq_true, ↓reduceIte, emb, app_split, app_cons, app_nil]
  simp only [← app_ht]

theorem sound (f f' : Fr) (hg : Good f) (h : next f = some f') :
    ∃ n, 0 < n ∧ steps n f.cfg = some f'.cfg := by
  obtain ⟨d, q, w, A, B⟩ := f
  unfold next at h
  cases he : ent d q w (A.headD false) with
  | none => rw [he] at h; simp at h
  | some m =>
    rw [he] at h
    obtain ⟨hok, -⟩ := entry_ok hg he
    cases m with
    | adv q' w' out n =>
      simp only [Option.some.injEq] at h
      subst h
      cases d with
      | true =>
        simp only [↓reduceIte, okR, Bool.and_eq_true, decide_eq_true_eq] at hok
        refine ⟨n, hok.1, ?_⟩
        rw [cfgR]
        refine (wrun_ok trans n (isOk_eq (all2 hok.2 (B.headD false))) _ _).trans ?_
        congr 1
        simp only [Fr.cfg, ↓reduceIte, emb, app_split, app_cons, app_nil]
        simp only [← app_ht]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, okL, Bool.and_eq_true, decide_eq_true_eq] at hok
        refine ⟨n, hok.1, ?_⟩
        rw [cfgL]
        refine (wrun_ok trans n (isOk_eq (all2 (all2 hok.2 (A.tail.headD false)) (B.headD false))) _ _).trans ?_
        congr 1
        simp only [Fr.cfg, Bool.false_eq_true, ↓reduceIte, emb, app_split, app_cons, app_nil]
        simp only [← app_ht]
    | turn q' w' extra n =>
      simp only [Option.some.injEq] at h
      subst h
      cases d with
      | true =>
        simp only [↓reduceIte, okR, Bool.and_eq_true, decide_eq_true_eq] at hok
        refine ⟨n, hok.1, ?_⟩
        rw [cfgR]
        refine (wrun_ok trans n (isOk_eq (all2 hok.2 (B.headD false))) _ _).trans ?_
        congr 1
        simp only [Fr.cfg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, emb, app_split, app_cons, app_nil]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, okL, Bool.and_eq_true, decide_eq_true_eq] at hok
        refine ⟨n, hok.1, ?_⟩
        rw [cfgL]
        refine (wrun_ok trans n (isOk_eq (all2 (all2 hok.2 (A.tail.headD false)) (B.headD false))) _ _).trans ?_
        congr 1
        simp only [Fr.cfg, Bool.not_false, ↓reduceIte, emb, app_split, app_cons, app_nil]
        simp only [← app_ht]

theorem good (f f' : Fr) (hg : Good f) (h : next f = some f') : Good f' := by
  obtain ⟨d, q, w, A, B⟩ := f
  unfold next at h
  cases he : ent d q w (A.headD false) with
  | none => rw [he] at h; simp at h
  | some m =>
    rw [he] at h
    obtain ⟨-, ht⟩ := entry_ok hg he
    cases m with
    | adv q' w' out n =>
      simp only [Option.some.injEq] at h; subst h; exact ht
    | turn q' w' extra n =>
      simp only [Option.some.injEq] at h; subst h; exact ht

theorem stop_halts (f : Fr) (_ : Good f) (hs : Stop f) : TM.Halts trans f.cfg := by
  obtain ⟨d, q, w, A, B⟩ := f
  obtain ⟨h1, h2, h3⟩ := hs
  simp only at h1 h2 h3
  subst h1; subst h2
  refine ⟨0, _, rfl, ?_⟩
  simp only [Fr.cfg, @SIMP@↓reduceIte, TM.step]
  rw [@RW@cons_zero, h3]
  rfl

theorem none_stop (f : Fr) (hg : Good f) (h : next f = none) : Stop f := by
  obtain ⟨d, q, w, A, B⟩ := f
  unfold next at h
  have hn : ent d q w (A.headD false) = none := by
    cases he : ent d q w (A.headD false) with
    | none => rfl
    | some m => rw [he] at h; cases m <;> simp at h
  have ht := table_ok
  unfold tableOk at ht
  rw [List.all_eq_true] at ht
  have h1 := all2 (ht _ hg) (A.headD false)
  simp only [hn, Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨@H1@, h1.1.2, @H3@⟩

theorem good0 : Good f0 := by unfold Good f0; decide

/-- **Halting is reaching a stop frame.**  The machine halts from blank tape if and only if some iterate of the
transducer map `next` from the blank frame is a @SIDE@ sweep in state @Q@ onto a @BD@. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k f, iterF next k f0 = some f ∧ Stop f :=
  frames_halts_iff trans Fr.cfg next Good Stop sound good stop_halts none_stop (n0 := 0) (p0 := f0) rfl good0

end @NS@
"""


if __name__ == '__main__':
    cmd = sys.argv[2] if len(sys.argv) > 2 else 'table'
    if cmd == 'table':
        tab = table()
        for (s, b), r in sorted(tab.items(), key=str):
            print(s, b, r)
        print(len({s for s, _ in tab}), 'states,', sum(r[0] != 'halt' for r in tab.values()), 'entries,',
              sum(r[0] == 'halt' for r in tab.values()), 'halting')
    elif cmd == 'check':
        check(int(float(sys.argv[3])))
    elif cmd == 'events':
        events(float(sys.argv[3]), lambda n, d, w: print(n, d, ':', w if len(w) < 300 else w[:300] + ' ...', flush=True))
    elif cmd == 'lean':
        path = os.path.join(ROOT, 'holdouts', MACHINE, 'lean', 'Sweeps.lean')
        open(path, 'w').write(gen_lean())
        print('wrote', os.path.normpath(path))
