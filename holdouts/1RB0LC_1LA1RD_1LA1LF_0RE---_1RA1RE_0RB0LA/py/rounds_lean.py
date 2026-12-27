"""rounds_lean.py : finds the two rounds of the family X(0, M, b) and writes lean/Rounds.lean and lean/RoundsBig.lean.

    python3 rounds_lean.py          about 1 minute

`State.move` is `move` of lean/Sym.lean, move for move: a side is a list of cells and of blocks (form, j, n), n tokens
t_(3j+2) with n = a + b i + c x + d y.  The search runs it with b = b0 + 3 i, compares the states at the arrivals at the
left end, and when three of them at equal distance differ by the same constants it proposes a loop, tested by one
symbolic period.  Nothing here is trusted: Lean repeats every move.
"""
import os
from concurrent.futures import ProcessPoolExecutor

TEXT = "1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA".split('_')
TABLE = {(i, a): (int(TEXT[i][3 * a]), TEXT[i][3 * a + 1], ord(TEXT[i][3 * a + 2]) - 65)
         for i in range(6) for a in (0, 1) if TEXT[i][3 * a] != '-'}
GL = [int(c) for c in '10111110111110101010101010111011']
ZERO = (0, 0, 0, 0)
ONE = {'T': lambda j: [0, 1] * (3 * j + 2) + [0], 'W': lambda j: [1, 0] * (3 * j + 1) + [0, 1, 0],
       'V': lambda j: [1, 1, 1, 1, 0] + [1, 0] * (3 * j)}    # nearest cell first


class Stuck(Exception):
    pass


def add(m, n):
    return tuple(p + q for p, q in zip(m, n))


def push(side, f, j, n):
    if n == ZERO:
        return
    if side and type(side[-1]) is tuple and side[-1][:2] == (f, j):
        n = add(n, side.pop()[2])
    side.append((f, j, n))


def unroll(side, f, j, n):
    if n[0] < 1:
        raise Stuck(f'count {n} may be 0')
    push(side, f, j, (n[0] - 1,) + n[1:])
    side.extend(reversed(ONE[f](j)))


def parse(r):
    """(j, cells left) if the side starts with a spelled token t_(3j+2), j <= 8"""
    i, k = len(r) - 1, 0
    while i >= 1 and type(r[i]) is int and r[i] == 0 and type(r[i - 1]) is int and r[i - 1] == 1:
        k, i = k + 1, i - 2
        if k > 26:
            return None
    if k % 3 != 2 or i < 0 or type(r[i]) is not int or r[i] != 0:
        return None
    return (k - 2) // 3, i


class State:
    """the sides are lists with the nearest item last"""

    def __init__(self, l, r, q=0, lc=False):
        self.l, self.r, self.q, self.lc = l, r, q, lc

    def copy(self):
        return State(self.l[:], self.r[:], self.q, self.lc)

    def key(self):
        return self.l, self.r, self.q, self.lc

    def move(self):
        l, r = self.l, self.r
        if self.lc:
            x = l.pop() if l else 0
            if type(x) is int:
                r.append(x)
                self.lc = False
            elif self.q == 0:
                push(r, 'W', x[1], x[2])
            else:
                unroll(l, *x)
            return
        x = r[-1] if r else 0
        ready = self.q == 0 and l[-3:] == [0, 1, 1]
        if type(x) is tuple:
            r.pop()
            if ready and x[0] == 'T':
                del l[-3:]
                push(l, 'V', x[1], x[2])
                l += [0, 1, 1]
            else:
                unroll(r, *x)
            return
        if x == 0 and r[-3:] == [0, 1, 0] and len(r) > 3 and type(r[-4]) is tuple and r[-4][0] == 'W':
            _, j, n = r[-4]
            del r[-4:]
            r += [0, 1, 0]
            push(r, 'T', j, n)
            return
        token = parse(r) if ready and x == 0 else None
        if token:
            del r[token[1]:], l[-3:]
            push(l, 'V', token[0], (1, 0, 0, 0))
            l += [0, 1, 1]
            return
        if r:
            r.pop()
        if (self.q, x) not in TABLE:
            raise Stuck('halt')
        w, d, self.q = TABLE[self.q, x]
        if d == 'R':
            l.append(w)
        else:
            r.append(w)
            self.lc = True

    def shape(self):
        return ([x if type(x) is int else x[:2] for x in self.l], [x if type(x) is int else x[:2] for x in self.r],
                self.q, self.lc)

    def counts(self):
        return [x[2] for x in self.l + self.r if type(x) is tuple]

    def with_counts(self, counts):
        it = iter(counts)
        l, r = ([x if type(x) is int else x[:2] + (next(it),) for x in side] for side in (self.l, self.r))
        return State(l, r, self.q, self.lc)


def start(n):
    r = []
    for j, c in ((0, (1, 0, 0, 0)), (1, n), (0, (3, 0, 0, 0)), (2, (1, 0, 0, 0)), (0, (6, 0, 0, 0))):
        push(r, 'T', j, c)
    return State(GL[:], r)


def find_loop(old, mid, new, p, left):
    """(loop state T, J, moves a period, state after the loop) starting at the arrival `old`"""
    (m0, s0), (m1, s1), (m2, s2) = old, mid, new
    if not s0.shape() == s1.shape() == s2.shape():
        return None
    c0, c1, c2 = s0.counts(), s1.counts(), s2.counts()
    diff = [tuple(b - a for a, b in zip(m, n)) for m, n in zip(c0, c1)]
    if diff != [tuple(b - a for a, b in zip(m, n)) for m, n in zip(c1, c2)] or any(d[1] for d in diff):
        return None
    diff = [d[0] for d in diff]
    falling = [(n, -d) for n, d in zip(c0, diff) if d < 0]
    slope = min((n[1] // d for n, d in falling if n[1] % d == 0), default=0)
    first = [(n, d) for n, d in falling if n[1] <= slope * d]
    if slope == 0 or any(n[1] != slope * d for n, d in first):
        return None
    for rest in range(12):
        times = min((n[0] - rest) // d for n, d in first)
        if left[1] == slope * p:
            times = min(times, left[0] // p)
        if times < 1:
            return None
        t = [n[:2] + (d, 0) if d >= 0 else (n[0] + d * times, n[1] + d * slope, 0, -d) for n, d in zip(c0, diff)]
        s = s0.with_counts([(n[0] + n[3],) + n[1:] for n in t])
        try:
            for _ in range(m1 - m0):
                s.move()
        except Stuck:
            continue
        if s.key() == s0.with_counts([(n[0] + n[2],) + n[1:] for n in t]).key():
            after = s0.with_counts([(n[0] + n[2] * times, n[1] + n[2] * slope, 0, 0) for n in t])
            return s0.with_counts(t), (times, slope), m1 - m0, after
    return None


def search(s, arrivals):
    """commands and final state for the run from s up to the given number (a + b i) of arrivals at the left end"""
    commands, history, moves, done, away, seen = [], [], 0, 0, True, (0, 0)
    while seen != arrivals:
        while True:
            s.move()
            moves += 1
            blocks = any(type(x) is tuple for x in s.l[-15:])
            if len(s.l) < 6 and not blocks:
                if away:
                    away = False
                    break
            elif not away and (blocks or len(s.l) > 14):
                away = True
        seen = (seen[0] + 1, seen[1])
        history = history[-16:] + [(moves, s.copy())]
        for p in range(1, 7):
            if len(history) <= 2 * p or not arrivals[1]:
                continue
            begin = (seen[0] - 2 * p, seen[1])
            loop = find_loop(*history[-1 - 2 * p::p], p, (arrivals[0] - begin[0], arrivals[1] - begin[1]))
            if loop:
                t, times, period, s = loop
                commands += [('run', history[-1 - 2 * p][0] - done), ('loop', t, times, period)]
                seen = (begin[0] + p * times[0], begin[1] + p * times[1])
                history, done = [], moves
                break
    return commands + ([('run', moves - done)] if moves > done else []), s


def lin(n):
    return '⟨%d, %d, %d, %d⟩' % n


def lean_side(side):
    """nearest first, plain blocks of one token as `t j`"""
    out, line = [], '    '
    for i, x in enumerate(reversed(side)):
        if type(x) is int:
            w = 'I' if x else 'O'
        elif x[2] == (1, 0, 0, 0) and x[0] == 'W':
            w = f't {x[1]}'
        else:
            w = f'.b .{x[0]} {x[1]} {lin(x[2])}'
        w += ', ' if i + 1 < len(side) else ']'
        if len(line) + len(w) > 114:
            out.append(line.rstrip())
            line = '    '
        line += w
    return '[' + '\n'.join(out + [line]).lstrip()


def lean_commands(commands):
    out = []
    for c in commands:
        if c[0] == 'run':
            out.append(f'.run {c[1]}')
        else:
            _, t, times, period = c
            marks = (', '.join(f'({i}, {lin(x[2])})' for i, x in enumerate(reversed(side))
                               if type(x) is tuple and x[2][2:] != (0, 0)) for side in (t.l, t.r))
            out.append('.loop [%s] [%s] %s %d' % (*marks, lin(times + (0, 0)), period))
    return '[' + ', '.join(out) + ']'


def generic(s, n):
    """the state with the one count n replaced by the variable i"""
    assert s.counts().count(n) == 1
    return s.with_counts([(0, 1, 0, 0) if m == n else m for m in s.counts()])


def lean_state(name, doc, s):
    return (f'/-- {doc} -/\ndef {name}S : SCfg :=\n  ⟨{str(s.lc).lower()},\n   {lean_side(s.l)},\n   {lean_side(s.r)},\n'
            f"   .{'ABCDEF'[s.q]}⟩\n\n/-- The configuration `{name}S` stands for at `i = n`. -/\n"
            f'def {name} (n : Nat) : Config := {name}S.den (at_ n)\n')


def job(a):
    s, arrivals = a
    return search(s, arrivals)


# arrivals at the left end from X(0, M, b) to the ends of the two rounds, and the first b of the symbolic runs
ROUND1, ROUND2 = (lambda b: 6 * b + 95), (lambda b: 36 * b + 388)
B1, B2 = 133, 142


def main():
    jobs1 = [(start((B1 + r, 3, 0, 0)), (ROUND1(B1 + r), 18)) for r in range(3)]
    with ProcessPoolExecutor() as pool:
        first = list(pool.map(job, jobs1))
        f = generic(first[0][1], (5 * B1 - 175, 15, 0, 0))
        for r, (_, s) in enumerate(first):
            assert s.key() == at(f, (5 * (B1 + r) - 175, 15, 0, 0)).key()
        jobs2 = [(at(f, (5 * (B2 + r) - 175, 15, 0, 0)), (ROUND2(B2 + r) - ROUND1(B2 + r), 90)) for r in range(3)]
        second = list(pool.map(job, jobs2))
    g = generic(second[0][1], (25 * B2 - 988, 75, 0, 0))
    for r, (_, s) in enumerate(second):
        assert s.key() == at(g, (25 * (B2 + r) - 988, 75, 0, 0)).key()
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')
    with open(os.path.join(here, 'Rounds.lean'), 'w') as out:
        out.write(fill(ROUNDS, first, F=lean_state('F', 'The end of the first round; the count `i` is that of its last long block of `t_5`.', f),
                       G=lean_state('G', 'The end of the second round.', g)))
    with open(os.path.join(here, 'RoundsBig.lean'), 'w') as out:
        out.write(fill(BIG, second))
    for name, found in (('first', first), ('second', second)):
        for c, _ in found:
            print(name, 'round:', [x[1:] if x[0] == 'run' else x[2:] for x in c])


def at(s, n):
    return s.with_counts([n if m == (0, 1, 0, 0) else m for m in s.counts()])


def fill(text, found, **parts):
    for r, (c, _) in enumerate(found):
        parts[f'C{r}'] = lean_commands(c)
    for k, v in parts.items():
        text = text.replace(f'@{k}@', v)
    return text


ROUNDS = '''import Family
import Sym

/-!
# The first round of the family `X 0 mid b`

Generated by `py/rounds_lean.py`; do not edit by hand.  `X 0 mid b` is `gl A> t_2^6 t_8 t_2^3 t_5^b t_2`; this machine
halts from blank tape if and only if it halts at `b = 66`, 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB if and only if it
halts at `b = 41`.

`first_round_large`: for every `b ≥ 133` the run reaches `F (5b - 175)`, one fixed tape with a block of `5b - 175` tokens.
The runs are evaluated by `check` with `b = 133 + r + 3i` for a symbolic `i`; the two loops in each are regimes of the
ends whose lengths grow with `b`.  The evaluations use compiled code (`native_decide`).  All `b ≥ 36`, and the second
round, are in `RoundsBig.lean` (`check_big.sh`).
-/

namespace H124153

open TM

local notation "I" => Item.c true
local notation "O" => Item.c false

/-- One token `t_(3j+2)` as it reads after a sweep to the left. -/
abbrev t (j : Nat) : Item := .b .W j ⟨1, 0, 0, 0⟩

@F@
@G@
theorem F_sub (i : Nat) (n : Lin) : (FS.sub n vx vy).den (at_ i) = F (n.ev (at_ i)) := by
  rw [SCfg.den_sub]; simp [F, at_, Lin.ev, vx, vy]

theorem G_sub (i : Nat) (n : Lin) : (GS.sub n vx vy).den (at_ i) = G (n.ev (at_ i)) := by
  rw [SCfg.den_sub]; simp [G, at_, Lin.ev, vx, vy]

theorem round1_0 : check (start ⟨133, 3, 0, 0⟩)
    @C0@
    = some (FS.sub ⟨490, 15, 0, 0⟩ vx vy) := by native_decide

theorem round1_1 : check (start ⟨134, 3, 0, 0⟩)
    @C1@
    = some (FS.sub ⟨495, 15, 0, 0⟩ vx vy) := by native_decide

theorem round1_2 : check (start ⟨135, 3, 0, 0⟩)
    @C2@
    = some (FS.sub ⟨500, 15, 0, 0⟩ vx vy) := by native_decide

theorem first_round_large (b : Nat) (hb : 133 ≤ b) : Reach (X 0 mid b) (F (5 * b - 175)) := by
  have key : ∀ (cs : List Cmd) (r i : Nat), check (start ⟨133 + r, 3, 0, 0⟩) cs = some (FS.sub ⟨490 + 5 * r, 15, 0, 0⟩ vx vy) →
      Reach (X 0 mid (133 + r + 3 * i)) (F (490 + 5 * r + 15 * i)) := by
    intro cs r i h
    have := check_sound i _ _ _ h
    rw [start_den, F_sub] at this
    simpa [Lin.ev, at_] using this
  have h3 : (b - 133) % 3 = 0 ∨ (b - 133) % 3 = 1 ∨ (b - 133) % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have := key _ 0 ((b - 133) / 3) round1_0
    rw [show 133 + 0 + 3 * ((b - 133) / 3) = b by omega,
      show 490 + 5 * 0 + 15 * ((b - 133) / 3) = 5 * b - 175 by omega] at this
    exact this
  · have := key _ 1 ((b - 133) / 3) round1_1
    rw [show 133 + 1 + 3 * ((b - 133) / 3) = b by omega,
      show 490 + 5 * 1 + 15 * ((b - 133) / 3) = 5 * b - 175 by omega] at this
    exact this
  · have := key _ 2 ((b - 133) / 3) round1_2
    rw [show 133 + 2 + 3 * ((b - 133) / 3) = b by omega,
      show 490 + 5 * 2 + 15 * ((b - 133) / 3) = 5 * b - 175 by omega] at this
    exact this

/-- Move until the state is `t`, at most so many times. -/
def until_ (t : SCfg) : Nat → SCfg → Bool
  | 0, _ => false
  | n + 1, s =>
    if s.lc = t.lc && s.q = t.q && s.l == t.l && s.r == t.r then true else
    match move s with
    | none => false
    | some s' => until_ t n s'

theorem until_sound (e : Env) (t : SCfg) : ∀ (n : Nat) (s : SCfg), until_ t n s = true → Reach (s.den e) (t.den e) := by
  intro n
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    simp only [until_] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      obtain ⟨a, b, c, d⟩ := s
      obtain ⟨a', b', c', d'⟩ := t
      simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      exact Reach.refl _
    · split at h
      · cases h
      · rename_i s' hs
        exact (move_sound e hs).trans (ih _ h)

/-- The first round for one value of `b`. -/
def small1 (b : Nat) : Bool := until_ (FS.sub (.k (5 * b - 175)) vx vy) 2000000 (start (.k b))

theorem small1_sound {b : Nat} (h : small1 b = true) : Reach (X 0 mid b) (F (5 * b - 175)) := by
  have := until_sound (at_ 0) _ _ _ h
  rwa [start_den, F_sub, Lin.ev_k, Lin.ev_k] at this

theorem small1_41 : small1 41 = true := by native_decide

theorem small1_66 : small1 66 = true := by native_decide

/-- This machine halts from blank tape if and only if `F 155` halts. -/
theorem halts_iff_F_A : HaltsFromBlank ↔ Halts trans (F 155) :=
  halts_iff_steady_exit.trans (small1_sound small1_66).halts_iff

/-- The table from state B halts if and only if `F 30` halts. -/
theorem halts_iff_F_B : Halts trans (blankCfg .B) ↔ Halts trans (F 30) :=
  halts_iff_B.trans (small1_sound small1_41).halts_iff

end H124153
'''

BIG = '''import Rounds

/-!
# Two rounds of the family `X 0 mid b`, for every `b ≥ 41`

Generated by `py/rounds_lean.py`; do not edit by hand.

* `first_round`: for every `b ≥ 36`, `X 0 mid b` reaches `F (5b - 175)`.
* `second_round`: for every `b ≥ 41`, `X 0 mid b` reaches `G (25b - 988)`.

Large `b` are done at once with a symbolic count, by residues modulo 3; the smaller ones one by one.  The evaluations
use compiled code (`native_decide`); `check_big.sh` runs them with the simulator compiled.
-/

namespace H124153

open TM

theorem small1_all : (List.range 97).all (fun k => small1 (36 + k)) = true := by native_decide

/-- **The first round**: `X 0 mid b` reaches `F (5b - 175)` for every `b ≥ 36`. -/
theorem first_round (b : Nat) (hb : 36 ≤ b) : Reach (X 0 mid b) (F (5 * b - 175)) := by
  by_cases h : 133 ≤ b
  · exact first_round_large b h
  · have := List.all_eq_true.mp small1_all (b - 36) (List.mem_range.mpr (by omega))
    rw [show 36 + (b - 36) = b by omega] at this
    exact small1_sound this

theorem round2_0 : check (FS.sub ⟨535, 15, 0, 0⟩ vx vy)
    @C0@
    = some (GS.sub ⟨2562, 75, 0, 0⟩ vx vy) := by native_decide

theorem round2_1 : check (FS.sub ⟨540, 15, 0, 0⟩ vx vy)
    @C1@
    = some (GS.sub ⟨2587, 75, 0, 0⟩ vx vy) := by native_decide

theorem round2_2 : check (FS.sub ⟨545, 15, 0, 0⟩ vx vy)
    @C2@
    = some (GS.sub ⟨2612, 75, 0, 0⟩ vx vy) := by native_decide

theorem second_round_large (b : Nat) (hb : 142 ≤ b) : Reach (F (5 * b - 175)) (G (25 * b - 988)) := by
  have key : ∀ (cs : List Cmd) (r i : Nat), check (FS.sub ⟨535 + 5 * r, 15, 0, 0⟩ vx vy) cs
      = some (GS.sub ⟨2562 + 25 * r, 75, 0, 0⟩ vx vy) → Reach (F (535 + 5 * r + 15 * i)) (G (2562 + 25 * r + 75 * i)) := by
    intro cs r i h
    have := check_sound i _ _ _ h
    rw [F_sub, G_sub] at this
    simpa [Lin.ev, at_] using this
  have h3 : (b - 142) % 3 = 0 ∨ (b - 142) % 3 = 1 ∨ (b - 142) % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have := key _ 0 ((b - 142) / 3) round2_0
    rw [show 535 + 5 * 0 + 15 * ((b - 142) / 3) = 5 * b - 175 by omega,
      show 2562 + 25 * 0 + 75 * ((b - 142) / 3) = 25 * b - 988 by omega] at this
    exact this
  · have := key _ 1 ((b - 142) / 3) round2_1
    rw [show 535 + 5 * 1 + 15 * ((b - 142) / 3) = 5 * b - 175 by omega,
      show 2562 + 25 * 1 + 75 * ((b - 142) / 3) = 25 * b - 988 by omega] at this
    exact this
  · have := key _ 2 ((b - 142) / 3) round2_2
    rw [show 535 + 5 * 2 + 15 * ((b - 142) / 3) = 5 * b - 175 by omega,
      show 2562 + 25 * 2 + 75 * ((b - 142) / 3) = 25 * b - 988 by omega] at this
    exact this

/-- The second round for one value of `b`. -/
def small2 (b : Nat) : Bool :=
  until_ (GS.sub (.k (25 * b - 988)) vx vy) 40000000 (FS.sub (.k (5 * b - 175)) vx vy)

theorem small2_sound {b : Nat} (h : small2 b = true) : Reach (F (5 * b - 175)) (G (25 * b - 988)) := by
  have := until_sound (at_ 0) _ _ _ h
  rwa [F_sub, G_sub, Lin.ev_k, Lin.ev_k] at this

theorem small2_all : (List.range 101).all (fun k => small2 (41 + k)) = true := by native_decide

/-- **The second round**: `X 0 mid b` reaches `G (25b - 988)` for every `b ≥ 41`. -/
theorem second_round (b : Nat) (hb : 41 ≤ b) : Reach (X 0 mid b) (G (25 * b - 988)) := by
  refine (first_round b (by omega)).trans ?_
  by_cases h : 142 ≤ b
  · exact second_round_large b h
  · have := List.all_eq_true.mp small2_all (b - 41) (List.mem_range.mpr (by omega))
    rw [show 41 + (b - 41) = b by omega] at this
    exact small2_sound this

/-- For every `b ≥ 41` the halting question of `X 0 mid b` is that of `G (25b - 988)`. -/
theorem halts_iff_G (b : Nat) (hb : 41 ≤ b) : Halts trans (X 0 mid b) ↔ Halts trans (G (25 * b - 988)) :=
  (second_round b hb).halts_iff

/-- This machine halts from blank tape if and only if `G 662` halts. -/
theorem halts_iff_G_A : HaltsFromBlank ↔ Halts trans (G 662) :=
  halts_iff_steady_exit.trans (halts_iff_G 66 (by omega))

end H124153

/-- 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB halts from blank tape if and only if `G 37` halts. -/
theorem H107251.halts_iff_G : H107251.HaltsFromBlank ↔ TM.Halts H124153.trans (H124153.G 37) :=
  H107251.halts_iff_family.trans (H124153.halts_iff_G 41 (by omega))
'''

if __name__ == '__main__':
    main()
