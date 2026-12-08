"""Generate lean/Engine.lean for 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- (usage: python3 py/engine.py > lean/Engine.lean).

The counting phase between two overflows: the engine, three cells with C on the first, makes calls to its left (into
a cell `1` in front of the chain of Chain.lean) and to its right (into a base-3 counter with x2 blocks).  Every
segment between two calls is an `rfl` run; the calls come from the hypotheses.  The generator also checks that no
segment it emits contains a P2 window (C reading 0 with two known 1s on its right)."""
M = "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"
T = {}
for i, part in enumerate(M.split('_')):
    for b in (0, 1):
        tr = part[3 * b:3 * b + 3]
        T[("ABCDEF"[i], b)] = None if tr == '---' else (int(tr[0]), 1 if tr[1] == 'R' else -1, tr[2])


def term(cells, tail):
    t = tail
    for b in reversed(cells):
        t = "cons %s (%s)" % ('true' if b else 'false', t)
    return t


class Gen:
    def __init__(self):
        self.n = 0
        self.out = []
        self.p2 = 0

    def fresh(self, p='h'):
        self.n += 1
        return '%s%d' % (p, self.n)

    def emit(self, ind, s):
        self.out.append('  ' * ind + s)

    def finish(self, ind, name, k, start, end, acc):
        self.emit(ind, "have %s : steps %d %s = some %s := rfl" % (name, k, start, end))
        ch = acc + [name]
        t = ch[0]
        for c in ch[1:]:
            t = "sx (%s) %s" % (t, c)
        self.emit(ind, "exact ⟨_, %s⟩" % t)

    def run(self, ind, lk, lv, rk, rv, s, script, acc, goal, start=None):
        """Simulate from <lk ++ lv | rk ++ rv, s> (head on rk[0]).
        script: pending calls, each ('L', 'Q2'|'Q0', hyp, newname) or ('R', hyp, newname), consumed in order.
        goal: ('cfg', lk, lv, rk, rv, s): stop there (after >= 1 step); or ('exitL', rk_expected, rv, s): the head
        steps left off the known cells with no call pending (the end of a right call)."""
        lk, rk = list(lk), list(rk)
        if start is None:
            start = "⟨%s, %s, .%s⟩" % (term(lk, lv), term(rk, rv), s)
        k = 0
        while True:
            if goal[0] == 'cfg' and (k > 0 or acc) and (lk, lv, rk, rv, s) == tuple(goal[1:]):
                if script:
                    raise Exception('unused calls %s' % script)
                if k > 0:
                    self.finish(ind, self.fresh(), k, start, "⟨%s, %s, .%s⟩" % (term(lk, lv), term(rk, rv), s), acc)
                else:
                    t = acc[0]
                    for c in acc[1:]:
                        t = "sx (%s) %s" % (t, c)
                    self.emit(ind, "exact ⟨_, %s⟩" % t)
                return
            if not rk and goal[0] == 'exitR':
                if script:
                    raise Exception('unused calls %s' % script)
                _, lke, lve, se = goal
                if (lk, lv, s) != (lke, lve, se):
                    raise Exception('exitR mismatch %s %s %s vs %s' % (lk, lv, s, goal))
                end = "⟨%s, %s, .%s⟩" % (term(lk, lv), rv, s)
                if k > 0:
                    self.finish(ind, self.fresh(), k, start, end, acc)
                else:
                    t = acc[0]
                    for c in acc[1:]:
                        t = "sx (%s) %s" % (t, c)
                    self.emit(ind, "exact ⟨_, %s⟩" % t)
                return
            if not rk:   # head on rv 0: a right call
                name = self.fresh()
                Lt = term(lk, lv)
                self.emit(ind, "have %s : steps %d %s = some ⟨%s, %s, .%s⟩ := rfl" % (name, k, start, Lt, rv, s))
                if not script or script[0][0] != 'R' or s != 'C':
                    raise Exception('unexpected right call %s %s' % (s, script[:1]))
                hyp, new = script[0][1], script[0][2]
                a = self.fresh('a')
                self.emit(ind, "rcases %s with %s | %s" % (hyp, a, a))
                for ret in 'AD':
                    self.emit(ind, "· -- the right call returns %s" % ret)
                    c, n = self.fresh('c'), self.fresh('n')
                    self.emit(ind + 1, "obtain ⟨%s, %s⟩ := %s (%s)" % (n, c, a, Lt))
                    nstart = "⟨tail (%s), cons ((%s) 0) (%s), .%s⟩" % (Lt, Lt, new, ret)
                    self.run(ind + 1, lk[1:], lv, [lk[0]], new, ret, script[1:], acc + [name, c], goal, nstart)
                return
            c0 = rk[0]
            if s == 'C' and c0 == 0 and len(rk) >= 3 and rk[1] == 1 and rk[2] == 1:
                self.p2 += 1
            tr = T[(s, c0)]
            if tr is None:
                raise Exception('halt')
            w, d, ns = tr
            k += 1
            if d == 1:
                lk, rk, s = [w] + lk, rk[1:], ns
                continue
            if lk:
                lk, rk, s = lk[1:], [lk[0], w] + rk[1:], ns
                continue
            R = term([w] + rk[1:], rv)
            if not script:
                if goal[0] != 'exitL':
                    raise Exception('unexpected exit left')
                _, rke, rve, se = goal
                if ([w] + rk[1:], rv, ns) != (rke, rve, se):
                    raise Exception('exit mismatch %s %s %s vs %s' % ([w] + rk[1:], rv, ns, goal))
                self.finish(ind, self.fresh(), k, start, "⟨tail %s, cons (%s 0) (%s), .%s⟩" % (lv, lv, R, ns), acc)
                return
            # a left call into lv in state ns
            name = self.fresh()
            self.emit(ind, "have %s : steps %d %s = some ⟨tail %s, cons (%s 0) (%s), .%s⟩ := rfl" % (name, k, start, lv, lv, R, ns))
            kind, proto, hyp, new = script[0]
            if kind != 'L':
                raise Exception('unexpected left call %s' % ns)
            if proto == 'Q2':
                part = {'A': '.1', 'D': '.2'}[ns]
                c, n = self.fresh('c'), self.fresh('n')
                self.emit(ind, "obtain ⟨%s, %s⟩ := %s%s (%s)" % (n, c, hyp, part, R))
                self.run(ind, [], new, [w] + rk[1:], rv, 'C', script[1:], acc + [name, c], goal, "⟨%s, %s, .C⟩" % (new, R))
                return
            if proto == 'Q0':   # phase 0: D-call returning B (unchanged)
                if ns != 'D':
                    raise Exception('Q0 expects a D-call first, got %s' % ns)
                c, n = self.fresh('c'), self.fresh('n')
                self.emit(ind, "obtain ⟨%s, %s⟩ := %s.1 (%s)" % (n, c, hyp, R))
                self.run(ind, [], lv, [w] + rk[1:], rv, 'B', [('L', 'Q0c', hyp, new)] + script[1:], acc + [name, c], goal,
                         "⟨%s, %s, .B⟩" % (lv, R))
                return
            if proto == 'Q0c':  # the C-call: returns E, or B followed by a second C-call returning E
                if ns != 'C':
                    raise Exception('Q0 expects a C-call, got %s' % ns)
                a, b, Lm = self.fresh('a'), self.fresh('b'), self.fresh('Lm')
                self.emit(ind, "rcases %s.2 with %s | ⟨%s, %s, %s⟩" % (hyp, a, Lm, a, b))
                self.emit(ind, "· -- the C-call returns E")
                c, n = self.fresh('c'), self.fresh('n')
                self.emit(ind + 1, "obtain ⟨%s, %s⟩ := %s (%s)" % (n, c, a, R))
                self.run(ind + 1, [], new, [w] + rk[1:], rv, 'E', script[1:], acc + [name, c], goal, "⟨%s, %s, .E⟩" % (new, R))
                self.emit(ind, "· -- the C-call returns B, then a second C-call returns E")
                c, n = self.fresh('c'), self.fresh('n')
                self.emit(ind + 1, "obtain ⟨%s, %s⟩ := %s (%s)" % (n, c, a, R))
                self.run(ind + 1, [], Lm, [w] + rk[1:], rv, 'B', [('L', 'Q0b', b, new)] + script[1:], acc + [name, c], goal,
                         "⟨%s, %s, .B⟩" % (Lm, R))
                return
            if proto == 'Q0b':
                if ns != 'C':
                    raise Exception('Q0 second call %s' % ns)
                c, n = self.fresh('c'), self.fresh('n')
                self.emit(ind, "obtain ⟨%s, %s⟩ := %s (%s)" % (n, c, hyp, R))
                self.run(ind, [], new, [w] + rk[1:], rv, 'E', script[1:], acc + [name, c], goal, "⟨%s, %s, .E⟩" % (new, R))
                return
            raise Exception(proto)


HEAD = '''import Machine
import ChainRules
import Chain

/-! # 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: the counting engine (generated by `py/engine.py`; do not edit)

Between two overflows the tape is, left to right,

    chain of Chain.lean  |  1  |  e0 e1 e2  |  right counter

with the head on `e0` in state C (the *engine*).  The engine word `e0 e1 e2` runs through the cycle

    0 1 0  ->  1 1 0  ->  0 0 0  ->  1 0 0  ->  0 1 0

with one call to its left in the first, third and fourth step and one call to its right in the fourth.  Its left
is the cell `1` in front of the chain: an A- or D-call into it makes one Q0 call into the chain and returns C
(`one_q2`), so the engine adds 3 to the chain per cycle.  Its right is a counter, nearest the engine first:
base-3 digits `0 1 0` = 0, `1 1 0` = 1, `1 0 0` = 2, x2 blocks `1 0 1 0`, and the end `1` (then blank).  They answer
*right calls*: the head steps onto the region's first cell in state C and comes back, onto the cell left of it, in A
or D (`RQ`).  A digit adds one and makes one call on its right when it wraps (`r_t2`), a block makes two calls on its
right for each it gets (`r_x`), the end turns into the digit 0 followed by a new end (`r_end`).  So per cycle the
right counter gets 1, and the right side never refuses a call: only the chain on the left can overflow.
-/

namespace H122751

open TM

/-- A call into the tape `R` on the right: the head steps onto `R`'s first cell in state `s` and comes back out,
onto the last cell left of it, in state `s'`, with `R` rewritten to `R'`; it never looks at the left side `L`. -/
def RCall (R : Tape) (s : St) (R' : Tape) (s' : St) : Prop :=
  ∀ L, ∃ n, steps n ⟨L, R, s⟩ = some ⟨tail L, cons (L 0) R', s'⟩

/-- The right counter's protocol: a C-call, answered in A or D ("add one"). -/
def RQ (R R' : Tape) : Prop := RCall R .C R' .A ∨ RCall R .C R' .D

/-- `c` reaches `c'`. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem reach_trans {a b c : Config} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨n1, e1⟩ := h1
  obtain ⟨n2, e2⟩ := h2
  exact ⟨n2 + n1, sx e1 e2⟩

/-- the digit 0, `0 1 0` (nearest the engine first) -/
def wt0 (R : Tape) : Tape := cons false (cons true (cons false R))
/-- the digit 1, `1 1 0` -/
def wt1 (R : Tape) : Tape := cons true (cons true (cons false R))
/-- the digit 2, `1 0 0` -/
def wt2 (R : Tape) : Tape := cons true (cons false (cons false R))
/-- the x2 block `1 0 1 0` -/
def wx (R : Tape) : Tape := cons true (cons false (cons true (cons false R)))
/-- the right end `1` -/
def wend (R : Tape) : Tape := cons true R
/-- the engine words (cells `e0 e1 e2`) -/
def e010 (R : Tape) : Tape := cons false (cons true (cons false R))
def e110 (R : Tape) : Tape := cons true (cons true (cons false R))
def e000 (R : Tape) : Tape := cons false (cons false (cons false R))
def e100 (R : Tape) : Tape := cons true (cons false (cons false R))
'''


def main():
    g = Gen()
    E = g.emit
    g.out.append(HEAD)

    def rule(name, doc, hyps, concl, word, script, goal, extra=None):
        E(0, '/-- %s -/' % doc)
        E(0, 'theorem %s %s :' % (name, hyps))
        E(2, '%s := by' % concl)
        if extra:
            for x in extra:
                E(1, x)
        g.run(1, [], 'L', word, 'R', 'C', script, [], goal)
        E(0, '')

    # right rules: RCall (word R) C (word' R') s'
    for name, doc, word, outw, ret in [('r_t0', 'the digit 0 becomes 1 and answers A', [0, 1, 0], 'wt1 R', 'A'),
                                       ('r_t1', 'the digit 1 becomes 2 and answers A', [1, 1, 0], 'wt2 R', 'A')]:
        E(0, '/-- %s -/' % doc)
        E(0, 'theorem %s (R : Tape) : RCall (%s) .C (%s) .%s := by' % (name, 'wt0 R' if word == [0, 1, 0] else 'wt1 R', outw, ret))
        E(1, 'intro L')
        outc = {'wt1 R': [1, 1, 0], 'wt2 R': [1, 0, 0]}[outw]
        g.run(1, [], 'L', word, 'R', 'C', [], [], ('exitL', outc, 'R', ret))
        E(0, '')
    # r_t2: needs the right call; it answers D whatever the right says
    E(0, '/-- the digit 2 becomes 0, makes one call on its right, and answers D -/')
    E(0, "theorem r_t2 (R R' : Tape) (h : RQ R R') : RCall (wt2 R) .C (wt0 R') .D := by")
    E(1, 'intro L')
    g.run(1, [], 'L', [1, 0, 0], 'R', 'C', [('R', 'h', "R'")], [], ('exitL', [0, 1, 0], "R'", 'D'))
    E(0, '')
    E(0, '/-- the x2 block makes two calls on its right for each it gets, and answers A -/')
    E(0, "theorem r_x (R R1 R2 : Tape) (h1 : RQ R R1) (h2 : RQ R1 R2) : RCall (wx R) .C (wx R2) .A := by")
    E(1, 'intro L')
    g.run(1, [], 'L', [1, 0, 1, 0], 'R', 'C', [('R', 'h1', 'R1'), ('R', 'h2', 'R2')], [], ('exitL', [1, 0, 1, 0], 'R2', 'A'))
    E(0, '')
    # r_end: C-call into 1 then blank (we state it for 1 0 0 0 R: the end needs three blank cells after it)
    E(0, '/-- the end `1 0 0 0` becomes the digit 0 followed by the end `1`, and answers D -/')
    E(0, "theorem r_end (R : Tape) : RCall (cons true (cons false (cons false (cons false R)))) .C (wt0 (cons true R)) .D := by")
    E(1, 'intro L')
    g.run(1, [], 'L', [1, 0, 0, 0], 'R', 'C', [], [], ('exitL', [0, 1, 0, 1], 'R', 'D'))
    E(0, '')
    # one_q2: the cell 1 in front of a Q0 region answers Q2
    E(0, "/-- the cell `1` in front of the chain: an A- or D-call makes one Q0 call into the chain and returns C -/")
    E(0, "theorem one_q2 (L L' : Tape) (h : Q0 L L') : Q2 (cons true L) (cons true L') := by")
    E(1, 'refine ⟨?_, ?_⟩')
    for st in 'AD':
        E(1, '· intro R')
        g.out.append('')
        # Call (cons true L) st (cons true L') C : start ⟨tail (cons true L), cons ((cons true L) 0) R, st⟩
        g.run(2, [], 'L', [1], 'R', st, [('L', 'Q0', 'h', "L'")], [], ('cfg', [1], "L'", [], 'R', 'C'),
              "⟨tail (cons true L), cons ((cons true L) 0) R, .%s⟩" % st)
    E(0, '')
    # P followed by the cell 1 (left behind by a transient): the first call passes two Q0 calls and leaves a d2
    # digit 0 and the cell 1
    E(0, "/-- `P` followed by the cell `1` (seen deep in the chain after some overflows): the first Q2 call makes two Q0")
    E(0, "calls into the chain beyond and leaves the d2 digit 0 followed by the cell `1` (which then answers Q2 by one Q0")
    E(0, "call, `one_q2`): together a binary digit, see the README. -/")
    E(0, "theorem r_p1 (L L1 L2 : Tape) (h1 : Q0 L L1) (h2 : Q0 L1 L2) : Q2 (wp (cons true L)) (wd2f (cons true L2)) := by")
    E(1, 'refine ⟨?_, ?_⟩')
    for st in 'AD':
        E(1, '· intro R')
        g.run(2, [0, 1, 1, 1], 'L', [1], 'R', st, [('L', 'Q0', 'h1', 'L1'), ('L', 'Q0', 'h2', 'L2')], [],
              ('exitR', [1, 0, 0, 0, 1], 'L2', 'C'),
              "⟨tail (wp (cons true L)), cons ((wp (cons true L)) 0) R, .%s⟩" % st)
    E(0, '')
    # engine steps
    E(0, "/-- engine `0 1 0` → `1 1 0`: one call to the left -/")
    E(0, "theorem eng_010 (L L' R : Tape) (h : Q2 L L') : Reach ⟨L, e010 R, .C⟩ ⟨L', e110 R, .C⟩ := by")
    g.run(1, [], 'L', [0, 1, 0], 'R', 'C', [('L', 'Q2', 'h', "L'")], [], ('cfg', [], "L'", [1, 1, 0], 'R', 'C'))
    E(0, '')
    E(0, "/-- engine `1 1 0` → `0 0 0`: no call -/")
    E(0, "theorem eng_110 (L R : Tape) : Reach ⟨L, e110 R, .C⟩ ⟨L, e000 R, .C⟩ := by")
    g.run(1, [], 'L', [1, 1, 0], 'R', 'C', [], [], ('cfg', [], "L", [0, 0, 0], 'R', 'C'))
    E(0, '')
    E(0, "/-- engine `0 0 0` → `1 0 0`: one call to the left -/")
    E(0, "theorem eng_000 (L L' R : Tape) (h : Q2 L L') : Reach ⟨L, e000 R, .C⟩ ⟨L', e100 R, .C⟩ := by")
    g.run(1, [], 'L', [0, 0, 0], 'R', 'C', [('L', 'Q2', 'h', "L'")], [], ('cfg', [], "L'", [1, 0, 0], 'R', 'C'))
    E(0, '')
    E(0, "/-- engine `1 0 0` → `0 1 0`: one call to the right, then one to the left -/")
    E(0, "theorem eng_100 (L L' R R' : Tape) (hr : RQ R R') (h : Q2 L L') : Reach ⟨L, e100 R, .C⟩ ⟨L', e010 R', .C⟩ := by")
    g.run(1, [], 'L', [1, 0, 0], 'R', 'C', [('R', 'hr', "R'"), ('L', 'Q2', 'h', "L'")], [], ('cfg', [], "L'", [0, 1, 0], "R'", 'C'))
    E(0, '')
    assert g.p2 == 0, 'P2 window in a segment'
    print('\n'.join(g.out))
    print(TAIL)


TAIL = r'''
/-! ## Composing the rules: the counting phase -/

theorem one_q2_n : ∀ (n : Nat) (L L' : Tape), Pn Q0 n L L' → Pn Q2 n (cons true L) (cons true L') := by
  intro n
  induction n with
  | zero => intro L L' h; have h' : L = L' := h; subst h'; rfl
  | succ n ih =>
    intro L L' h
    obtain ⟨L1, h1, h2⟩ := h
    exact ⟨cons true L1, one_q2 L L1 h1, ih L1 L' h2⟩

/-- One engine cycle: three calls to the left, one to the right. -/
theorem cycle (L L1 L2 L3 R R' : Tape) (h1 : Q2 L L1) (h2 : Q2 L1 L2) (h3 : Q2 L2 L3) (hr : RQ R R') :
    Reach ⟨L, e010 R, .C⟩ ⟨L3, e010 R', .C⟩ :=
  reach_trans (eng_010 L L1 R h1) (reach_trans (eng_110 L1 R)
    (reach_trans (eng_000 L1 L2 R h2) (eng_100 L2 L3 R R' hr h3)))

/-- `n` engine cycles: `3 n` calls to the left, `n` to the right. -/
theorem cycles : ∀ (n : Nat) (L L' R R' : Tape), Pn Q2 (3 * n) L L' → Pn RQ n R R' →
    Reach ⟨L, e010 R, .C⟩ ⟨L', e010 R', .C⟩ := by
  intro n
  induction n with
  | zero =>
    intro L L' R R' hl hr
    have e1 : L = L' := hl
    have e2 : R = R' := hr
    subst e1; subst e2; exact ⟨0, rfl⟩
  | succ n ih =>
    intro L L' R R' hl hr
    rw [show 3 * (n + 1) = 3 + 3 * n by omega] at hl
    obtain ⟨L3, h3, hrest⟩ := pn_add 3 (3 * n) L L' hl
    obtain ⟨L1, L2, a1, a2, a3⟩ := pn3 h3
    obtain ⟨R1, b1, brest⟩ := hr
    exact reach_trans (cycle L L1 L2 L3 R R1 a1 a2 a3 b1) (ih L3 L' R1 R' hrest brest)

/-! ## The right counter as a list of regions -/

/-- The right regions, nearest the engine first: base-3 digits and x2 blocks. -/
inductive RReg where
  | t (d : Nat)
  | x
  deriving DecidableEq

/-- Calls a region makes on its right when it gets `n`. -/
def RReg.carry : RReg → Nat → Nat
  | .t d, n => (d + n) / 3
  | .x, n => 2 * n

/-- The region after `n` calls. -/
def RReg.upd : RReg → Nat → RReg
  | .t d, n => .t ((d + n) % 3)
  | .x, _ => .x

def digw : Nat → Tape → Tape
  | 0, R => wt0 R
  | 1, R => wt1 R
  | _, R => wt2 R

def RReg.enc : RReg → Tape → Tape
  | .t d, R => digw d R
  | .x, R => wx R

/-- Every digit is 0, 1 or 2. -/
def RReg.ok : RReg → Prop
  | .t d => d < 3
  | .x => True

def rencs : List RReg → Tape → Tape
  | [], R => R
  | r :: rs, R => r.enc (rencs rs R)

/-- `n` in bijective base 3 (digits `t 0`, `t 1`, `t 2` for 1, 2, 3), least significant first: the digits that
`n` calls write into the right end. -/
def bij3 (n : Nat) : List RReg :=
  if h : n = 0 then [] else .t ((n - 1) % 3) :: bij3 ((n - 1) / 3)
termination_by n
decreasing_by omega

/-- The right counter after `n` calls (the carry off its far end grows it into the blank). -/
def radd : List RReg → Nat → List RReg
  | [], n => bij3 n
  | r :: rs, n => r.upd n :: radd rs (r.carry n)

/-- The right end: the cell `1`, then blank tape. -/
def rend : Tape := cons true blank

theorem cons_false_blank : cons false blank = blank := by
  funext n; cases n <;> rfl

theorem rq_of (R R' : Tape) (s : St) (h : RCall R .C R' s) (hs : s = .A ∨ s = .D) : RQ R R' := by
  rcases hs with hs | hs <;> subst hs
  · exact Or.inl h
  · exact Or.inr h

theorem r_t2q (R R' : Tape) (h : RQ R R') : RQ (wt2 R) (wt0 R') := Or.inr (r_t2 R R' h)

/-- `n` calls into a digit. -/
theorem rdigit_n : ∀ (n d : Nat) (R R' : Tape), d < 3 → Pn RQ ((d + n) / 3) R R' →
    Pn RQ n (digw d R) (digw ((d + n) % 3) R') := by
  intro n
  induction n with
  | zero =>
    intro d R R' hd h
    have h0 : (d + 0) / 3 = 0 := by omega
    rw [h0] at h
    have e : R = R' := h
    subst e
    rw [show (d + 0) % 3 = d by omega]
    rfl
  | succ n ih =>
    intro d R R' hd h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with e | e | e <;> subst e
    · rw [show (0 + (n + 1)) / 3 = (1 + n) / 3 by omega] at h
      rw [show (0 + (n + 1)) % 3 = (1 + n) % 3 by omega]
      exact ⟨digw 1 R, Or.inl (r_t0 R), ih 1 R R' (by omega) h⟩
    · rw [show (1 + (n + 1)) / 3 = (2 + n) / 3 by omega] at h
      rw [show (1 + (n + 1)) % 3 = (2 + n) % 3 by omega]
      exact ⟨digw 2 R, Or.inl (r_t1 R), ih 2 R R' (by omega) h⟩
    · rw [show (2 + (n + 1)) / 3 = (0 + n) / 3 + 1 by omega] at h
      rw [show (2 + (n + 1)) % 3 = (0 + n) % 3 by omega]
      obtain ⟨R1, h1, h2⟩ := h
      exact ⟨digw 0 R1, r_t2q R R1 h1, ih 0 R1 R' (by omega) h2⟩

/-- `n` calls into a x2 block make `2 n` calls on its right. -/
theorem rx_n : ∀ (n : Nat) (R R' : Tape), Pn RQ (2 * n) R R' → Pn RQ n (wx R) (wx R') := by
  intro n
  induction n with
  | zero => intro R R' h; have e : R = R' := h; subst e; rfl
  | succ n ih =>
    intro R R' h
    rw [show 2 * (n + 1) = 2 + 2 * n by omega] at h
    obtain ⟨R2, h2, hrest⟩ := pn_add 2 (2 * n) R R' h
    obtain ⟨R1, a1, R3, a2, e⟩ := h2
    have e' : R3 = R2 := e
    subst e'
    exact ⟨wx R3, Or.inl (r_x R R1 R3 a1 a2), ih R3 R' hrest⟩

theorem rreg_n (r : RReg) (hr : r.ok) (n : Nat) (R R' : Tape) (h : Pn RQ (r.carry n) R R') :
    Pn RQ n (r.enc R) ((r.upd n).enc R') := by
  cases r with
  | t d => exact rdigit_n n d R R' hr h
  | x => exact rx_n n R R' h

theorem rend_eq : cons true (cons false (cons false (cons false blank))) = rend := by
  simp only [rend, cons_false_blank]

/-- `n` calls into the right end write `n` in bijective base 3 in front of it. -/
theorem rend_n : ∀ (n : Nat), Pn RQ n rend (rencs (bij3 n) rend) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · rw [bij3]; rfl
    · have hb : bij3 (m + 1) = .t (m % 3) :: bij3 (m / 3) := by
        rw [bij3]; simp
      rw [hb]
      have h1 : RQ rend (wt0 rend) := by
        have := r_end blank
        rw [rend_eq] at this
        exact Or.inr this
      have hm : Pn RQ ((0 + m) / 3) rend (rencs (bij3 (m / 3)) rend) := by
        rw [show (0 + m) / 3 = m / 3 by omega]
        exact ih (m / 3) (by omega)
      have hd := rdigit_n m 0 rend (rencs (bij3 (m / 3)) rend) (by omega) hm
      rw [show (0 + m) % 3 = m % 3 by omega] at hd
      exact ⟨digw 0 rend, h1, hd⟩

/-- `n` calls into the right counter `rs` (then the end): it becomes `radd rs n`. -/
theorem rchain_n : ∀ (rs : List RReg), (∀ r ∈ rs, r.ok) → ∀ (n : Nat),
    Pn RQ n (rencs rs rend) (rencs (radd rs n) rend) := by
  intro rs
  induction rs with
  | nil => intro _ n; exact rend_n n
  | cons r rs ih =>
    intro hok n
    have h1 : r.ok := hok r (by simp)
    have h2 : ∀ r2 ∈ rs, r2.ok := fun r2 hr2 => hok r2 (by simp [hr2])
    exact rreg_n r h1 n _ _ (ih h2 (r.carry n))

/-- **The counting phase.** With the chain of Chain.lean on the left of the cell `1`, the engine at `0 1 0` and
the right counter `rr` (then its end and blank tape) on the right, `n` engine cycles add `3 n` to the chain and `n`
to the right counter, as long as the chain absorbs `3 n`. -/
theorem counting (rs rs' : List Reg) (L : Tape) (hwf : WF rs) (hty : ∀ r ∈ rs.head?, r.ty = 0) (n : Nat)
    (hab : absorb rs (3 * n) = some rs') (rr : List RReg) (hok : ∀ r ∈ rr, r.ok) :
    Reach ⟨cons true (encs rs L), e010 (rencs rr rend), .C⟩
      ⟨cons true (encs rs' L), e010 (rencs (radd rr n) rend), .C⟩ :=
  cycles n _ _ _ _ (one_q2_n (3 * n) _ _ (chain_n rs 0 hwf hty (3 * n) rs' L hab)) (rchain_n rr hok n)

end H122751
'''

if __name__ == '__main__':
    main()
