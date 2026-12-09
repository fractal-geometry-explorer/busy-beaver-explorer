"""Generate lean/ChainRules.lean for 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- (usage: python3 py/chain.py > lean/ChainRules.lean).

The tape left of a long P2 is a chain of small regions (nearest the head first):

    d0 digits (1000 = 0, 1010 = 1)  M (0110)  d1 digits (0100 / 0101)  X1 (1)  d2 digits (0001 / 0101)  X2 (101)
    d2 digits (the L3 level)  P (1101)  d0 digits of the next unit ...

The head talks to the region on its left only by *calls*: it steps left into the region in some state and later
comes back out on the right in some state, with the region rewritten.  Three call protocols, one per kind of region,
each meaning "add one":

    Q0 (d0 digits, M):          a D-call that changes nothing and returns B, then a C-call returning E, or a C-call
                                returning B followed by a second C-call returning E;
    Q1 (d1 digits, X1):         an A-call returning B, or the group A->D, D->B, C->D, A->B;
    Q2 (d2 digits, X2, P):      an A-call or a D-call returning C.

A digit region adds one and, when it wraps from 1 to 0, adds one to the region on its left; the four multiplier
regions M, X1, X2, P add three to the region on their left.  Each rule here is one region and one protocol, proved
by `rfl` runs between the calls, with the calls into the left region taken from the hypothesis.  The file ends with
the window: after a long P2 the head makes three Q0 calls into the region left of the window's `1 1 0 1`.
"""
import sys

M = "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"
T = {}
for i, part in enumerate(M.split('_')):
    for b in (0, 1):
        tr = part[3 * b:3 * b + 3]
        T[("ABCDEF"[i], b)] = None if tr == '---' else (int(tr[0]), 1 if tr[1] == 'R' else -1, tr[2])

# region words, nearest the head first
W = {'d0f': [0, 0, 0, 1], 'd0t': [0, 1, 0, 1], 'm': [0, 1, 1, 0], 'mf': [0, 0, 1, 0],
     'd1f': [0, 0, 1, 0], 'd1t': [1, 0, 1, 0], 'x1': [1], 'x1z': [0],
     'd2f': [1, 0, 0, 0], 'd2t': [1, 0, 1, 0], 'x2': [1, 0, 1], 'p': [1, 0, 1, 1]}


class SimError(Exception):
    pass


def seg(lk, rk, s, stop=None):
    """Run from left cells lk (then an abstract tape), right cells rk (then R), state s."""
    lk, rk, k = list(lk), list(rk), 0
    while True:
        if stop and k > 0 and stop(lk, rk, s):
            return ('stop', k, s, lk, rk)
        if not rk:
            return ('ret', k, s, lk, None)
        tr = T[(s, rk[0])]
        if tr is None:
            raise SimError('halt')
        w, d, ns = tr
        k += 1
        if d == 1:
            lk, rk = [w] + lk, rk[1:]
        elif not lk:
            return ('call', k, ns, None, [w] + rk[1:])
        else:
            lk, rk = lk[1:], [lk[0], w] + rk[1:]
        s = ns
        if k > 100000:
            raise SimError('long')


def term(cells, tail):
    t = tail
    for b in reversed(cells):
        t = "cons %s (%s)" % ('true' if b else 'false', t)
    return t


class Gen:
    def __init__(self):
        self.n = 0
        self.lines = []

    def fresh(self, p='h'):
        self.n += 1
        return '%s%d' % (p, self.n)

    def emit(self, ind, s):
        self.lines.append('  ' * ind + s)

    def tree(self, ind, lv, lk, rk, s, inst, acc, goal, stop=None):
        """Emit tactics proving the goal from config <lk ++ lv, rk ++ R, s>.

        inst: list of protocol instances [kind, hyp, La, Lb, phase]; goal: (lk', lv', s') of the return, or 'stop'
        with a stop predicate; acc: the names of the step facts so far, in order."""
        start = "⟨%s, %s, .%s⟩" % (term(lk, lv), term(rk, 'R'), s)
        res = seg(lk, rk, s, stop)
        kind, k, ns, lk2, rk2 = res
        name = self.fresh()
        if kind in ('ret', 'stop'):
            if kind == 'ret':
                glk, glv, gs = goal
                if lk2 != glk or lv != glv or ns != gs:
                    raise SimError('return mismatch: got %s %s %s want %s' % (lk2, lv, ns, goal))
                if inst:
                    raise SimError('unused calls %s' % inst)
                end = "⟨%s, R, .%s⟩" % (term(lk2, lv), ns)
            else:
                if inst:
                    raise SimError('unused calls %s' % inst)
                end = "⟨%s, %s, .%s⟩" % (term(lk2, lv), term(rk2, 'R'), ns)
            self.emit(ind, "have %s : steps %d %s = some %s := rfl" % (name, k, start, end))
            chain = acc + [name]
            t = chain[0]
            for c in chain[1:]:
                t = "sx (%s) %s" % (t, c)
            self.emit(ind, "exact ⟨_, %s⟩" % t)
            return
        # a call into lv in state ns, right side rk2
        end = "⟨tail %s, cons (%s 0) (%s), .%s⟩" % (lv, lv, term(rk2, 'R'), ns)
        self.emit(ind, "have %s : steps %d %s = some %s := rfl" % (name, k, start, end))
        acc = acc + [name]
        if not inst:
            raise SimError('unexpected call %s into %s' % (ns, lv))
        cur = inst[0]
        pk, hyp, La, Lb, ph = cur[:5]
        if lv != La and not (ph > 0):
            raise SimError('call into %s, expected %s' % (lv, La))
        rterm = term(rk2, 'R')

        def ret(callh, Lnew, snew, rest):
            c = self.fresh('c')
            n = self.fresh('n')
            self.emit(ind, "obtain ⟨%s, %s⟩ := %s (%s)" % (n, c, callh, rterm))
            self.tree(ind, Lnew, [], rk2, snew, rest, acc + [c], goal, stop)

        if pk == 'Q0d':
            # the plain "add one" of ReType.lean's Q0d: a D-call that changes nothing and returns B, a C-call returning D
            if ph == 0 and ns == 'D':
                ret('%s.1' % hyp, La, 'B', [[pk, hyp, La, Lb, 1]] + inst[1:])
            elif ph in (0, 1) and ns == 'C':
                ret('%s.2' % hyp, Lb, 'D', inst[1:])
            else:
                raise SimError('Q0d phase %d call %s' % (ph, ns))
        elif pk == 'Q0':
            if ph == 0 and ns == 'D':
                ret('%s.1' % hyp, La, 'B', [[pk, hyp, La, Lb, 1]] + inst[1:])
            elif ph in (0, 1) and ns == 'C':
                a, b, Lm = self.fresh('a'), self.fresh('b'), self.fresh('Lm')
                self.emit(ind, "rcases %s.2 with %s | ⟨%s, %s, %s⟩" % (hyp, a, Lm, a, b))
                self.emit(ind, "· -- the C-call returns E")
                self.tree_ret(ind + 1, a, rterm, Lb, 'E', inst[1:], acc, goal, stop, rk2)
                self.emit(ind, "· -- the C-call returns B, then a second C-call returns E")
                self.tree_ret(ind + 1, a, rterm, Lm, 'B', [['Q0b', b, Lm, Lb, 2]] + inst[1:], acc, goal, stop, rk2)
            else:
                raise SimError('P0 phase %d call %s' % (ph, ns))
        elif pk == 'Q0b':
            if ns != 'C':
                raise SimError('P0 second call %s' % ns)
            ret(hyp, Lb, 'E', inst[1:])
        elif pk == 'Q1':
            if ph == 0:
                if ns != 'A':
                    raise SimError('P1 call %s' % ns)
                a, b, c, d = (self.fresh('a') for _ in range(4))
                m1, m2 = self.fresh('Lm'), self.fresh('Lm')
                self.emit(ind, "rcases %s with %s | ⟨%s, %s, %s, %s, %s, %s⟩" % (hyp, a, m1, m2, a, b, c, d))
                self.emit(ind, "· -- the A-call returns B")
                self.tree_ret(ind + 1, a, rterm, Lb, 'B', inst[1:], acc, goal, stop, rk2)
                self.emit(ind, "· -- the group A->D, D->B, C->D, A->B")
                self.tree_ret(ind + 1, a, rterm, m1, 'D', [['Q1g', (b, c, d), m1, Lb, 1, m2]] + inst[1:], acc, goal,
                              stop, rk2)
            else:
                raise SimError('P1 phase')
        elif pk == 'Q1g':
            hs, m1, m2 = cur[1], cur[2], cur[5]
            if ph == 1 and ns == 'D':
                ret(hs[0], m1, 'B', [['Q1g', hs, m1, Lb, 2, m2]] + inst[1:])
            elif ph == 2 and ns == 'C':
                ret(hs[1], m2, 'D', [['Q1g', hs, m2, Lb, 3, m2]] + inst[1:])
            elif ph == 3 and ns == 'A':
                ret(hs[2], Lb, 'B', inst[1:])
            else:
                raise SimError('P1 group phase %d call %s' % (ph, ns))
        elif pk == 'Q2':
            if ns == 'A':
                ret('%s.1' % hyp, Lb, 'C', inst[1:])
            elif ns == 'D':
                ret('%s.2' % hyp, Lb, 'C', inst[1:])
            else:
                raise SimError('P2 call %s' % ns)
        else:
            raise SimError(pk)

    def tree_ret(self, ind, callh, rterm, Lnew, snew, rest, acc, goal, stop, rk2):
        c, n = self.fresh('c'), self.fresh('n')
        self.emit(ind, "obtain ⟨%s, %s⟩ := %s (%s)" % (n, c, callh, rterm))
        self.tree(ind, Lnew, [], rk2, snew, rest, acc + [c], goal, stop)

    def call_goal(self, ind, word, lv, s, inst, goal):
        """`Call (word ++ lv) s (goal) s'`: intro R, then the tree from the entry configuration."""
        self.emit(ind, "intro R")
        self.tree(ind, lv, word[1:], [word[0]], s, inst, [], goal)


PK = {0: 'Q0', 1: 'Q1', 2: 'Q2'}


def insts(kind, hyp, La, Lb, n):
    if n == 0:
        return [], []
    if n == 1:
        return [[PK[kind], hyp, La, Lb, 0]], []
    xs = ['Lx%d' % i for i in range(1, n)]
    names = ['%s_%d' % (hyp, i) for i in range(n)]
    seq = [La] + xs + [Lb]
    return [[PK[kind], names[i], seq[i], seq[i + 1], 0] for i in range(n)], (xs, names)


def lemma(g, name, doc, rfrom, rto, ty, nested, ntimes, mid=None):
    """Region `rfrom` -> `rto` under protocol `ty`; the left region gets `ntimes` calls of protocol `nested`."""
    hyp = 'h'
    if ntimes == 0:
        g.emit(0, "/-- %s -/" % doc)
        g.emit(0, "theorem %s (L : Tape) : %s (w%s L) (w%s L) := by" % (name, PK[ty], rfrom, rto))
        Lb = 'L'
    else:
        hstmt = "%s L L'" % PK[nested] if ntimes == 1 else "Pn %s %d L L'" % (PK[nested], ntimes)
        g.emit(0, "/-- %s -/" % doc)
        g.emit(0, "theorem %s (L L' : Tape) (h : %s) : %s (w%s L) (w%s L') := by" % (name, hstmt, PK[ty], rfrom, rto))
        Lb = "L'"
    ins, extra = insts(nested, hyp, 'L', Lb, ntimes)
    if extra:
        xs, names = extra
        g.emit(1, "obtain ⟨%s, %s⟩ := pn%d h" % (', '.join(xs), ', '.join(names), ntimes))
    wf, wt = W[rfrom], W[rto]
    if ty == 0:
        # D-call: trivial
        g.emit(1, "refine ⟨?_, ?_⟩")
        g.emit(1, "· intro R; exact ⟨1, rfl⟩")
        assert seg(wf[1:], [wf[0]], 'D')[0] == 'ret'
        if mid is None:
            g.emit(1, "· left")
            g.call_goal(2, wf, 'L', 'C', ins, (wt, Lb, 'E'))
        else:
            wm = W[mid]
            g.emit(1, "· right")
            g.emit(2, "refine ⟨w%s %s, ?_, ?_⟩" % (mid, Lb))
            g.emit(2, "· show Call _ _ _ _")
            g.call_goal(3, wf, 'L', 'C', ins, (wm, Lb, 'B'))
            g.emit(2, "· show Call _ _ _ _")
            g.call_goal(3, wm, Lb, 'C', [], (wt, Lb, 'E'))
    elif ty == 1:
        if mid is None:
            g.emit(1, "left")
            g.call_goal(1, wf, 'L', 'A', ins, (wt, Lb, 'B'))
        else:
            # X1: A->D (2 nested), D->B (none), C->D (1 nested), A->B (none)
            (m1w, m1l), (m2w, m2l) = mid
            g.emit(1, "right")
            g.emit(1, "refine ⟨w%s %s, w%s %s, ?_, ?_, ?_, ?_⟩" % (m1w, m1l, m2w, m2l))
            g.emit(1, "· show Call _ _ _ _")
            g.call_goal(2, wf, 'L', 'A', ins[:2], (W[m1w], m1l, 'D'))
            g.emit(1, "· show Call _ _ _ _")
            g.call_goal(2, W[m1w], m1l, 'D', [], (W[m1w], m1l, 'B'))
            g.emit(1, "· show Call _ _ _ _")
            g.call_goal(2, W[m1w], m1l, 'C', ins[2:], (W[m2w], m2l, 'D'))
            g.emit(1, "· show Call _ _ _ _")
            g.call_goal(2, W[m2w], m2l, 'A', [], (wt, Lb, 'B'))
    else:
        g.emit(1, "refine ⟨?_, ?_⟩")
        for st in 'AD':
            g.emit(1, "· show Call _ _ _ _")
            g.call_goal(2, wf, 'L', st, [list(i) for i in ins], (wt, Lb, 'C'))
    g.lines.append('')


HEAD = '''import Machine
import No111

/-! Chain rules of 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---, generated by `py/chain.py`; do not edit by hand.

%s
-/

namespace H122751

open TM

/-- A call into the tape `L` on the left: the head steps onto `L`'s first cell in state `s` and comes back out, onto
the first cell right of it, in state `s'`, with `L` rewritten to `L'`; it never looks at the right side `R`. -/
def Call (L : Tape) (s : St) (L' : Tape) (s' : St) : Prop :=
  ∀ R, ∃ n, steps n ⟨tail L, cons (L 0) R, s⟩ = some ⟨L', R, s'⟩

/-- Protocol of the d0 digits and M: "add one". -/
def Q0 (L L' : Tape) : Prop :=
  Call L .D L .B ∧ (Call L .C L' .E ∨ ∃ L1, Call L .C L1 .B ∧ Call L1 .C L' .E)

/-- Protocol of the d1 digits and X1: "add one". -/
def Q1 (L L' : Tape) : Prop :=
  Call L .A L' .B ∨ ∃ L1 L2, Call L .A L1 .D ∧ Call L1 .D L1 .B ∧ Call L1 .C L2 .D ∧ Call L2 .A L' .B

/-- Protocol of the d2 digits, X2 and P: "add one". -/
def Q2 (L L' : Tape) : Prop := Call L .A L' .C ∧ Call L .D L' .C

/-- `n` calls of protocol `P` one after the other. -/
def Pn (P : Tape → Tape → Prop) : Nat → Tape → Tape → Prop
  | 0, L, L' => L = L'
  | n + 1, L, L' => ∃ L1, P L L1 ∧ Pn P n L1 L'

theorem pn3 {P : Tape → Tape → Prop} {L L' : Tape} (h : Pn P 3 L L') :
    ∃ L1 L2, P L L1 ∧ P L1 L2 ∧ P L2 L' := by
  obtain ⟨L1, h1, L2, h2, L3, h3, h4⟩ := h
  subst h4
  exact ⟨L1, L2, h1, h2, h3⟩

theorem sx {a b : Nat} {c c1 c2 : Config} (h1 : steps a c = some c1) (h2 : steps b c1 = some c2) :
    steps (b + a) c = some c2 := by
  rw [steps_add_eq b a c c1 h1]; exact h2

'''


def defs(g):
    for k, w in W.items():
        g.emit(0, "/-- the region `%s` (cells nearest the head first) -/" % ' '.join(str(b) for b in reversed(w)))
        g.emit(0, "def w%s (L : Tape) : Tape := %s" % (k, term(w, 'L')))
        g.lines.append('')


def main():
    g = Gen()
    defs(g)
    lemma(g, 'r_d0f', 'a d0 digit 0 becomes 1', 'd0f', 'd0t', 0, 0, 0)
    lemma(g, 'r_d0t', 'a d0 digit 1 becomes 0 and adds one to its left', 'd0t', 'd0f', 0, 0, 1)
    lemma(g, 'r_m', 'M adds three to its left (the C-call returns B with M = 0100, the second one restores it)',
          'm', 'm', 0, 1, 3, mid='mf')
    lemma(g, 'r_d1f', 'a d1 digit 0 becomes 1', 'd1f', 'd1t', 1, 1, 0)
    lemma(g, 'r_d1t', 'a d1 digit 1 becomes 0 and adds one to its left', 'd1t', 'd1f', 1, 1, 1)
    lemma(g, 'r_x1', 'X1 adds three to its left (two in the A-call, one in the C-call)', 'x1', 'x1', 1, 2, 3,
          mid=(('x1z', 'Lx2'), ('x1z', "L'")))
    lemma(g, 'r_d2f', 'a d2 digit 0 becomes 1', 'd2f', 'd2t', 2, 2, 0)
    lemma(g, 'r_d2t', 'a d2 digit 1 becomes 0 and adds one to its left', 'd2t', 'd2f', 2, 2, 1)
    lemma(g, 'r_x2', 'X2 adds three to its left', 'x2', 'x2', 2, 2, 3)
    lemma(g, 'r_p', 'P adds three (Q0 calls) to its left', 'p', 'p', 2, 0, 3)
    # the window
    g.emit(0, "/-- After a long P2 (C on 0, `1 1` to the right, `1 1 0 1` to the left) the head makes three Q0 calls")
    g.emit(0, "into the tape left of the `1 1 0 1` and comes back on `1 1 1` in state C. -/")
    g.emit(0, "theorem r_window (L L' R : Tape) (h : Pn Q0 3 L L') :")
    g.emit(0, "    ∃ n, steps n ⟨wp L, cons false (cons true (cons true R)), .C⟩ = "
              "some ⟨wp L', cons true (cons true (cons true R)), .C⟩ := by")
    ins, (xs, names) = insts(0, 'h', 'L', "L'", 3)
    g.emit(1, "obtain ⟨%s, %s⟩ := pn3 h" % (', '.join(xs), ', '.join(names)))
    stop = lambda lk, rk, s: s == 'C' and lk == W['p'] and rk == [1, 1, 1]
    g.tree(1, 'L', W['p'], [0, 1, 1], 'C', ins, [], 'stop', stop)
    g.lines.append('')
    print(HEAD % __doc__.strip().split('\n\n', 1)[1].strip() + '\n'.join(g.lines) + '\nend H122751')


if __name__ == '__main__':
    main()
