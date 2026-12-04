"""Tests of bbtools.rleaccel_rec (cycle rules whose proofs use earlier rules): the accelerated run must agree exactly,
tape, state and step count, with a direct run, also after level-2 rules have been applied.

usage: python3 tools/tests/test_rleaccel_rec.py
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))

from bbtools.rleaccel import parse  # noqa: E402
from bbtools.rleaccel_rec import RecSim, Poly, faulhaber, sum_over_cycles, probe, cond_ok, once_only  # noqa: E402
from bbtools.rleaccel_rec import make_aff, aff_eval, _first_neg, _geo_sum  # noqa: E402
from fractions import Fraction  # noqa: E402
import random  # noqa: E402
from test_rleaccel import MACHINES, BB5, direct, cells  # noqa: E402

# holdouts where the back-symbol macro machine jumps early (1RB1LA_...: 10^20000 steps in 30 s at K = 2 with the back
# symbol, 10^11 without)
BACK = ["1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA", "1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---"]


def direct_full(m, n):
    """state, tape (zeros stripped) and head index in it after n steps"""
    T = parse(m)
    tape, pos, q = {}, 0, 0
    for _ in range(n):
        tr = T[(q, tape.get(pos, 0))]
        tape[pos] = tr[0]
        pos += tr[1]
        q = tr[2]
    lo, hi = min(list(tape) + [pos]), max(list(tape) + [pos])
    return norm(q, "".join(str(tape.get(i, 0)) for i in range(lo, hi + 1)), pos - lo)


def norm(q, t, h):
    a = len(t) - len(t.lstrip("0"))
    return q, t.strip("0"), h - a


def accel_full(s):
    L, R = s.stacks()
    k = s.k
    left = "".join(format(b, "0%db" % k) * c for b, c in L[1:])
    right = "".join(format(b, "0%db" % k) * c for b, c in reversed(R[1:]))
    return norm(s.state(), left + right, len(left) - (1 if s.d == -1 else 0))


# holdouts whose order rules are taken many cycles at once early at K = 2 (drain jumps): two geometric drains
# (x -> x - y - c, y -> 2y + d) and three additive cycles
DRAIN = ["1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD", "1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE",
         "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD", "1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD",
         "1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB"]


# holdouts where level-2 rules occur in the first 3*10^5 steps
LEVEL2 = ["1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD", "1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"]


# a holdout whose level-2 rules need a residue split: an inner rule eats a run 2 cells at a time, so the outer cycle is
# proved separately for even lengths (rules with a residue condition appear before 3*10^5 steps at K = 2)
SPLIT = "1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC"

# holdouts whose run proves one-cycle Collatz rules early (K, back symbol, macro steps)
COLLATZ = [("1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA", 4, 56000),
           ("1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD", 4, 35000),
           ("1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA", 4, 87000)]


# holdouts whose run proves order-split rules early (K = 2): a run drains while another doubles, or two runs drain
# together and the shorter one decides the end (ordsplit=True)
ORDER = ["1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---", "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---",
         "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE"]


class T(unittest.TestCase):
    def check(self, m, k, target):
        s = RecSim(m, k)
        s.run(10 ** 9, stop=target)
        self.assertIsNone(s.halted)
        self.assertIsNone(s.nonhalt)
        kind, n, tape = direct(m, s.steps)
        self.assertEqual(kind, "run")
        d = "".join(str(tape.get(i, 0)) for i in range(min(tape), max(tape) + 1)).strip("0")
        self.assertEqual(d, cells(s), (m, k, target))
        return s

    def test_level2_against_direct(self):
        n2 = 0
        for m in LEVEL2:
            s = self.check(m, 2, 300000)
            n2 += s.levels.get(2, 0)
        self.assertGreater(n2, 10)

    def test_residue_split_against_direct(self):
        for back in (False, True):
            s = RecSim(SPLIT, 2, back=back)
            s.run(10 ** 9, stop=300000)
            self.assertIsNone(s.halted)
            self.assertIsNone(s.nonhalt)
            self.assertGreater(s.nsplits, 0)
            self.assertGreater(s.ncondjumps, 5)
            self.assertEqual(accel_full(s), direct_full(SPLIT, s.steps), back)

    def test_order_split_against_direct(self):
        """order-split rules (conditions decided by the concrete run) against direct runs, after each of the first
        order-rule applications and at the end"""
        total = 0
        for m in ORDER:
            s = RecSim(m, 2, ordsplit=True)
            last = 0
            while s.steps < 300000:
                s.run(s.nmacro + 1)
                self.assertIsNone(s.halted)
                if s.ordjumps != last and s.ordjumps <= 6:
                    last = s.ordjumps
                    self.assertEqual(accel_full(s), direct_full(m, s.steps), (m, s.nmacro))
            self.assertEqual(accel_full(s), direct_full(m, s.steps), m)
            self.assertGreater(s.nord, 0, m)
            total += s.ordjumps
        self.assertGreater(total, 10)


    def test_drain_jump_against_direct(self):
        """drain jumps (k cycles of an order rule at once: additive cycles and geometric drains) against direct runs,
        after each of the first drain jumps and at the end; every jump is also redone one cycle at a time"""
        cycles = 0
        for m in DRAIN:
            s = RecSim(m, 2, ordsplit=True, drainjump=True)
            s.drain_check = True
            last = 0
            while s.steps < 1500000:
                s.run(s.nmacro + 1)
                self.assertIsNone(s.halted)
                if s.ndrain != last and s.ndrain <= 4:
                    last = s.ndrain
                    self.assertEqual(accel_full(s), direct_full(m, s.steps), (m, s.nmacro))
            self.assertEqual(accel_full(s), direct_full(m, s.steps), m)
            self.assertGreater(s.ndrain, 0, m)
            cycles += s.draincycles
        self.assertGreater(cycles, 100)

    def test_drain_jump_off_by_default(self):
        s = RecSim(DRAIN[0], 2, ordsplit=True)
        s.run(20000)
        self.assertEqual(s.ndrain, 0)
        self.assertGreater(s.ordjumps, 0)

    def test_first_neg_and_geo_sum(self):
        rnd = random.Random(5)
        for _ in range(3000):
            A, B, C = rnd.randint(-40, 40), rnd.randint(-300, 300), rnd.randint(-50, 2000)
            cap = rnd.randint(1, 40)
            want = next((j for j in range(cap) if A * 2 ** j + B * j + C < 0), cap)
            self.assertEqual(_first_neg(A, B, C, cap), want, (A, B, C, cap))
        for q in (1, 2, 4, 8):
            for e in range(4):
                for k in range(12):
                    self.assertEqual(_geo_sum(q, e, k), sum(q ** j * j ** e for j in range(k)), (q, e, k))

    def test_order_split_off_by_default(self):
        s = RecSim(ORDER[0], 2)
        s.run(20000)
        self.assertEqual(s.nord, 0)

    def test_residue_conditions(self):
        cond = ((1, 0), (2, 1), (3, 0))
        self.assertTrue(cond_ok(cond, [7, 5, 9]))
        self.assertFalse(cond_ok(cond, [7, 4, 9]))
        self.assertFalse(cond_ok(cond, [7, 5, 10]))
        self.assertTrue(cond_ok(None, [1, 2, 3]))
        self.assertFalse(once_only(cond, [-1, 2, 3]))
        self.assertTrue(once_only(cond, [-1, 1, 0]))
        self.assertFalse(once_only(None, [5, 1, 0]))

    def test_plain_machines(self):
        for m in MACHINES:
            for k in (1, 2):
                self.check(m, k, 100000)

    def test_back_symbol_against_direct(self):
        jumps = 0
        for m in BACK + LEVEL2 + MACHINES[:3]:
            for k in (1, 2, 3, 6):
                s = RecSim(m, k, back=True)
                s.run(10 ** 9, stop=300000)
                self.assertIsNone(s.halted)
                self.assertIsNone(s.nonhalt)
                self.assertEqual(accel_full(s), direct_full(m, s.steps), (m, k))
                jumps += s.njumps
        self.assertGreater(jumps, 20)

    def test_back_symbol_halt(self):
        for k in (1, 2, 3):
            s = RecSim(BB5, k, back=True)
            s.run(10 ** 9)
            self.assertIsNotNone(s.halted)
            self.assertEqual(s.steps, 47176870)

    def test_wide_back_against_direct(self):
        """two and three blocks carried behind the head"""
        jumps = 0
        for m in BACK + LEVEL2 + MACHINES[:3]:
            for k in (1, 2, 3):
                for w in (2, 3):
                    s = RecSim(m, k, back=w)
                    s.run(10 ** 9, stop=300000)
                    self.assertIsNone(s.halted)
                    self.assertIsNone(s.nonhalt)
                    self.assertEqual(accel_full(s), direct_full(m, s.steps), (m, k, w))
                    jumps += s.njumps
        self.assertGreater(jumps, 20)

    def test_wide_back_halt(self):
        for k in (1, 2, 3):
            for w in (2, 3):
                s = RecSim(BB5, k, back=w)
                s.run(10 ** 9)
                self.assertIsNotNone(s.halted)
                self.assertEqual(s.steps, 47176870)

    def test_probe(self):
        ranked = probe(BACK[0], 2.0, ks=(1, 2))
        self.assertEqual(sorted((r.k, r.back) for r in ranked), [(1, False), (1, True), (2, False), (2, True)])
        self.assertEqual([r.steps for r in ranked], sorted((r.steps for r in ranked), reverse=True))
        ranked = probe(BACK[0], 1.5, ks=(1,), backs=(0, 1, 2))
        self.assertEqual(sorted(r.back for r in ranked), [0, 1, 2])

    def test_halt(self):
        s = RecSim(BB5, 2)
        s.run(10 ** 9)
        self.assertIsNotNone(s.halted)
        self.assertEqual(s.steps, 47176870)

    def test_sums(self):
        for e in range(6):
            a = faulhaber(e)
            for k in range(8):
                self.assertEqual(sum(j ** e for j in range(k)), sum(c * k ** i for i, c in enumerate(a)))
        # sum_{j<k} (x0 + 2j) * (x1 - j) at x0 = 5, x1 = 40, k = 7
        P = Poly({(0, 1): 1})
        got = sum_over_cycles(P, {0: Poly.of(5), 1: Poly.of(40)}, [2, -1], 7).const()
        self.assertEqual(got, sum((5 + 2 * j) * (40 - j) for j in range(7)))

    def test_collatz_rules_against_direct(self):
        """one-cycle Collatz rules (a split cycle ending as x = m*w + r -> a*w + c): every rule found early on three
        holdouts, instantiated at several lengths of its residue class, against a direct run from its window"""
        from fractions import Fraction
        from bbtools.rleaccel import INF
        checked = 0
        for m, k, nmacro in COLLATZ:
            s = RecSim(m, k, back=True)
            s.run(nmacro)
            self.assertGreater(s.colljumps, 0, m)
            T = parse(m)
            for sig, rl in s.rules.items():
                for r in rl:
                    if len(r) < 10 or r[9] is None:
                        continue
                    spec, consts, mins, deltas, P, home, level, cond, _, crow = r
                    q, d, symL, symR = sig
                    for j in range(4):
                        xs = [mins[v] + (rr - mins[v]) % md + md * ((j + v) % 5) for v, (md, rr) in enumerate(cond)]
                        ws = [(x - rr) // md for x, (md, rr) in zip(xs, cond)]
                        new = [cc + sum(a * ws[u] for u, a in ca.items()) for cc, ca in crow]
                        if min(new) < 1:
                            continue
                        st = Fraction(P.subst({v: Poly.of(x) for v, x in enumerate(xs)}).const())
                        self.assertEqual(st.denominator, 1)

                        def window(vals):
                            t = RecSim(m, k, back=True)
                            t.q, t.d = q, d
                            Lw = [[sym, vals[spec[0][i]] if spec[0][i] is not None else consts[0][i]]
                                  for i, sym in enumerate(symL)]
                            Rw = [[sym, vals[spec[1][i]] if spec[1][i] is not None else consts[1][i]]
                                  for i, sym in enumerate(symR)]
                            t.L = ([] if Lw[0][1] == INF else [[0, INF]]) + Lw
                            t.R = ([] if Rw[0][1] == INF else [[0, INF]]) + Rw
                            return accel_full(t)
                        q0, t0, h0 = window(xs)
                        tape = dict(enumerate(map(int, t0)))
                        pos, qq = h0, q0
                        for _ in range(int(st)):
                            tr = T[(qq, tape.get(pos, 0))]
                            tape[pos] = tr[0]
                            pos += tr[1]
                            qq = tr[2]
                        lo = min([i for i, c in tape.items() if c] + [pos])
                        hi = max([i for i, c in tape.items() if c] + [pos])
                        got = norm(qq, "".join(str(tape.get(i, 0)) for i in range(lo, hi + 1)), pos - lo)
                        self.assertEqual(got, window(new), (m, sig, xs))
                        checked += 1
        self.assertGreater(checked, 10)

    def test_affine_eval(self):
        """k cycles of x -> M x + b with steps P(x), by matrix powers, against cycle-by-cycle iteration (also with
        symbolic starting values)"""
        rnd = random.Random(1)
        n = 0
        while n < 200:
            nv = rnd.randint(1, 4)
            rows, b = [], []
            for v in range(nv):
                r = rnd.random()
                if r < 0.3:
                    rows.append({v: 1})
                    b.append(rnd.randint(-3, 3))
                elif r < 0.5:
                    rows.append({})
                    b.append(rnd.randint(1, 5))
                else:
                    rows.append({u: rnd.randint(1, 3) for u in rnd.sample(range(nv), rnd.randint(1, nv))})
                    b.append(rnd.randint(-1, 4))
            P = Poly()
            for _ in range(rnd.randint(0, 4)):
                key = tuple(sorted(rnd.choices(range(nv), k=rnd.randint(0, 2))))
                P = P + Poly({key: Fraction(rnd.randint(-5, 9), rnd.choice([1, 2]))})
            aff = make_aff(rows, b, [1] * nv, P)
            xs = [rnd.randint(5, 40) for _ in range(nv)]
            k = rnd.randint(0, 12)
            x, S = list(xs), Fraction(0)
            for _ in range(k):
                S += P.subst({v: Poly.of(x[v]) for v in range(nv)}).const()
                x = [sum(a * x[u] for u, a in rows[v].items()) + b[v] for v in range(nv)]
            if S.denominator != 1:
                continue
            n += 1
            self.assertEqual(aff_eval(aff, [1] * nv, xs, k), (x, S))
            new, st = aff_eval(aff, [1] * nv, [Poly({(v,): Fraction(1)}) for v in range(nv)], k)
            m = {v: Poly.of(xs[v]) for v in range(nv)}
            self.assertEqual([p.subst(m).const() for p in new], x)
            self.assertEqual(st.subst(m).const(), S)

    def test_affine_rule(self):
        """1RB1LA_0RE1RF_---1RF_1LF0RE_1LE0LA_1LD0RE at K = 2 with the back symbol proves the multiplying rule
        11^1 <A 11^1 01^1 11^x 10^1  ->  ... 11^(4x+15) ...  (40x^2 + 406x + 1032 steps).  It has no counter, so the
        machine does not halt; applied twice by hand from x = 379 it must agree with the plain macro machine (no rules)
        at the same step count (also checked against a direct C run up to 1.6*10^9 steps)."""
        m = "1RB1LA_0RE1RF_---1RF_1LF0RE_1LE0LA_1LD0RE"
        s = RecSim(m, 2, back=True)
        s.run(10 ** 6)
        self.assertEqual(s.nonhalt, "affine cycle rule repeats forever")
        self.assertEqual(s.naff, 1)
        rule = [r for rl in s.rules.values() for r in rl if r[8] is not None][0]
        self.assertEqual(rule[8][0], [{0: 4}])
        self.assertEqual(rule[8][1], [15])
        sig = [g for g, rl in s.rules.items() if any(r[8] is not None for r in rl)][0]
        p = RecSim(m, 2, back=True, prove=False)
        side, i = rule[5][0]
        while not (p.sig() == sig and (p.L, p.R)[side][-p.W:][i][1] == 379):
            p.run(p.nmacro + 1)
        before = p.tape_str()
        new, st = aff_eval(rule[8], rule[2], [379], 2)
        self.assertEqual(new, [4 * (4 * 379 + 15) + 15])
        p.run(10 ** 9, stop=p.steps + st)
        self.assertEqual(p.steps, 100675555)
        self.assertEqual(p.tape_str(), before.replace("11^379", "11^%d" % new[0]))

if __name__ == "__main__":
    unittest.main()
