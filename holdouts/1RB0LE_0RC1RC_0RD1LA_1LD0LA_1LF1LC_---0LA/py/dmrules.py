#!/usr/bin/env python3
"""Write lean/DMRules.lean and lean/DMMap.lean: DeepMind's halts-iff map, proved here (tools/deepmind/dmproof.py).

The tapes are DeepMind's `D_cfg`, `H_mid`, `B_mid`, `A_rem` (outside/dm_map.lean).  `B` is taken one machine step after
theirs (a sweep jumps past that one) and `A_zero` one step before (there the head's cell does not depend on a).  The
map's text in lean/ nests its case splits, so its clauses are written out flat here.  One clause (`LOOP`) takes q
turns of the machine's `B` loop, so its rule goes to a `B` state and `drain` does the induction on q.  Lean is the judge: it checks each clause against the map's own text, and a wrong
tape or a wrong run fails to check.

    python3 py/dmrules.py --install
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'deepmind'))
import dmproof as dp  # noqa: E402

M = '1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA'

CONS = {'D0': 'a b d', 'D1': 'a b d', 'H': 'a b m', 'B': 'a k b d', 'A_pos': 'a k q m', 'A_zero': 'a q m'}
TAPES = {
    'D0': '0^inf D> (10)^{a} (110)^{b} (1)^{d} 0^inf',
    'D1': '0^inf D> (10)^{a} (110)^{b} 0 (1)^{d} 0^inf',
    'H': '0^inf (10)^{a} 1 (111)^{b} 1 1 1 0 D> 1 (1)^{m} 0^inf',
    'B': '0^inf (10)^{a} 1 (1)^{k} 0 C> 0 (110)^{b} 0 (1)^{d} 0^inf',
    'A_pos': '0^inf (10)^{a} (1)^{k} A> 1 (110)^{q} 0 (1)^{m} 0^inf',
    'A_zero': '0^inf (10)^{a} C> 1 1 0 (110)^{q} 0 (1)^{m} 0^inf',
}
START = 'D0 0 0 4'
CLAUSES = """
D1 0 0 d -> D1 0 0 (d + 1)
D1 0 (b + 1) d -> D1 1 b (d + 2)
D1 (a + 1) b d -> B a 0 b d
D0 0 0 0 -> D1 0 0 1
D0 0 (b + 1) 0 -> D1 1 b 2
D0 (a + 1) b 0 -> B a 0 b 0
D0 0 0 1 -> D0 0 0 4
D0 (a + 1) 0 1 -> B (a + 1) 0 0 0
D0 a (b + 1) 1 -> D1 (a + 2) b 3
D0 0 b 2 -> D1 1 b 2
D0 (a + 1) b 2 -> B a 0 (b + 1) 0
D0 a b (d + 3) -> D0 (a + 2) b (d + 1)
H 0 b 0 -> none
H 1 b 0 -> D1 1 (b + 1) 5
H (a + 2) b 0 -> D1 (a + 2) (b + 1) 5
H a b 1 -> D1 (a + 2) (b + 1) 2
H 0 b (m + 2) -> none
H 1 b 2 -> D1 2 (b + 2) 3
H 1 b 3 -> D1 1 (b + 3) 2
H 1 b (m + 4) -> D0 2 (b + 3) (m + 1)
H (a + 2) b (m + 2) -> H a (b + 2) m
B a k (b + 1) d -> B a (k + 1) b (d + 2)
B 0 0 0 d -> D0 0 0 (d + 4)
B 1 0 0 d -> none
B 2 0 0 0 -> D1 1 2 2
B 2 0 0 (d + 1) -> D0 2 2 (d + 1)
B (a + 3) 0 0 d -> H a 1 (d + 1)
B a (k + 1) 0 d -> A_pos a k 0 (d + 3)
A_zero a q m -> D1 (a + 2) q m
A_pos 0 0 q m -> none
A_pos 1 0 0 m -> D1 1 0 (m + 2)
A_pos 1 0 (q + 1) m -> D1 1 (q + 1) (m + 2)
A_pos (a + 2) 0 0 m -> D1 (a + 2) 0 (m + 2)
A_pos (a + 2) 0 (q + 1) m -> D1 (a + 2) (q + 1) (m + 2)
A_pos 0 1 q m -> D1 1 q m
A_pos (a + 1) 1 q m -> A_pos a q 0 (m + 2 * q + 3)
A_pos a 2 q m -> A_zero a q m
A_pos a (k + 3) q m -> A_pos a k (q + 1) m
"""

# A digit 1: the machine enters the `B` loop at `B a 1 q m` and drains it.
LOOP = 'A_pos (a + 1) 1 q m -> A_pos a q 0 (m + 2 * q + 3)'
LOOP_FIRST = LOOP.split(' -> ')[0] + ' -> B a 1 q m'
LOOP_LEAN = '''theorem LandsTrans {c : Config} {s : State} {o : Option State} (h : TM.Lands trans Rel c (some s))
    (h' : TM.Lands trans Rel (enc s) o) : TM.Lands trans Rel c o := by
  obtain ⟨c', hp, rfl⟩ := h
  exact TM.Lands.pre hp h'

/-- The `B` loop: each `(110)` becomes a one on the left and two on the right. -/
theorem drain (a : Nat) : ∀ b k d : Nat,
    TM.Lands trans Rel (enc (.B a (k + 1) b d)) (some (.A_pos a (k + b) 0 (d + 2 * b + 3)))
  | 0, k, d => @DRAINED@ a k d
  | b + 1, k, d => by
    have h := LandsTrans (@TURN@ a (k + 1) b d) (drain a b (k + 1) (d + 2))
    rwa [show k + 1 + b = k + (b + 1) by omega, show d + 2 + 2 * b + 3 = d + 2 * (b + 1) + 3 by omega] at h

theorem @NAME@ (a q m : Nat) : TM.Lands trans Rel (enc (.A_pos (a + 1) 1 q m)) (next (.A_pos (a + 1) 1 q m)) := by
  have h := LandsTrans (s := .B a 1 q m) (land (@RULE@ a m q)) (drain a q 0 m)
  rwa [Nat.zero_add] at h
'''


def read_map(_path):
    clauses = []
    for line in CLAUSES.replace(LOOP, LOOP_FIRST).strip().splitlines():
        lhs, rhs = (dp.split_args(s) for s in line.split(' -> '))
        clauses.append(((lhs[0], lhs[1:]), None if rhs == ['none'] else (rhs[0], rhs[1:])))
    return {k: v.split() for k, v in CONS.items()}, START, clauses


def template(_enc, _defs, st, args):
    c = dp.Config.parse(TAPES[st].replace('{', '').replace('}', ''))
    env = dict(zip(CONS[st].split(), args))

    def sub(seq, rev):
        return [dp.Rep(tuple(reversed(t.word)) if rev else t.word, dp.subst(t.n, env)) if isinstance(t, dp.Rep) else t
                for t in seq]
    q = c.state if isinstance(c.state, int) else 'ABCDEF'.index(c.state)
    return q, sub(list(reversed(c.left)), True), sub(c.right, False)


def main():
    dp.template, dp.read_map = template, read_map
    dp.read_defs, dp.read_encode = lambda src: {}, lambda src, defs: {}
    ns, rules, enc_lines, cases, sp, sst, sargs, _ = dp.generate(M, os.devnull)
    lemmas, clauses = cases[0], read_map(None)[2]

    def number(st, pats):
        return next(i for i, ((s, p), _) in enumerate(clauses) if s == st and p == pats)
    i = number('A_pos', ['(a + 1)', '1', 'q', 'm'])
    names = {'NAME': f'c{i}_A_pos', 'RULE': f'r{i}_A_pos', 'TURN': f"c{number('B', ['a', 'k', '(b + 1)', 'd'])}_B",
             'DRAINED': f"c{number('B', ['a', '(k + 1)', '0', 'd'])}_B"}
    lemmas[i] = LOOP_LEAN
    for k, v in names.items():
        lemmas[i] = lemmas[i].replace(f'@{k}@', v)
    dp.write(M, ns, rules, enc_lines, cases, sp, sst, sargs)
    if '--install' in sys.argv:
        dp.install(M)


if __name__ == '__main__':
    main()
