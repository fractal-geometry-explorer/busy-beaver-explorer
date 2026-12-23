#!/usr/bin/env python3
"""Are the starts of the visit rules a closed set?  (No.)  Writes lean/Closure.lean.

Usage (from the repository root):
    python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/closure_gaps.py            # the report
    python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/closure_gaps.py --lean > holdouts/MACHINE/lean/Closure.lean

RULES is the table of `lean/VisitRules.lean` as the first coverage pass (10^9 steps, 26 rules) wrote it; the rule
file of 5 * 10^9 steps has the same theorems under new numbers (`leg_L_23` is `leg_L_29` there) and 7 more: each
rule's start and end, `(w)^vK+c` a word repeated vK + c times for any vK >= 0, `X>` the head in state X on the next
cell, `R` any tape.

1. For each rule, every instance of its end with exponents from VALS is matched against all the starts (a regular
   expression each).  An instance that matches none is a gap: the set "all instances of the rule starts" is not
   closed there.
2. Each gap is run on the machine itself (R as blank tape) until it matches a start again, or halts.

Result: 17 of the 26 rules are closed on these instances; the ends of the other 9 leave the set in 1,018 of the
instances tried.  1,016 of them come back to a rule start within 27,608 steps, but a start with `R` (any tape) is
a weak test, and three of those halt later.  In all 5 of the 1,018 HALT: they are the ends of `leg_L_23` from the
start `E> 1 (101)^(v1+2) 0 (10)^3 1 1 (101)^2 0 (10)^3` on blank tape, v1 = 0, 1, 2, 3, 7 (every v1 tried), which
is itself an instance of that rule's start.  So a closed set has to restrict the exponents; the rule starts with
free exponents are too large.  `lean/Closure.lean` proves the five halts in Lean's kernel.  Nothing says such a
configuration is reached from blank tape.
"""
import itertools, re, sys

M = "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---"
RULES = [
    ('visit_L_1', '0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 0^inf',
     '0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 0^inf'),
    ('visit_L_2', '0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf',
     '0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf'),
    ('visit_L_3', '0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0^inf',
     '0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0^inf'),
    ('visit_L_4', '0^inf A> (10)^v0+2 1 (10)^v2+2 0 (10)^v4+2 1 0^inf',
     '0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0 (10)^v4 1 0^inf'),
    ('visit_L_5', '0^inf A> (10)^v0+2 1 (10)^v2+2 0 (10)^v4+2 1 R',
     '0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0 (10)^v4 1 R'),
    ('visit_L_6', '0^inf A> (10)^v0+2 1 1 0 0 R',
     '0^inf E> 1 1 0 1 1 0 (10)^v0+1 1 1 1 0 1 R'),
    ('visit_L_7', '0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 1 1 (101101)^v5+2 1 0 1 0^inf',
     '0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+2 0 1 0 1 0 1 (010101)^v5+2 0 1 0^inf'),
    ('visit_L_8', '0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 1 1 (101101)^v5+2 1 0 1 0 (10)^v7+2 1 0^inf',
     '0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+2 0 1 0 1 (010101)^v5+2 1 0 (10)^v7+2 0 1 0 1 0^inf'),
    ('visit_L_9', '0^inf A> (10)^v0+2 1 (101101)^v2+2 0 (10)^v4+2 1 (10)^v6+2 0 1 0 1 0^inf',
     '0^inf A> 1 0 1 0 1 0 1 (01)^v0+1 0 1 (010101)^v2+2 (01)^v4+2 0 1 (10)^v6 0 1 0 1 1 0 1 0^inf'),
    ('visit_L_10', '0^inf A> (10)^v0+2 1 (101101)^v2+2 1 0 1 0 (10)^v4+2 1 0^inf',
     '0^inf A> 1 0 1 0 1 0 1 (01)^v0+1 0 1 (010101)^v2+2 1 0 (10)^v4+2 0 1 0 1 0^inf'),
    ('visit_L_11', '0^inf A> (10)^v0+2 1 (10)^v2+2 0 1 0 1 0^inf',
     '0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0^inf'),
    ('visit_R_12', '0^inf 1 B> 0 0^inf',
     '0^inf 1 0 0 1 0 1 0 1 0 B> 1 0^inf'),
    ('visit_L_13', '0^inf C> 1 1 0^inf',
     '0^inf A> 1 0 1 0 1 0^inf'),
    ('visit_L_14', '0^inf A> (10)^v0+2 1 0^inf',
     '0^inf E> 1 1 0 1 1 0 (10)^v0+1 0 1 0 1 0^inf'),
    ('visit_R_15', '0^inf 1 0 0 1 0 1 0 1 0 B> 1 0^inf',
     '0^inf 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 B> 1 0^inf'),
    ('visit_L_16', '0^inf E> 1 (101101)^v1+1 0 0 1 0 1 0^inf',
     '0^inf A> 1 0 1 0 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 1 0^inf'),
    ('visit_L_17', '0^inf A> (10)^v0+2 1 1 0 1 0^inf',
     '0^inf A> (10)^v0+7 1 0^inf'),
    ('visit_R_18', '0^inf 1 0 0 (10)^v1+2 0 1 0 B> 1 0^inf',
     '0^inf 1 0 0 (10)^v1+7 B> 1 0^inf'),
    ('visit_L_19', '0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 0 1 0 1 0^inf',
     '0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+1 0 1 0 1 1 0 1 0^inf'),
    ('leg_R_20', '0^inf 1 0 0 (10)^v1+2 B> 1 0^inf',
     '0^inf E> 1 1 0 1 (10)^v1+1 0 1 0 1 0^inf'),
    ('leg_L_21', '0^inf E> 1 (101)^v1+2 0 (10)^v3+2 1 1 (101)^v5+2 0^inf',
     '0^inf 1 0 0 1 (010)^v1+1 0 1 (01)^v3+2 0 1 0 0 (010)^v5+2 B> 1 0^inf'),
    ('leg_R_22', '0^inf 1 0 0 (10)^v3+2 0 (10)^v1+2 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf',
     '0^inf A> 1 0 1 0 1 (01)^v3+2 (10)^v1+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf'),
    ('leg_L_23', '0^inf E> 1 (101)^v1+2 0 (10)^v3+2 1 1 (101)^v5+2 0 (10)^v7+2 R',
     '0^inf 1 0 0 1 (010)^v1+1 0 1 (01)^v3+2 0 1 0 0 (010)^v5+1 0 1 0 1 (01)^v7+2 0 B> R'),
    ('leg_R_24', '0^inf 1 0 0 (10)^v6+2 0 (10)^v4+2 (001001)^v3+2 0 0 (10)^v1+2 B> 1 0^inf',
     '0^inf A> 1 0 1 0 1 (01)^v6+2 (10)^v4+1 0 1 0 1 (010101)^v3+2 (10)^v1+1 0 1 0 1 0^inf'),
    ('leg_L_25', '0^inf A> (10)^v0+2 1 (101)^v2+2 0 (10)^v4+2 R',
     '0^inf 1 0 0 1 (01)^v0+1 (010)^v2+2 0 1 (01)^v4+2 0 1 0 B> R'),
    ('leg_R_26', '0^inf 1 0 0 (10)^v4+2 (010010)^v3+2 0 (10)^v1+2 B> 1 0^inf',
     '0^inf A> 1 0 1 0 1 (01)^v4+2 (010101)^v3+2 (10)^v1+1 0 1 0 1 0^inf'),
]
VALS = (0, 1, 2, 3, 7)
LIM = 300000
TOK = re.compile(r"\(([01]+)\)\^(v\d+)(?:\+(\d+))?$")
TM = {}
for _s, _row in zip("ABCDEF", M.split("_")):
    for _b in (0, 1):
        _t = _row[3 * _b:3 * _b + 3]
        TM[_s, _b] = None if _t == "---" else (int(_t[0]), 1 if _t[1] == "R" else -1, _t[2])


def parse(s):
    out = []
    for t in s.split():
        m = TOK.match(t)
        if m:
            out.append(("rep", m.group(1), m.group(2), int(m.group(3) or 0)))
        elif t in ("0^inf", "R"):
            out.append(("end", t))
        elif t.endswith(">"):
            out.append(("head", t))
        else:
            out.append(("lit", t))
    return out


def regex(p):
    """The instances of a pattern; Z is the blank rest of the tape."""
    r = ""
    for it in p:
        if it[0] == "rep":
            r += "(?:%s){%d,}" % (it[1], it[3])
        elif it[0] == "end":
            r += "Z" if it[1] == "0^inf" else "[01]*Z"
        else:
            r += re.escape(it[1])
    return re.compile(r)


def inst(p, env):
    """One instance (R as blank tape), zeros next to the blank ends dropped."""
    w = ""
    for it in p:
        w += it[1] * (env[it[2]] + it[3]) if it[0] == "rep" else "Z" if it[0] == "end" else it[1]
    return norm(w)


def norm(w):
    return re.sub(r"0+Z$", "Z", re.sub(r"^Z0+", "Z", w))


def run(w, lhs, lim=LIM):
    """From configuration `w`: ("halt", n) if no step is defined after n steps, (rule, n) at the first later
    configuration with the head at an end of the written tape that matches a start, or None."""
    m = re.fullmatch(r"Z([01]*)([A-F])>([01]*)Z", w)
    tape = {i: int(c) for i, c in enumerate(m.group(1) + m.group(3))}
    pos, st = len(m.group(1)), m.group(2)
    for n in range(lim):
        t = TM[st, tape.get(pos, 0)]
        if t is None:
            return ("halt", n)
        tape[pos], st = t[0], t[2]
        pos += t[1]
        ones = [i for i, v in tape.items() if v]
        lo, hi = min(ones), max(ones)
        if pos <= lo or pos >= hi:
            a, b = min(lo, pos), max(hi, pos - 1)
            cells = "".join(str(tape.get(i, 0)) for i in range(a, b + 1))
            s = norm("Z" + cells[:pos - a] + st + ">" + cells[pos - a:] + "Z")
            for k, rx in lhs:
                if rx.fullmatch(s):
                    return (k, n + 1)
    return None


def halt_step(w, lim=LIM):
    """The number of steps from `w` after which no step is defined, or None if there is none within `lim`."""
    m = re.fullmatch(r"Z([01]*)([A-F])>([01]*)Z", w)
    tape = {i: int(c) for i, c in enumerate(m.group(1) + m.group(3))}
    pos, st = len(m.group(1)), m.group(2)
    for n in range(lim):
        t = TM[st, tape.get(pos, 0)]
        if t is None:
            return n
        tape[pos], st = t[0], t[2]
        pos += t[1]
    return None


def gaps():
    rules = [(n, parse(a), parse(b)) for n, a, b in RULES]
    lhs = [(n, regex(a)) for n, a, b in rules]
    out = []
    for n, a, b in rules:
        vs = sorted({it[2] for it in a + b if it[0] == "rep"})
        tried, bad = 0, []
        for vals in itertools.product(VALS, repeat=len(vs)):
            w = inst(b, dict(zip(vs, vals)))
            tried += 1
            if not any(r.fullmatch(w) for _, r in lhs):
                bad.append((dict(zip(vs, vals)), w, run(w, lhs), halt_step(w)))
        out.append((n, tried, bad))
    return out


def bits(s):
    return "[" + ", ".join("true" if c == "1" else "false" for c in s) + "]"


def lean(halts):
    """Closure.lean: the halting starts of leg_L_23 (v3 = 1, v5 = 0, v7 = 1, blank tape), one theorem per v1."""
    out = LEAN_HEAD
    for v1, n in halts:
        w = "1" + "101" * (v1 + 2) + "0" + "10" * 3 + "11" + "101" * 2 + "0" + "10" * 3
        out += f"""
set_option maxRecDepth 1000000 in
/-- `v1 = {v1}`: no next step after {n:,} steps. -/
theorem halts_{v1} : Halts trans (ruleStart {v1}) := by
  have e : ruleStart {v1} = FCfg.toCfg ⟨[], {bits(w)}, .E⟩ := by
    rfl
  rw [e]
  exact halts_of_haltsAt (n := {n}) (by decide +kernel)
"""
    return out + "\nend Closure\nend H9146\n"


LEAN_HEAD = '''import Machine
import VisitRules
import TM.Fin

/-!
# 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---: the starts of the visit rules are not a closed set

Generated by `py/closure_gaps.py`; do not edit by hand.  (`leg_L_29` was `leg_L_23` in the first rule file, of
10^9 steps, which the script's own table and report still use.)

`leg_L_29` of `VisitRules.lean` is proved for every `v1 v3 v5 v7` and every tape `R` to the right.  With
`v3 = 1`, `v5 = 0`, `v7 = 1` and blank tape to the right its start configuration

    0^inf E> 1 (101)^(v1+2) 0 (10)^3 1 1 (101)^2 0 (10)^3 0^inf

halts, for each of `v1 = 0, 1, 2, 3, 7` (`halts_0` ... `halts_7`, evaluated by Lean's kernel on the list simulator
of `TM/Fin.lean`; `rule_applies` is the rule at that start).  So a set of configurations that holds every instance
of that rule's start is not closed without a halt: a closed set has to restrict the exponents.

Nothing here says that such a configuration is reached from blank tape.
-/

namespace H9146
namespace Closure

open TM

/-- The run of `n` list steps ends in a configuration with no next step. -/
def haltsAt (n : Nat) (c : FCfg St) : Bool :=
  match fsteps n c with
  | some c' => (fstep c').isNone
  | none => false

theorem halts_of_haltsAt {n : Nat} {c : FCfg St} (h : haltsAt n c = true) : Halts trans c.toCfg := by
  unfold haltsAt at h
  cases e : fsteps n c with
  | none => rw [e] at h; cases h
  | some c' =>
    rw [e] at h
    refine ⟨n, c'.toCfg, ?_, ?_⟩
    · rw [FCfg.steps_eq]; show (fsteps n c).map FCfg.toCfg = _; rw [e]; rfl
    · rw [FCfg.step_eq]; show (fstep c').map FCfg.toCfg = _
      have h' : (fstep c').isNone = true := h
      cases e' : fstep c' with
      | none => rfl
      | some d => rw [e'] at h'; cases h'

/-- The start of `leg_L_29 v1 1 0 1 blank`. -/
def ruleStart (v1 : Nat) : Config :=
  ⟨blank, cons true (rep (v1 + 2) [true, false, true] (cons false (rep (1 + 2) [true, false] (cons true (cons true (rep (0 + 2) [true, false, true] (cons false (rep (1 + 2) [true, false] blank)))))))), .E⟩

/-- The rule does apply there: its first 7 v1 + 97 steps are defined. -/
theorem rule_applies (v1 : Nat) : ∃ c, steps (7 * v1 + 6 * 1 + 7 * 0 + 6 * 1 + 85) (ruleStart v1) = some c :=
  ⟨_, leg_L_29 v1 1 0 1 blank⟩
'''


def main():
    res = gaps()
    # steps from the rule's start: the rule's own 7 v1 + 6 v3 + 7 v5 + 6 v7 + 85, then the steps from its end
    halts = sorted((env["v1"], 7 * env["v1"] + 97 + h) for n, _, bad in res if n == "leg_L_29"
                   for env, w, r, h in bad if h is not None)
    if "--lean" in sys.argv:
        sys.stdout.write(lean(halts))
        return
    tot = back = hl = 0
    longest = 0
    for n, tried, bad in res:
        if not bad:
            print(f"{n}: closed on {tried} instances")
            continue
        b = [r for _, _, r, _ in bad if r and r[0] != "halt"]
        h = [x for x in bad if x[3] is not None]
        tot, back, hl = tot + len(bad), back + len(b), hl + len(h)
        longest = max([longest] + [r[1] for r in b])
        print(f"{n}: {len(bad)} of {tried} instances of the end match no start; {len(b)} come back to a start, "
              f"{len(h)} halt within {LIM:,} steps; e.g. {bad[0][1]}")
        for env, w, r, hs in h:
            print(f"    HALT after {hs:,} steps: {env} {w}" + (f" (matches the start of {r[0]} after {r[1]:,})"
                                                              if r and r[0] != "halt" else ""))
    print(f"{sum(1 for _, _, b in res if not b)} of {len(res)} rules closed; {tot} gaps: {back} come back to a "
          f"start (at most {longest:,} steps), {hl} halt")


if __name__ == "__main__":
    main()
