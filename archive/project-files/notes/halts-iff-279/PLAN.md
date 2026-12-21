# Halts-iff for 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC (bbchallenge 279): handoff, 4 Dec 2026

Status: item 10 of next-30-20261204.md is done for four machines (PR 762: new halts_iff for
1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE, "reduced" cryptid standing for it, 1RB1LA_1LC0RE_..._---0LA and
the 74982/132695 event pair). 279 is the one left, and it is a research job, not a formalisation job.

## Why it is not a quick port
- The rule table in its README is *learned* (py/rls.py, 2,184 learned shapes with residues to 10^25 steps), not
  derived. Lean has only the local rules (grow, eat, marker1) and the halting tails (Halt.lean).
- Run-outs of the first counter create two or three new counters (runlist.py exhaust), so the tail is an
  unbounded list `3^X s 3^k1 s 3^k2 ... 1` with separators s in {0,2,4}. A halts-iff needs a rule for *every* list,
  i.e. a recursive sweep function on lists proved by induction, as `sweep` in
  holdouts/1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE/lean/Macro.lean (template: visit, cascade, scan_reach; and
  HaltIff.lean there for the converse, with a `Good` invariant for shapes that cannot arise).
- The head's motion over the counters is not a simple pass: see `python3 tr.py 3 2 2 2 2 3 3 3 3 3 3 3 3 3 3 0 3 3 3 3 1`
  (separator-crossing trace; zigzags in B/A over 3s, C/E bounce passes, a deep excursion into the last counter).

## Suggested route
1. With tr.py, classify the head's behaviour per (state, direction) on entering a run of 3s, a separator 0/2/4,
   a marker 1/5 and the final 1. Aim for a small transducer over runs (like 74982's carry automaton).
2. Write the visit map as a recursive function on (n, p, front, counter list), check it against sim.py on every visit
   to 3e9 steps (runlist.py check has the reference data path) and on random lists.
3. Prove per-run crossing lemmas with bbtools.symtm (it already proved grow/eat/marker1/tail), then the list
   induction by hand, then the converse (every failure of the function is a halt: Halt.lean's two tails).
Cost estimate: several days. Tools here: sim.py (visit-to-visit on run lists), tr.py (separator trace).
