# Item 23 (brainstorm 14 Dec): the bouncer-counter / nested-counter "regular" pair — first pass

Thread "Prove the bouncer and nested counter pair", 14 December 2026. Neither machine decided. Scripts here.

Note: the brainstorm said these had "no structural attempt"; both READMEs already hold big structural work
(78977: stack map phi in Lean with uncovered small cases; 130302: Lean block rules + symbolic unit engine to 1.37e15).

## 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD (and its three same-table twins)

Goal tried: the "all words" statement (any left tape, head at the right end in the excursion state, blank right:
never halts), which would settle all four machines of the table at once.

- Pushdown abstraction with the blank (written) side exact and the left tape cut to K cells (`pds.py` with
  INFBLANK: popping the wall re-pushes a blank cell; `run.py`): a halt is reachable for K = 2..14, every start state.
  Mirror (left side exact, any word; `run2.py`): halt reachable K = 2..12. Same failure mode as the README's.
- Exact frontier search (`front.py`, 116343 naming, start A): the situations when the head first reads a new
  left cell grow by ~1.34x per depth (68,372 at depth 40); none halts to depth 40. To depth ~14 the right tape at
  such moments is exactly B: (01|001)*, C: 1(01|001)*, E: 0(01|001)*; deeper ones also contain 0001.
- Exhaustive configurations to depth 30 (`tree.py`, 290,032 configs): two adjacent 1s on the right of the head only
  ever occur at the very front (B1 with right `011..`, C0 `011..`, C1 `11..`, D0 `11..`, E0 `0011..`), never
  buried; a halt needs a buried `0011`. The (left, right) pairs per state are far from a product set.
- DFA learned from those configurations (suffix-signature learner, `learn.py`) and an exact closure checker for
  "any left tape, END resets" (`check.py`): 25 to 50 closure failures for every size tried (82..231 states); does not
  converge. Consistent with the README's "n + 2j" counting relation.

## 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF

- 3e8 steps (`sim.c`, `ev.c`): B on a 1 only ever has a 0-run of length 0,1,3,5,7 (or the big blank) on its left;
  even internal 0-runs appear only right next to the head during the erasing F pass (gaps 2,4,6,8 at offsets -1..-8).
- "Every 0-run away from the head is odd" + learned k-grams (`kp0.cpp` = kgram_parity_ctl with ZERO_ONLY=1, parity
  only on 0-runs): not closed for K/k = 4/6..8/12, from blank or seeded at step 2e8, end zones 0..300/0..40.
  Failures: unseen k-grams, then an even run pushed into the left side (the growing erased gap of an F pass is
  longer than the window).
- Caveat for any parity invariant: the README's nested-counter run (step 1.37e15) leaves blank stretches of
  2,464, 9,880, ... cells (even) inside the tape, so an invariant must allow "odd or large" gaps, not just odd.

## Assessment

Both are harder than the brainstorm's 2-3 days each suggests; the generic regular-invariant routes are now tried
in several forms with no closure. What could still work: for 78977, an induction over the frontier map with
blocks as parameters (the README's "all words" plan); for 130302, symbolic round rules for the crush/overflow
events (README) before any invariant.
