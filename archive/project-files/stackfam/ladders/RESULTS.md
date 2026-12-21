# Stack-ladder family: results (worker "ladders", 3-4 December 2026)

Common finding: every DeepMind `HasStackReduction` file of this family (cryptids PR 58, `StackReduction/M_*.lean`)
encodes the tape as a stack of 1-runs separated by single 0s (one machine `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`
uses `0` / `00` separators) and moves **one block per reduced step**, between 4 or 5 modes. None contains an era rule,
a hub theorem or a `*_halts` theorem; `HasOddSentinel` (`1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`) is not a closed
invariant (the same file proves a sentinel configuration that halts in 3 macro steps). So the era skips had to come
from the per-machine work already in the repo; where such work existed it was extended.

No halt found. No proof of non-halting.

| machine | rule T / era used | reached now | before | verdict / lead |
|---|---|---|---|---|
| 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB | Lean event map (split m -> m/4 left, 3m/4 right; odd m-2; fold x3/2 at the left end; ...) + new odd-chain era skip, C+GMP | **10^132533 steps native (Lean, 30M events); 10^316447 trusted (C, 71.6M events)** | 10^13275 native | open; Collatz-like map; longrun job to 10^1,000,000 registered |
| 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB | digit list, simple phase [1,D,n+1] -> [1,2,D,n]; resets | 6.2e15 steps (rsim, heuristic) | 1.69e15 | open; new lead: resets are ternary odometers (blocks (011)^(3^k-1), three level-k blocks merge into one level-k+1) -> H2 |
| 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF | 1-run stack, modes BL/AL/DL/DR, no eras | 5.05e12 steps (rleaccel 6b, trusted) | 4.27e12 | open; irregular right end; HasOddSentinel is no shield |
| 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF | 1-run stack, modes BR/FL/AR/FL_0, no eras | 1.5e11 steps (plain C, trusted) | 1e9 | open; rleaccel useless (10^7.35 in its probe), irregular word |
| 1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC | Lean event system (carry automaton, end events) | unchanged (7.1e15 trusted; first end event at ~2e20 proved) | same | open; next end event ~2^(2.5e9) sweeps away: not reachable by era skipping; needs the automaton-group question |
| 1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC (E1 sibling of the above) | same event system, mirrored | unchanged (1e16 trusted, 8 overflows) | same | open; next overflow ~2^(1.3e5) sweeps away |
| 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA | transfer + doubling chain (Lean), rest undecoded | 1.92e14 steps (rleaccel 4b, 258 proved cycle rules, trusted) | 7.3e12 in repo | open; phase ends steered by undecoded junk |
| 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD (E1 sibling of the above) | rounds (Lean) + phases | unchanged (1.84e14) | same | open (not rerun: same accelerator, same limits) |

## Per machine

### 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB (bbchallenge 134427)
- T: the exact event map of `lean/Events.lean` (anchors `Y 1^m C> 0 1^c Z`; events split, odd, fold, shift, two,
  zero, one, oneE/oneO, zeroE/zeroO, and the carrier `arr`). Halting <=> the orbit reaches an unmodelled anchor
  (`events_forever`, `halts_iff`).
- New era skip: a chain of `odd` events (m odd, gap g of 0s left of the block) is applied at once, k = min(g, (m-1)/2).
- Validation: `py/evmap.py validate 3e7` (337 event states = plain machine tapes); C = Python at 1e5, 4e5+1, 1e6+3
  events; at 2,999,995 events the right block has 13,275.7 digits, matching Lean's `no_halt_native`.
- Ran: 71,642,514 events (3,168,847 folds) in 24 min, right block 10^316447 -> no halt in 10^316447 steps (trusted).
  Digits grow linearly in events (about 23 events per fold, x1.5 per fold), time quadratically.
- Lean added: `lean/Far2.lean` (`no_halt_native_far`: no halt in 10^132533 steps, 30,000,000 events,
  native_decide, about 9 min; run by `lean/check_far.sh`, kept out of the quick `check.sh`).
- Event statistics: zeroE and oneE never occur, oneO once, `arr` passes a block once; the orbit lives on
  zero/split/odd/two/shift/one/fold.
- Longrun: job `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB-evmap-far` (registered, NOT run), seeded from the
  10^316447 checkpoint, target log10(c) >= 1,000,000 (about 4 CPU hours); stops with RESULT on an unmodelled anchor.
- Open: whether the map runs for ever (residues mod 4 under x3/4, x3/2).

### 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB (bbchallenge 140963)
- T (DeepMind): 1-run stack, modes A, B, D, F, one block per step. Era used: the existing `rsim.py` trip jumps.
- Ran: 20 min, no halt to 6,202,638,486,147,219 steps (heuristic, as the earlier 1.69e15 claim: jumps validated, not proved).
- New structure (observed): during resets the tape is blocks `0 1 0 1^4 (0 1 1)^n` with n = 3^k - 1 (2, 8, 26, ...,
  531440); a front moving left merges three level-k blocks into one level-(k+1) block. A reset is a base-3 carry:
  H2 (level tower) is the right tool, not closed-form quadratic eras.
- Files: README.md section, status.json claims; snapshots `rsim140963.jsonl` here.

### 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF (bbchallenge 147101)
- T (DeepMind): 1-run stack, modes BL, AL, DL, DR. `HasOddSentinel` blocks halting branches only locally; the file's
  own `counterexample_BL_0_sentinel_one_halts` shows it is not closed.
- Ran: rleaccel 6b 20 min: 18,050,000,000 macro steps, 5,053,967,594,713 steps, no halt, no cycle rules learned.
- Open: the irregular right end; no era found.

### 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF (bbchallenge 8646)
- T (DeepMind): 1-run stack, modes BR, FL, AR, FL_0. rleaccel probe reaches only 10^7.35 steps (irregular word).
- Ran: plain `tmrun` 1.5e11 steps, no halt (1,274,245 ones).

### 1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC (74982) and its E1 sibling 1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC
- Already reduced in Lean to an event system (carry automaton on the counter digits, end events: set, extend,
  convert, halt). The next end event is ~2^(2.5e9) (resp. ~2^(1.3e5)) sweeps away, so no simulator with
  closed-form eras can reach it; the question is which automaton state the carry ends in (automaton group
  a = (e, b)s, b = (a, c)s, c = (c, a) on an almost periodic string). Nothing new run; files unchanged.

### 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA (49956) and its E1 sibling 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD
- Eras known (Lean): the transfer / rounds (P, Q) -> (P-2, Q+2) and the doubling chain x -> 2x+12. Phase ends are
  steered by an undecoded junk word.
- Ran 49956: rleaccel 4b 20 min: 192,033,068,474,630 steps, no halt (258 proved cycle rules, 442 jumps).
- Sibling not rerun (1.84e14 already, same accelerator).

## Changed / new files (repo paths; mirrored under holdouts/ here)
- holdouts/1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB/: c/evmap.c (new), py/evmap.py (new), lean/Far2.lean (new),
  lean/check_far.sh (new), README.md, status.json
- holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/: README.md, status.json
- holdouts/1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF/: README.md, status.json
- holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/: README.md, status.json
- holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/: README.md, status.json
- Logs here: evmap134_run1.log, rsim140963.jsonl, rle147101.txt, rle49956.txt, tm8646.txt; seed134/ (checkpoint).
