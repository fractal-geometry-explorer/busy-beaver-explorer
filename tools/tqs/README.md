# tqs: Quick_Sim with every move independently checked

`tqs` runs Shawn and Terry Ligocki's `Quick_Sim` (github.com/sligocki/busy-beaver, MIT licence) at a pinned
commit, records every move it makes and every step of every rule proof, and has a separate small checker,
`kernel.py`, re-verify all of it. The checker imports nothing from Quick_Sim. A result is reported as
**`kernel-checked`** only when every move from the start configuration to the result was verified, including
every proved rule that was used (by replaying the rule's proof). Anything the checker cannot follow makes the
run `unchecked`; it never turns into a wrong verdict.

So Quick_Sim does the searching (block size, macro moves, chain moves, rule discovery and proof) and the
kernel is the part to trust: about 800 lines of plain Python (half of it comments) with no dependencies.

| file | what it is |
|---|---|
| `fetch_quicksim.sh` | fetches Quick_Sim at commit `6aa0e127adbf` (3 Dec 2026, the latest) and checks all 128 source files against `quicksim-Code.sha256`; uses the copy in `/mnt/project-files/tools/tqs/` when present; installs `gmpy2`, `protobuf`, `psutil` if missing |
| `kernel.py` | the checker (no Quick_Sim imports) |
| `tqs.py` | the driver: runs Quick_Sim with recording hooks and feeds the kernel |
| `tqs_longrun.py` | chunked runs for hours under `/mnt/project-files/tools/longrun` |
| `../tests/test_tqs.py` | tests (about 3 minutes) |

## Quick start

```sh
tools/tqs/fetch_quicksim.sh                     # once per machine; prints the Code directory
python3 tools/tqs/tqs.py 1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA
```

prints a JSON report; for the BB(5) champion: `"verdict": "HALT"`, `"trust": "kernel-checked"`,
`"steps_exact": "47176870"`, `"nonzeros": "4097"` (cells before the halting transition; the usual Σ = 4098
counts the halting transition as writing a 1).

Options:

| option | meaning |
|---|---|
| `--seconds S` | wall-clock limit (default 60) |
| `-n K`, `--block-size K` | block size (default: Quick_Sim's block finder) |
| `--no-backsymbol` | plain block macro machine (default: back-symbol macro machine, as Quick_Sim) |
| `--start FILE` | start from a configuration instead of the blank tape (format below) |
| `--resume REPORT` | continue from an earlier report's `final_config` (steps are added up) |
| `--stop-steps N` | stop once the checked step count passes N (`1e500` is fine) |
| `--json FILE` | also write the report to FILE |
| `--decider` | end with `result HALTS / NONHALTING / UNKNOWN`; only kernel-checked verdicts count (the format of `holdouts/benchmark/run.py`) |
| `--check none` | Quick_Sim alone, nothing checked (for timing comparisons) |
| `-- OPTS` | passed to Quick_Sim, e.g. `-- --prover-level=2` |

From Python (other tools, notebooks):

```python
import sys; sys.path.insert(0, "tools/tqs")
import tqs
rep = tqs.run("1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA", seconds=30, block_size=2,
              stop_when=lambda state, steps: steps > 10**500)
rep["trust"], rep["verdict"], rep["steps_exact"]
st = rep["_kernel_state"]     # the kernel's own final configuration (kernel.State)
```

`stop_when(state, steps)` is called after every checked move with the kernel's state (`state.halves[0]`,
`state.halves[1]`: lists of `(block, count)` far end first, `state.q`, `state.d`), so a caller can stop at an
event of its own (a run emptied, a shape reached).

## Report fields

| field | meaning |
|---|---|
| `trust` | `kernel-checked` or `unchecked` |
| `verdict` | `HALT`, `INF` (never halts), or `UNDECIDED` (stopped by time or `--stop-steps`) |
| `verdict_reason` | for `INF`: which of the three non-halting arguments (below) |
| `steps_exact`, `steps` | the checked step count (bbchallenge convention: the halting transition is a step) |
| `nonzeros` | at a halt, the nonzero cells before the halting transition |
| `final_config`, `final_config_sha256` | the kernel's final configuration, in the `--start` format |
| `start_config_sha256` | hash of the start configuration (links chunks of a long run) |
| `final_agrees_with_quick_sim` | Quick_Sim's own tape equals the kernel's at the end |
| `rules_proved`, `rules_checked`, `rules_verified`, `rules_failed` | Quick_Sim's rules, and how many the kernel replayed and accepted (rules that were never used are not checked) |
| `kernel_failure` | the first move the kernel refused, and why |
| `quick_sim_result`, `quick_sim_steps` | what Quick_Sim itself says |

## Start configurations

```json
{"left": [["100100", "250"], ["11", "1"]], "state": "B", "dir": "R", "right": [["000110", "1"]]}
```

Both halves are listed **far end first** (so `right` reads from the far right towards the head), each word in
left-to-right order, with a count; the blank ends are implied. The head sits between the halves, about to read
the nearest cell of `right` (`dir: R`) or of `left` (`dir: L`). Every word length must be a multiple of the
block size; a word that is not a single repeated block may be repeated at most 64 times (so write
`100` × 3·10^420 as `100100` × 1.5·10^420 at block size 6). The kernel reads the file itself and checks that
Quick_Sim's starting tape is the same configuration. A report's `final_config` has this format, so runs can be
chained (`--resume`).

## What exactly is checked

The kernel keeps its own copy of the configuration (runs of k-cell blocks, the back symbol as the block behind
the head) and applies Quick_Sim's moves to it:

- **Macro move** (n base steps, n from Quick_Sim): the kernel runs the base machine n steps; the head must end on
  a block boundary.
- **Chain move** over a run w^c in state q: the kernel simulates one crossing of the window (back block B, then
  w); it must leave on the far side in state q with B unchanged, which gives B w^c → s^c B in c·n₁ steps for all
  c ≥ 0.
- **Rule move**: the rule (a Quick_Sim Diff rule: for all x ≥ 0, Start(x) → Start(x + d) in T(x) steps; for a
  limited rule, whatever the rest of the tape is) must have been verified. The kernel matches its own
  configuration against Start, checks that each of the k applications starts with every variable ≥ 0, builds the
  result, and computes the steps as Σ_{j<k} T(x + j·d) in closed form (Faulhaber sums, exact).
- **Rule verification**: the kernel starts from the rule's Start shape with the counts as variables (any
  natural numbers; the unknown rest of the tape for a limited rule, which no move may read), replays the sequence
  of moves Quick_Sim's proof made (macro moves, chain moves, earlier verified rules), and requires the end to be
  Start(x + d) and the summed steps to equal T(x) as polynomials. Every count must be provably ≥ 1 where a block is
  taken from it. This re-checks Quick_Sim's minimum tightening, its constant-block re-proofs and its
  zero-exponent handling independently.
- **Verdicts**: a halt is the kernel reaching an undefined transition at exactly Quick_Sim's step;
  **non-halting** is one of (a) a verified rule that applies forever (no run decreases, and every application
  takes ≥ 1 step), (b) a chain move into the infinite blank end in the same state, (c) a macro move that repeats a
  configuration inside its window.
- Quick_Sim's step count is compared with the kernel's after every move, and Quick_Sim's whole tape with the
  kernel's after each of the first 64 moves, then every 256 moves, and at the end (this comparison is a diagnostic: the kernel's verdicts come from its own tape).

Not supported (the run becomes `unchecked` at that move): Quick_Sim's Iterated (linear and exponential) rules,
counts given as `Exp_Int` towers, and offset block starts. On the 497 open holdouts Quick_Sim proves only Diff
rules (`notes/quicksim-20261204/README.md` in the project files), so this costs nothing there. If a report
fails on an Iterated rule, rerun with `-- --prover-level=2` or `=1`.

What is still trusted: `kernel.py`, the Python interpreter, and the machine text. Quick_Sim is not: a bug in it
can only make the kernel refuse.

## Tests (`tools/tests/test_tqs.py`)

- power sums and series sums against brute force; macro moves against a direct C simulator;
- BB(5): kernel-checked halt at 47,176,870 steps at block sizes 1 to 6, with and without the back symbol;
- four holdouts, stopped after a few seconds: the kernel's tape equals a direct run at the same step;
- starting from a direct run's snapshot (block sizes 1 to 3), and a run in two resumed chunks: equal to a direct
  run;
- **lies**: Quick_Sim is patched to add 1 to a rule's step count, to change a rule's diff, to add 1 to the
  steps of a macro transition, or to write one copy too many in a chain move. The kernel refuses each run. A
  patch that lowers rules' minimums is either refused or, where the lowered rule is still true, gives the right
  answer.

## Results

- Holdouts, default settings, 15 s each: `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` (block size 16, 72 rules, all
  verified) to 2.4·10^47 steps; `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` to 10^2791;
  `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` to 10^5108; `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` to 10^8850,
  all kernel-checked and agreeing with Quick_Sim's own tape at the end.
- The decided benchmark (`holdouts/benchmark/run.py`, 127 machines, 25 s each, `--decider`): all 127 runs
  kernel-checked to the end, 508 of 508 rules used were verified, no wrong verdict, and no verdict at all:
  Quick_Sim closes none of these machines in 25 s (as on the open holdouts, see
  `notes/quicksim-20261204/README.md` in the project files).
- 600 random 4- and 5-state machines (2 to 3 s each): all kernel-checked with a verdict (halts, and the three
  kinds of non-halting); every halt equals a direct run's step count, and no machine called non-halting halts
  within 2·10^7 direct steps.
- Speed: checking costs about a factor 2 (loops in 20 s, default settings: 484k against 1.15M for
  `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`, 397k against 708k for `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA`).

## Limits

Quick_Sim works with one fixed block size, and a run of a word repeated N times is one run only when the block
size is a multiple of the word's length. A tape with huge runs of many different word lengths therefore cannot be
written for it: the tape of `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` (and of PR 93's
partner) at its last counter run has about 1,190 runs of words of lengths 18, 30, ..., 14,262 (12j + 6), each
repeated about 10^420 times, and the least common multiple of those lengths is astronomically large
(`eqv-screen-20261204/followup-pr82-pr93-f10/rp/` in the project files), so neither
Quick_Sim nor tqs can take over that run.

## Word-run rules (`wordproof.py`)

Where a tape needs runs of whole words of different lengths, `wordproof.py` proves a tape rule X -> Y directly:
X and Y are written with literal cells and runs `w^c` (any word w, c a polynomial in parameters that range over
all naturals), and each far end is either arbitrary (`REST`) or blank (`ZERO`). The prover runs the base machine
symbolically from X until the configuration equals Y on a normal form, using only base steps on known cells, the
chain lemma (if `q> P u` reaches `u' q> P` without the head leaving the window P+u, then `q> P u^c` reaches
`u'^c q> P` in c times the steps, for every c >= 0; P is a short literal context carried along, u may be a word
repeated up to 4 times) and case splits v = 0 / v = v+1 on a parameter when a run that may be empty must be
opened. A proof fails if the head reads an unknown cell, the machine halts, or a budget runs out. A proved rule
comes with an exact step count for every case. It uses only the polynomial helpers of `kernel.py`.

`pr82_open_rules.py` applies it to the PR 82 engine's statements for
`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` (run in its mirrored table `1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA`;
a source configuration maps to it by a 1 put in front of the right half and states A, B, C renamed E, B, C):

```sh
python3 tools/tqs/pr82_open_rules.py --sim 30 \
  --against /mnt/project-files/eqv-screen-20261204/followup-pr82-pr93-f10/pr82-engine/
```

`--against` checks the statements in the script against the engine's own `rules.py` and `scans.py` at random
parameter values; `--sim N` runs N direct simulations per rule from random far parts and checks that Y is reached
in exactly the proved number of steps. Result (4 December 2026): all 21 macro rules and all 6 scans are proved
for all parameter values (n, m, b >= 0, k >= 1), and every step count agrees with direct simulation:

| rule | steps | rule | steps | rule | steps |
|---|---|---|---|---|---|
| right | 10n+5 | turnJ | 10 (b=0), 12b+10 (b>=1) | paired | 10n+6k+5 |
| left | 2n+7 | finishP | 2b+25 | emptyR | 17 |
| blank | 17 | defect0 | 12m+67 | collide | 67 |
| even | 12n+29 | defect1 | 12m+65 | pairR | 24n+116 |
| restart | 12b+16 | defect2 | 2n+22m+72 | scanR | 10n |
| overflow2 | 16b+129 | defect_blank0 | 25 | scanB, scanC | 2n |
| overflow1 | 22n+75 (b=0), 22n+4b+75 (b>=1) | defect_blankS | 2n+27 | scanPair | 6n |
| collision | 20 | leftJ | 2n+3 | ones, ones2_1 | n, 2n |
| turnB | 10n+9 | | | | |

Tests: `python3 tools/tests/test_wordproof.py` (5 seconds) checks the normal form against random expansions,
proves all 27 rules with direct-simulation checks, and makes sure wrong targets (another state, one flipped cell,
one more copy of a run) and machines with one transition changed are not proved.

## Long runs

Runs over 30 minutes go through the project's longrun tool (read `/mnt/project-files/notes/long-runs.md`).
`tqs_longrun.py` follows its checkpoint contract: each chunk (default 10 minutes) is a full checked run started
from the previous chunk's `final_config`, the checkpoint is the last report, and the reports form a hash chain
(`resumed_from_sha256` = previous `final_config_sha256`). Rules are re-proved in each chunk.

```sh
L=/mnt/project-files/tools/longrun/longrun.py
M=1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA
python3 $L init $M-tqs --title "tqs run of $M" --machine $M --owner "<your thread title>" \
  --src tools/tqs/tqs_longrun.py --src tools/tqs/tqs.py --src tools/tqs/kernel.py \
  --src tools/tqs/fetch_quicksim.sh --src tools/tqs/quicksim-Code.sha256 \
  --run "sh fetch_quicksim.sh >/dev/null && python3 tqs_longrun.py $M --block-size 2 --stop-steps 1e100000"
```

Add `--start start.json` (and `--src start.json`) to start from a given tape.
