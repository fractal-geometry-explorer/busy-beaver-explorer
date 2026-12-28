# 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---

bbchallenge id 65140. G12 holdout, family: G12 word-and-counter family 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?---. Word map phi twice per counter step and the anomaly proved in Lean for all parameters; the word-and-gap pattern alone is not invariant (a short Q configuration halts, Lean); non-halting hinges on a race between the word and the collision cascade; open. Added 12 Nov: 15 more Lean rules (this machine's one-unit anomaly, some collisions) and a partial macro map; 5 of 290 simulated collisions follow a proved rule. Added 22 Nov: the complete macro map (closed forms plus a checked simulation of the other irregular steps); Lean: if it never fails from step 27 the machine never halts.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 1RE |
| C | 0LD | 0LC |
| D | 1RD | 0RB |
| E | 1RA | 0RB |
| F | 1RA | --- |

## Status

**The question is open.** Lean (kernel) proves the six regular macro steps and the two main shapes of the anomaly for all parameter values, and no halt in the first 10,000 steps (10^7 with `native_decide`). Lean also shows that the pattern of the word and of the gaps is not an invariant by itself: a short Q configuration of the same form halts after 190 steps. Non-halting therefore depends on sizes: every collision cascade must end before the word runs out. In the simulated run this race is lost 4 times without a halt. **Update, 12 November.** Lean now also proves this machine's own form of the anomaly with a one-unit counter, 6 collision rules, and a partial macro map (a function from one word-and-counter configuration to the next, proved to be followed by the machine wherever it is defined). The map is far from complete: of the 290 collisions in the simulated run, 5 follow a proved rule. For the sister machine 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC--- the map is complete; here the collisions have many more cases, and they keep a misaligned gap alive instead of clearing it. **Update, 22 November.** The macro map is now complete. Where no proved closed form applies, a checked cell-by-cell simulation of the irregular stretch takes over, and Lean proves: if this map can be applied for ever from the configuration at step 27, the machine never halts. That is the reduction already proved for the sister machine 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---, so all six machines of the family are now questions about one map each, with the same regular part. The map does not fail in 10^7 steps (Lean, compiled evaluation) nor at any of 300 anomalies and collisions of the accelerated run, of which 14 are proved closed forms and 286 simulated stretches. **Update, 22 November (later).** The simulated stretches are gone. A symbolic case split of every collision and of the one-unit anomaly gives 711 tape rules (739 since 7 December), each proved in Lean for all values of its parameters, and with them a closed-form map `bstep` with no simulation. Here the split has to include the word: a collision that meets a misaligned gap of 1 cell reads back into the last blocks of the word (six shapes of the word's end), and a second misaligned gap right behind the first gives 4 halting patterns. The race invariant of the sisters (at most one misaligned gap pending) does not hold for this machine: in the run from blank tape an anomaly starts 4 times while a gap is still pending. Lean proves a weaker invariant instead: the word stays valid and at most two misaligned gaps are pending at every step, except at a lost race (an anomaly while two gaps are pending, the one-unit anomaly while one is pending, or a collision in one of the 4 halting patterns). So the machine never halts unless some race on the orbit of `bstep` from step 27 is lost. In 10^6 steps of `bstep` no race is lost (Lean, compiled evaluation); along them at most two gaps are pending. **Update, 7 December.** The map now also covers the one-unit anomaly while one misaligned gap of length 3q+1 is pending (739 rules). Before this, about 10% of the starting configurations with B = 3 to 8 ended at such an anomaly; now a lost race on these starts occurs only where the machine really halts. **Update, 7 December (later).** The race is now reduced to two exceptional patterns. An invariant with a fuel bound (a counter that counts each pending gap of length 3q+1 as a bit) holds at step 27, rules out a lost race and is kept by every step of `bstep` except at two kinds of configuration (`Xc`: an anomaly next with one pending gap of length 3q, or a one-block word meeting a gap of 3q+1 at its last bit; `Xc3`: a collision on a gap of 1 at the end of a word `[3, x]` with too much fuel). So the machine never halts unless the orbit of `bstep` from step 27 reaches one of them (Lean, kernel; 478 cases). This is the same kind of orbit question as for the five sister machines.

### Lean, kernel

- **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)
- **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)
- **The six regular Q-steps.** From `W 0 1^(3a) B>0 R` the machine reaches the next Q configuration after a step count linear in the parameters, in each of the six cases (last block `2j+5`, 3, or a 1 after `2i+1`; counter low part `a+2`, or one unit then `t` gaps of 2): shift rules generated by `bbtools.symtm.prove`. (`q_big_wide` … `q_one_unit`, `lean/Rules.lean`)
- **Q-step = φ twice, counter plus one.** The same six steps restated on Q configurations `qc W a P T`: the word goes to `phi (phi W)` (phi defined on lists) and the counter's low part and gaps update as a binary counter. (`qstep_big_wide` … `qstep_one_unit`, `lean/Macro.lean`)
- **The anomaly, exactly.** When the word has run out the machine rewrites it in one sweep, for every value of the parameters and every tape beyond: from `1^(2c+2) 0 1^(3(a+1)) B>0 R` (blank to the left) it reaches `1^2 (0 1)^c 0 1^3 B>0 0^(3a) 1 R`, one cell further left, in `3a+8c+17` steps; from the word `1^(2c+2) 0 1` with `a+2` units it reaches the word `2 1…1 3` with a gap of `3a+1` in `3a+8c+46` steps. The new gap is the misaligned one (not of the form `3p+2`). (`anom_one`, `anom_two` and `anomaly_one`, `anomaly_two`, `lean/Transients.lean`)
- **The word-and-gap pattern is not an invariant.** From the Q configuration `1^2 0 1^3 0 1^3 B>0` (a valid word `2 3`, a one-unit counter, no gaps, blank tape) the machine halts at step 190. Its word is so short that it runs out a second time before the misaligned gap made by the first anomaly is cleared; the second anomaly leaves gaps of 1 and 0 in a row, and the collision on them halts. So no proof can use only the shape of the word and of the gaps (even/odd blocks, gaps ≡ 2 mod 3): it has to carry the sizes. (`qc_short_halts`, `lean/Transients.lean`)
- **Pieces of the irregular steps.** Five rules that hold for all six machines of the family and for every value of the parameters: the head rewrites the end of the word as φ applied twice and comes back, without reading the tape on either side (3 shapes of the word's end); and the way a regular step with a one-unit low part ends (next gap at least 3 cells, or blank tape). (`wp_big`, `wp_three`, `wp_one`, `aph_unit`, `aph_unit_blank`, `lean/Collide.lean`)
- **The anomaly with a one-unit counter, for this machine.** Word a block `2c+4` and a single 1, counter low part one unit followed by `t` gaps of length 2 and a gap of at least 3 cells or blank tape (4 rules): the new word is `2 1…1 5` (`c` ones) with one unit, the short gaps merge into one gap of `3t+1` cells, and the gap behind loses 3. This step passes an F event, so it differs between the six machines. These rules are statements about tapes; they are not yet part of the macro map below. (`anomx_*`, `lean/Collide.lean` (generated by `py/gen_collide.py` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---))
- **Some collisions.** A collision starts with the counter's low part one unit, then `t` gaps of length 2, then a misaligned gap of 0 or 1 cells. Three cases, each with a next gap of at least 5 cells or blank tape (6 rules): `t` even, misaligned gap 0, no gap of 2 behind (a block 3 is appended, the next gap loses 5 cells); `t` even, gap 0, one gap of 2 behind (a block 5, the next gap loses 4); `t` odd, gap 0, none behind (three single 1s, the next gap loses 4). In each the word first takes its double step, its last block grows by 2 and `3t/2` single 1s are appended; the counter restarts from one unit. Proved for every value of the parameters and any tape to the left. (`coll_*`, `lean/Collide.lean`; restated as `zcoll_*` in `lean/CollideQ.lean`)
- **A partial macro map.** A function `astep` that sends a word-and-counter configuration (word, low part, list of gap lengths) to the next one. It is defined for the regular steps, for the anomaly when the low part is wide enough, and for the collisions above; elsewhere it answers ‘no rule’. Lean proves that wherever it is defined the machine really goes from the first configuration to the second, in at least 17 steps. It does not cover the anomaly with a one-unit counter, and the very first configuration of the run from blank tape (step 27) is one, so on its own this map cannot follow the run from the start; `mstep` (next item) completes it. (`astep`, `astep_sound`, `lean/Full.lean` (generated by `py/gen_full.py` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---); notation in `lean/Abstract.lean`)
- **The complete macro map, and non-halting reduced to it.** `mstep` sends every word-and-counter configuration to the next one: by the closed form of `astep` where one applies, and otherwise by `tstep`, which writes the configuration as a finite tape, runs the machine on it cell by cell until the next configuration of the same form (at most 10^8 steps), reads that configuration back and checks that its tape is the one the machine reached. Only the check is trusted, so the reading-back code needs no proof. Lean proves that each step of `mstep` is taken by the machine, and: if `mstep` can be applied any number of times starting from the configuration reached at step 27, the machine never halts. As for the sister machine 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---, the halting question is now a question about one function on lists of numbers; here part of that function is a bounded simulation rather than a formula. (`tstep_sound`, `mstep_sound`, `not_halts_of_mrun`, `lean/Sim.lean` (generated by `py/gen_sim.py` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---))
- **The irregular steps as general rules, and halting needs a lost race.** Every collision (counter low part one unit, `t` gaps of 2, a misaligned gap of 0 or 1) and the anomaly with a one-unit counter, split by the gaps behind and, where the collision reads back into it, by the end of the word, into 739 cases, each a tape rule for all parameter values; with them a closed-form macro map `bstep` with no simulation. `bstep` is defined on every configuration with a valid word, a counter of at least 1 and at most two misaligned gaps, and keeps these, unless the race is lost: an anomaly while two misaligned gaps are pending, the anomaly with a one-unit counter while two gaps are pending or the one pending gap is a multiple of 3, or a collision in one of 4 halting patterns (a gap 0 right behind the colliding gap). So if no configuration on the orbit of `bstep` from step 27 is a lost race, the machine never halts. (`xr_*`, `lean/XRules.lean`, `lean/XRules2.lean`; `bstep_sound`, `lean/XMap.lean`; `inv_step`, `not_halts_of_races`, `lean/XRace.lean` (generated by `py/gen_xmap2.py` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---))

- **The race reduced to two exceptional patterns.** The invariant `J` of the sister machines (at most one pending misaligned gap) cannot hold here, because this machine loses races without halting. `J3` allows two pending misaligned gaps, bounds the word's number N(W) and the counter's value against their positions, and adds a fuel bound: a counter `vh` that counts each pending gap of length 3q+1 as one more bit, so that N(W) + 2·vh does not grow while such a gap drifts up through the counter (`F1c`). `J3` holds at step 27, rules out a lost race, and is kept by every step of `bstep` except at two kinds of configuration: `Xc`, where an anomaly comes next while one misaligned gap of length 3q is pending (or a one-block word meets one pending gap of 3q+1 at exactly its last bit), and `Xc3`, a collision on a gap of 1 at the end of a word `[3, x]` with more fuel than the word can absorb. So **the machine never halts unless the orbit of `bstep` from step 27 reaches `Xc` or `Xc3`**. The proof checks 478 cases of the collisions and of the one-unit anomaly, one lemma each, generated from the case split of `XRace.lean` and closed by a small tactic (`pow_facts`) that relates the powers of two in each case. (`J3`, `Xe`, `J3_step`, `J3_start`, `not_halts_of_no_exception`, `lean/Step3y.lean`; the fuel counter in `lean/Fuel.lean`; the cases in `lean/Rows*.lean` (generated by `py/gen_all_rows.sh`))

### Lean, native_decide

- **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)
- **10^7 steps of the complete map.** The complete macro map is applied 10^7 times from the step-27 configuration by compiled evaluation and never fails; 18 of these steps are simulated stretches, the rest proved closed forms. (With the theorem above the machine does not halt in its first 27 + 10^7 steps; the true count is far larger, since a regular step takes at least 33.) (`mrun_native`, `blank_runs_mmacro`, `lean/Bound.lean`)
- **No lost race in 10^6 steps of `bstep`.** From the step-27 configuration the closed-form map `bstep` is applied 10^6 times by compiled evaluation; it is always defined and no configuration is a lost race. This is evidence, not a proof: the orbit is infinite. (`races_native`, `lean/Races.lean`)
- **The rounds, from the table of the machine (28 December 2026).** Between two moments when the left counter is 0 the machine does one round, and `next` computes it from three data: the kind of the top digit of the right counter (in its place, one cell too low, two cells too low), the length L of the left counter, and the value of the right one. Every size condition is checked, so where `next` gives a state the machine really gets there. (`next_ok`, `lean/Rounds.lean`; the moves behind it in `lean/RoundMap.lean`)
- **No halt in the first 2^118,000 steps** (more than 10^35,521). 80,000 rounds of the closed-form map `bstep`, each a jump over all regular steps up to the next anomaly or collision and one step of the map, evaluated by compiled code in 25 minutes. The jump is proved in the kernel. (`no_halt_long`, `lean/LongRun.lean`, `lean/check_long.sh`)
- **No halt in the first 10^(10^3000) steps (28 December 2026).** 12,352 rounds from the state at step 3,002, on numbers written as runs of equal digits, evaluated by compiled code in about 2 minutes. (`no_halt_far`, `lean/RoundsRun.lean`, `lean/check_rounds.sh`)

### Trusted computation (C/Python, tested)

- **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 173 cells have been visited and 94 of them hold a 1. (`holdouts/triage.json`)
- **No halt in the first 2·10^10 steps.** A direct C run (`c/fevents.c` of the family folder) reaches 2·10^10 steps; it has 19 F events (A reading 1), each followed by a 0. (`py/validate.py events` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **Accelerated simulator agrees with direct runs.** `py/hyb.py` reproduces every F-event time of the direct run up to 2·10^10 steps, and 3 direct runs of 3·10^8 steps from random mid-phase Q events end where it predicts (for the first machine of the family, also 64,065 consecutive Q events of one phase and 11 more mid-phase checks). (`py/validate.py`, `py/hyb.py` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **300 transients without a halt.** The accelerated simulator runs 300 anomalies and collisions from blank tape, up to about 2^422 steps and a tape 972 cells wide, with no halt. (`python3 py/hyb.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 300` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **1,391 transients without a halt.** The same accelerated simulator, run longer (10 December 2026): 1,391 anomalies and collisions from blank tape, up to about 2^3041 steps and a tape 6,078 cells wide, with no halt (stopped by its 28-minute time limit after transient 1,391). From transient 794 on, every transient is a collision with a one-unit counter that lengthens the next gap by 3 cells (597 in a row when the run stopped), each simulated cell by cell, so the run advanced slowly there. (`python3 py/hyb.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 3000` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---; logs in the project files, `accel51/g12hyb/`)
- **Shapes of the irregular phases.** In 300 transients of the accelerated run: all 290 collisions start with the counter's low part one unit, then only gaps of length 2, then a misaligned gap of length 0 (10) or 1 (280); all 10 anomalies start from the word `[x]` or `[x, 1]`, 4 of them with a misaligned gap still pending. (`python3 py/phases.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 300` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **The race.** Over 9 epochs (anomaly to anomaly) the collision cascade ends at most 2^126 steps after the anomaly, while the epoch lasts up to 2^314 steps; the smallest margin is 0.3 bits, and 4 epochs end with a gap still pending (the race is lost), without a halt. (`python3 py/phases.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 300` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **Which counter values lose the race.** From each anomaly configuration with word size B = 4 to 6 (the word `[2B+2]` or `[2B, 1]`) and every counter with aligned gaps (2^B − 1 values each), the accelerated simulator runs 8 anomalies further. Only these counter values halt: the value 2^(B−1) at `[2B+2]` for every B; 101 (binary) at `[10]`; 1 at `[14]`. Every other counter value wins all its races. So the race is not won by a margin at every counter: one exact value per word size loses. For 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---, where Lean reduces non-halting to never meeting the value 2^(B−1) (`lean/Cascade.lean` there), the open part is an orbit condition; the same is to be expected here. (`python3 py/cascade_epochs.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 4 6` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **Coverage of the proved rules.** In 300 anomalies and collisions of the accelerated run from blank tape, 5 of the 290 collisions and all anomalies with a wide low part are instances of the partial macro map, and the map gives exactly the simulated result each time; 285 collisions and the 1 anomalies with a one-unit counter are outside it. (`python3 py/coverage.py` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **The complete map follows the accelerated run.** Along the accelerated run from blank tape, the configuration before each of the 300 anomalies and collisions was given to Lean’s `mstep` (evaluated by `lean --run`). It never fails, and its answer is the configuration that the cell-by-cell simulation reaches, every time: 14 times by a closed form, 286 times by a simulated stretch. (`python3 py/check_mstep.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- run 300` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)

### Heuristic (observed, not proved)

- **Growth shape: exp/fixed.** Left of the start, the visited part of the tape stopped growing in the second half of the run (bounded so far, or growing so slowly that no record fell in the last half). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a counter or of a Collatz-like map whose values are written on the tape (fitted exponent 0.032). (`tools/py/bbtools/triage.py`)
- **How the other collisions differ.** With a long next gap, `t` odd, misaligned gap 0 and `U` ≥ 1 gaps of 2 behind is also uniform (blocks 3 and 1 appended, the short gaps merge into a gap of `3U−2` cells, the next gap loses 3). In all other cases (misaligned gap 1; `t` even with two or more gaps of 2 behind) the word is rewritten further left, so the collision is not of the form ‘append blocks to the word’ at all. This machine is the furthest from the 0LC machine: only 5 of its 290 simulated collisions follow a proved rule. Found by simulating each case for a few sizes; not proved. (`python3 py/collision_table.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---)
- **Gap alignment.** In every run the gaps after the first misaligned gap have length ≡ 2 (mod 3), at least 2, except that the last one, next to the blank tape, can be ≡ 1 (mod 3) (28 of 300 transients). The halting patterns of the collisions that we found need a gap of length 0 there. (observed over all simulated transients; not proved)

### Open

- **Does it halt from blank tape?.** Not known. By `not_halts_of_no_exception` it is enough that the orbit of `bstep` from step 27 never reaches `Xc` or `Xc3` (an anomaly with one pending gap of length 3q, a one-block word meeting a pending gap of 3q+1 at its last bit, or a word-end collision on a gap of 1 with too much fuel). These are exact coincidences of the counter's low digits with the word's size, like the value 2^(B−1) for the five sister machines; turning the heuristic that they become rarer as the word grows into a proof is a Collatz-type question.

## How it works

### A word and a counter

This machine is one of six G12 holdouts that share every transition except two: A1 (`0RF` or `1RF`) and F0. Here A1 is `1RF` and F0 is `1RA`. Both are used only at an F event, when state A reads a 1, which is rare (see the last section). Everything else is the same for the six machines, and so is this page up to that point.

Most of the time the tape reads `W 0 1^(3a) B>0 R`. We call this a Q configuration. `W` is a word: blocks of 1s separated by single 0s, with a blank tape to its left. The first block is even and every later block is odd. `R` is a run of gaps `0^(3p+2) 1`. The run of `3a` ones before the head and the gaps together hold a binary counter: `a` and the gap sizes `p` are its digits, read in parts. The head stays between the word and the counter. It goes left and rewrites the end of the word, then goes right and adds one to the counter.

On the word the machine applies a fixed map `φ`. It removes the last block `b`, adds 2 to the block before it, and appends `(b−1)/2` blocks of a single 1. The total width stays the same. Applying it repeatedly, a word with blocks `2 3 1 5` goes like this:

| word (blocks) | tape |
|---|---|
| `2 3 1 5` | `1^2 0 1^3 0 1 0 1^5` |
| `2 3 3 1 1` | `1^2 0 1^3 0 1^3 0 1 0 1` |
| `2 3 3 3` | `1^2 0 1^3 0 1^3 0 1^3` |
| `2 3 5 1` | `1^2 0 1^3 0 1^5 0 1` |
| `2 3 7` | `1^2 0 1^3 0 1^7` |

Repeated `φ` carries every block into the first one: the word eventually becomes a single block. The number of steps this takes is exactly `N(W) = Σi≥2 2^(Si−1)/2`, where `Si` is the width of the word from block `i` to the end. So `φ` is itself a counter, written in a mixed radix.

### One Q-step: φ twice, the counter plus one

From one Q configuration to the next, the machine applies `φ` twice to the word and adds one to the counter. The step count is a linear function of the parameters. The step depends only on the last one or two blocks of the word (a last block of `2j+5`, a last block of 3, or a last 1 after an odd block) and on the lowest part of the counter (at least two units, or one unit followed by `t` gaps of length 2). That gives six cases.

| word ends | counter | steps |
|---|---|---|
| `1^(2j+5)` | `a+2 ≥ 2` | `3a + 8j + 41` |
| `1^(2j+5)` | one unit, `t` short gaps | `8j + 3t + 41` |
| `1^3` | `a+2` | `3a + 33` |
| `1^3` | one unit, `t` | `3t + 33` |
| `1^(2i+1) 0 1` | `a+2` | `3a + 8i + 33` |
| `1^(2i+1) 0 1` | one unit, `t` | `8i + 3t + 33` |

All six are Lean theorems checked by the kernel, for every value of the parameters and every tape beyond. `lean/Rules.lean` states them as shift rules. `lean/Macro.lean` restates them on Q configurations `qc W a P T`, with `φ` defined as a Lean function on lists, for example `qstep_big_wide`.

### Long cycles, anomalies and collisions

Between Q events the counter climbs. When it overflows, the run of ones `1^(3k)` gets longer by one unit and the counter starts again from zero. A full cycle with counter length `k` applies `φ` about 2^k times, and each extra unit roughly doubles the time. That is why the right side of the tape grows like the logarithm of the step count.

The regular Q-steps break down in two ways, called transients. An anomaly happens when the word has become a single block: `φ` has nothing left to carry, and the block restarts as `2 1 1 …` one cell further left. A collision happens when the counter overflows into a gap that is too short. The accelerated simulator `py/hyb.py` (in the folder of 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---) jumps over regular stretches with the closed forms above and runs every transient cell by cell. It agrees with direct simulation on every F event up to 2·10^10 steps, and on direct runs of 3·10^8 steps from Q events picked at random in the middle of phases.

For this machine it ran 300 transients without a halt, up to about 2^422 steps, with the tape 972 cells wide.

### The anomaly: the word starts again

Each φ moves width into the first block, so after `N(W)` steps the word is a single block (or a block and a single 1). The next Q-step cannot apply φ and does something else, the anomaly. It is short and exact. The head erases the counter's low part, slides the block one cell to the right through the hole it leaves, and comes back rewriting the block as `1 1 0 1 0 1 …`:

| before | after | steps |
|---|---|---|
| `1^(2c+2) 0 1^(3a+3) B>0 R` | `1^2 (0 1)^c 0 1^3 B>0 0^(3a) 1 R` | `3a+8c+17` |
| `1^(2c+2) 0 1 0 1^(3a+6) B>0 R` | `1^2 (0 1)^c 0 1^3 0 1^3 B>0 0^(3a+1) 1 R` | `3a+8c+46` |

The new word `2 1 1 … 1` has the same width `w`, and `N(W) = 2^(w−2)/2 − 1` for it: it lasts that many φ steps. The counter starts again from one unit. Where the old low part was there is now a gap of `3a` or `3a+1` cells. That is not of the form `3p+2`: it is the misaligned gap. All of the old counter's gaps are still behind it. These are Lean theorems for every `a`, `c` and every tape `R` (`anomaly_one`, `anomaly_two` in `lean/Transients.lean`). The third shape, a block and a single 1 with a one-unit counter, goes through an F event and depends on A1 and F0, so it is not among them.

As the new counter overflows, the misaligned gap shrinks by 3 each time. When it is down to 0 or 1, the next overflow is a collision. The head carries that part of the counter into the end of the word, and the next old gap, a few cells shorter, becomes the misaligned one. This cascade continues until the old gaps are used up and the counter is aligned again.

### A race between the word and the cascade

Shape alone does not keep the machine running. Lean checks that the Q configuration `1^2 0 1^3 0 1^3 B>0` halts after 190 steps (`qc_short_halts`). Its word is valid and its counter is aligned, but the word is so short that it runs out again while the misaligned gap made by the first anomaly is still there. The second anomaly then leaves gaps of 1 and 0 in a row, and the collision on them halts. The real run avoids this only because each cascade ends long before the word runs out.

For this machine the race is close. In 4 of the 9 epochs simulated, the word runs out while a misaligned gap is still pending, and the anomaly happens with that gap in place. So far this has not led to a halt. The epochs come in pairs: a long one, then a short one whose margin is about one bit. A proof would have to describe the anomaly with a gap pending as well.

The last epochs of the simulated run:

| word width after the anomaly | collisions | log2 epoch | log2 cascade | margin (bits) |
|---|---|---|---|---|
| 38 | 5 | 22.5 | 21.7 | 0.8 |
| 38 | 6 | 51.5 | 17.8 | 33.6 |
| 98 | 8 | 52.5 | 51.5 | 1.0 |
| 98 | 9 | 126.5 | 35.8 | 90.7 |
| 248 | 11 | 127.5 | 126.5 | 1.0 |
| 248 | 12 | 314.5 | 82.8 | 231.7 |

### Where it could stop

F is reached only from A reading a 1, and F halts on a 1. So a halt needs A to read `1 1`. Regular Q-steps never let A read a 1. Only transients do; such a moment is an F event. In the first 2·10^10 steps this machine has 19 F events, and at every one the cell after the 1 is a 0.

All the F events we saw happen in collisions. A collision starts when the counter's low part is one unit followed only by gaps of length 2 and then a misaligned gap of length 0 or 1. The head sweeps that part of the counter into the word, and the next gap becomes the misaligned one, shortened by a few cells. A halt needs a gap of length 0 right after such a gap. The gaps behind the misaligned one come from the counter as it was at the anomaly. In every run they have length ≡ 2 (mod 3) and at least 2, except the last one, which can be ≡ 1 (mod 3), so the halt never comes.

**Status: open.** Lean proves the regular dynamics, the anomaly and that the word-and-gap pattern alone does not prevent a halt. The collisions, the race and the alignment of the gaps are simulated, not proved.

## The Lean files, in plain words

- `Machine.lean`, `Blank.lean`: the machine and its first steps (generated).
- `Rules.lean`, `Macro.lean`: the six regular steps; `Macro.lean` says each one applies φ twice to the word and adds one to the counter.
- `Transients.lean`: the anomaly with a wide low part (two shapes) and the short configuration that halts.
- `Collide.lean`: statements of the form "from this tape the machine reaches that tape in so many steps, for all values of the parameters": the rewriting of the word's end, the end of a regular one-unit step, this machine's anomaly with a one-unit counter, and the collision cases listed above.
- `Abstract.lean`: the notation `qr W a G` for the tape `W 0 1^(3a) B>0` followed by gaps of the listed lengths.
- `CollideQ.lean`: the rules restated in that notation.
- `Full.lean`: the partial macro map `astep` and `astep_sound` (the machine follows it wherever it is defined). The file also contains `not_halts_of_arun` (if the map could be applied for ever from step 27 the machine would never halt); for this machine that hypothesis fails at once, because the map is not defined on the first configuration, so the theorem is true but gives nothing yet; `Sim.lean` has the version that does.
- `Sim.lean`: the complete macro map `mstep` (a closed form of `astep` where one applies, else a checked cell-by-cell simulation to the next Q configuration), `mstep_sound`, and `not_halts_of_mrun`: if `mstep` never fails from step 27, the machine never halts.
- `Bound.lean`: `mstep` applied 10^7 times from step 27 by compiled evaluation, without a failure.
- `XRules.lean`, `XRules2.lean`, `XMap.lean` (each the last of a chain of modules under 1 MB, `XRules_1.lean` …, cut by `py/split_lean.py` in 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---): the collisions and the one-unit anomaly as 739 general rules (split by the gaps behind and by the end of the word), and the closed-form map `bstep` built from them (no simulation).
- `XRace.lean`: the race invariant for `bstep` (valid word, counter at least 1, at most two misaligned gaps), and `not_halts_of_races`: the machine halts only after a lost race.
- `Races.lean`: 10^6 steps of `bstep` from step 27 without a lost race, by compiled evaluation.
- `Cascade.lean`: the two-gap invariant `J2` on the word's number `wn`, the counter's value `lowv` and the positions of the pending gaps, and its preservation by `astep` (`J2_astep`).
- `Fuel.lean`: the fuel counter `vh`, the fuel clause `F1c`, the exceptions `Xc3` and `Xe`, and `F1c_astep`.
- `PowTac.lean`: the tactic `pow_facts` (adds the relations between the powers of two and the counters in a goal, for `omega`).
- `RowsBase.lean`, `Rows*.lean`: the facts each case of the collisions and of the one-unit anomaly needs (478 lemmas, generated by `py/gen_all_rows.sh` from `py/st/*.txt` and the pattern lines of `XRace.lean`).
- `Step3a.lean`, `Step3w.lean`, `Step3x.lean`, `Step3y.lean`: the invariant `J3` view by view (`J3_ACD`, `J3_B`, `J3_F`, `J3_g0`, `J3_anu`), the words after a collision, the collisions (`J3_xc`), and `not_halts_of_no_exception`.
- `Long.lean`: the map has the regular step of `TM.WordCounter`, so many regular steps can be taken at once; `LongRun.lean`: the long run.
- `RoundMap.lean`: the machine as two binary counters, the top digit of the right one in three kinds, and the laws of a round; `Runs.lean`: numbers as runs of equal digits; `Rounds.lean`: one round as a function `next`, its proof `next_ok`, and the bound `runs_of_far`; `RoundsRun.lean`: the long run.

## Reproduce

From the repository root:

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean/check.sh
holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean/check_long.sh      # 25 minutes
holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean/check_rounds.sh    # about 2 minutes
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/validate.py events 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 2e10
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/hyb.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 300
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/phases.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 300
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/gen_transients.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---   # regenerates lean/Transients.lean
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/gen_collide.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- > holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean/Collide.lean   # regenerates; likewise gen_collideq.py (CollideQ.lean), gen_full.py (Full.lean)
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/coverage.py
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/check_mstep.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- run 300   # Lean's mstep against the accelerated run
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/gen_sim.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- 10000000 18   # regenerates lean/Sim.lean and lean/Bound.lean
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/collision_table.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---
python3 holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py/gen_xmap2.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---   # regenerates lean/XRules.lean, XRules2.lean, XMap.lean, XRace.lean (case split by py/xleaves2.py)
holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean/py/gen_all_rows.sh   # regenerates lean/Rows*.lean (the per-case facts for J3)
```

## A long proved run (27 December 2026)

A regular step lowers the word's number by 2 and raises the counter by 1. Both lists are determined by their numbers: the
word by its number and bit count, the counter by its value, its width and the gaps beyond it. So Lean takes k regular steps
as one subtraction and one addition and writes the two lists out again (`tools/lean/TM/WordCounter.lean`, shared by the six
machines of this family; `regular`, `lean/Long.lean` shows that this machine's map has that regular step). Only the
anomalies and collisions are done one by one, by the proved map itself. `lean/LongRun.lean` runs 80,000 of them:
**no halt in the first 2^118,000 steps** (`native_decide`).

The question stays open: no anomaly or collision of the run halts, but this says nothing about later ones.

## A second map, and a much longer run (28 December 2026)

The machine can also be read as two binary counters around the head in state B: the left one counts down, the right one
counts up. Each time the left one is at 0 a round starts. `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` was read this way before; the two tables differ only where
state A reads a 1 and state F a 0. That happens only when the head passes a gap of three 0s. Here such a gap
runs up through the right counter and meets its top digit, and what is left of it stays with that digit. So at the start of a round the top digit is of
one of three kinds: in its place, one cell too low, or two cells too low (`Top`, `lean/RoundMap.lean`). In the simulated run the kinds follow each
other as in this table (3,636 + 3,367 + 268 + 268 rounds):

| the top digit is | the block of 1s up to the end of the tape | next round |
|---|---|---|
| in its place | never reached | one cell too low |
| one cell too low | reached if the left counter lasts long enough: it goes over to the left counter | in its place (else two cells too low) |
| two cells too low | reached: it goes over to the left counter | in its place |

When the block goes over, the left counter gets one and a half times as many new digits as the right counter had, and then one count of that length
fills the right one. So the lengths of the counters grow by a constant factor every two rounds, and the number of steps grows like a double exponential in the
number of rounds. After 12,352 rounds even the lengths of the counters are numbers of more than 3,000 digits. `lean/Runs.lean` therefore keeps a counter as a
list of runs of equal digits (40,229 runs at the end); a round is one or two subtractions on such lists.

**No halt in the first 10^(10^3000) steps** (`native_decide`, about 2 minutes). A Python version of the same map agrees with a run that passes every gap one by one,
in 44,000 rounds from random starts and on the orbit from blank tape.

The question stays open: no round of this run stops, but this says nothing about later ones.

## For later

- The size argument (every cascade ends before the word runs out) is open for the whole family; see the README of 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---.

## Pages

- `pages/holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/explainer.html`, `pages/holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/proof-status.html` (built by `python3 holdouts/build_pages.py 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`)
