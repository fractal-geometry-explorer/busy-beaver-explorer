# What the updated Quick_Sim teaches us (4 Dec 2026)

Ligocki's `Quick_Sim` / `Proof_System` (github.com/sligocki/busy-beaver, read at `6aa0e12`, 3 Dec; 66 commits since
20 Nov). Sweep on the 497 open holdouts was run by the thread "Refresh the survey of new deciders" (40 s each, default
options = maximum prover level, `--print-rules`): `notes/deciders-survey/quicksim-20261204/summary.tsv` and
`raw-stdout.tgz`. This note reads the code changes, compares them with our accelerators, and measures the one idea
that maps directly onto `rleaccel_rec`. Nothing was posted outside.

## Bottom line

- **No verdict and no depth gain.** All 497 runs time out: no `INF_REPEAT`, no halt. Every proved rule on every holdout
  is a plain level-1 Diff Rule (3,494 rules on 219 machines, none on 278). The new rule kinds (composed permutation
  rules, several decreasing exponents as subrules) never produced a rule on any holdout; they only matter where a proof
  uses an exponential sub-rule, and no holdout reaches that.
- **Our recorded depths are ahead on every machine.** Quick_Sim's span is a lower bound on its steps; on the 25
  machines where that span passed 10^20 we re-ran it with a wrapper that prints the step count (`qs_steps.py`,
  `qs_steps.txt`): best 10^2900 steps in 40 s; our recorded "no halt in the first ..." claim is larger on all 25 (closest:
  `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`, 10^324 vs our 10^350). Our records come from longer runs, so this
  says Quick_Sim does not open new ground, not that it is slower per second.
- **The one directly portable idea was prototyped and gives nothing.** See §2. Not merged; patch kept here.
- 166 of 497 runs prove rules that Quick_Sim then cannot apply because a run shrinks by more than 1 per cycle
  ("Collatz rules"). Our `rleaccel_rec` already handles these (residue splits, one-cycle Collatz rules), which is one
  reason it goes deeper.

## 1. The new rule kinds, and our counterpart

| Quick_Sim change | what it does | in our tools |
|---|---|---|
| **Composed permutation rules** (b760594, 23 Nov) | A proved cycle that moves variables between blocks (`s → 2^(v+3) − 4, v → s + 2`) is invalid as a rule, but applied `order` times (lcm of the cycle lengths, ≤ 8) every variable is back in its own block; that composition is kept as the rule. | When the map is linear, `rleaccel_rec`'s affine rules already cover it: a swap is a permutation matrix (eigenvalue −1, so it counts as "exponential") and k cycles are taken by a matrix power. The exponential case needs symbolic `2^v` inside a proof, which we do not have ("an affine rule is used inside a proof only when its counters are concrete"). No holdout needs it: Quick_Sim found no level-2 rule anywhere. |
| **Several decreasing exponents as subrules** (607ed02, 3 Dec) | Inside a proof, an inner rule may shrink two blocks at once; if one jump count is provably ≤ the other (`always_ge`), it is the jump count, no case split. Also lets a constant block limit a symbolic one. | `rleaccel_rec` refused this (several shrinking runs and no order split → plain macro steps), or with option `g` decided it by the concrete lengths and kept the comparison as a rule condition (such rules are then not reusable inside other proofs). Prototyped the unconditional version, §2. |
| **Zero exponents at the end** (530d882, on by default 1 Dec) | A rule may run its last iteration all the way to exponent 0 instead of stopping at 1 and leaving the last iteration to plain steps. Ligocki's benchmark: ~2× faster, +3 Green machines, ⅓ fewer failed proofs. | Our cycle rules stop when a shrinking run would fall below its proof minimum, so the final cycle is walked by macro steps (an emptied run changes the run-length shape). Cost is O(1) per jump at top level; it could matter when an inner drain's last cycle breaks an outer proof. Not tested here; the only item left worth a small experiment. |
| **Fail-fast + cache of unapplicable rules** (6aa0e12) | A rule that cannot be applied because of a Collatz diff or two incomparable decreasing exponents is remembered, so it is not proved again and again. | Our proof failures are dominated by "left the window" and "too long" (57k and 33k in the §2 runs), not by re-proving. Nothing to copy. |
| Level = fast-growing-hierarchy level (c3d9a5d) | Rule levels now mean f_1, f_2, ... growth; old meaning renamed "depth". | Our `levels` are proof depth (Quick_Sim's new "depth"). Naming only. |
| `--debug-reprove` (82443c7) | Re-proves each rule from its final stated parameters and raises if the proof does not hold. | We check runs against direct simulation (tests) and export proofs to Lean; equivalent or stronger. |
| Speed (14a7796 ... 833c0d3) | 40–100 % faster Python (caching, `__slots__`, dropping `abc`). | Our hot path is C++ (`rleaccel.cpp`) for the plain case. |

## 2. Prototype: provably-first drain in `rleaccel_rec` (`gedrain.patch`)

When an earlier rule is applied inside a proof and several runs shrink by 1 per cycle, take as jump count the one
that is provably smallest at the proof's current minimums (k_i − k_j has nonnegative coefficients and is ≥ 0 at the
minimums; minimums only rise later in the proof, so this stays true). No rule condition is added, so the resulting
rule stays usable in later proofs. Off by default, `gedrain=True` to enable; the 16 `test_rleaccel_rec` tests (exact agreement with direct runs) pass with it switched on.

Measured on the 353 holdouts and first auto settings of `notes/drain-jump/meas.tsv`, 10 s each, with and without
(`gedrain-meas.tsv`, columns: machine, setting, on/off, macro steps, log10 steps, jumps, gedrain uses, refused
multi-drain jumps, rules by level, top proof-failure reasons):

- It fires on 4 machines (22 to 81 times). Run again at a fixed 10^6 macro steps, those 4 reach exactly the same
  step count, rules and jump count with and without it: the settled inner jumps sit in proofs that then fail for
  another reason. The time-limited differences in the table are timing noise (seen equally on machines where it
  never fired).
- Two runs shrinking at once with no provable order (refused jumps) happen on 15 machines, mostly
  `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` and `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` (~120k each in 10 s).
  Those are genuinely incomparable (Quick_Sim fails there too); option `g` (order splits) is the tool for them.

Verdict: not worth the extra code path; not merged.

## 3. Recommendations

1. Don't adopt the 23 Nov / 3 Dec rule kinds: they target Ackermann-type halters (BB(7) champions, Green machines);
   no holdout produces even a level-2 rule in Quick_Sim.
2. If anyone wants one more experiment from this round: "zero exponents at the end" in `rleaccel_rec` proofs (let an
   inner drain empty its run, and let the replay continue on the merged shape). Low expected value.
3. Keep using Quick_Sim only as an independent cross-check of depth claims (as `accel_runs.json` already does for 5
   machines); this version prints no step count unless the machine halts, so use `qs_steps.py` to get one.
4. The gap the survey found is still the better lead: late translated cyclers inside our macro simulators
   (`notes/deciders-survey/refresh-20261204.md` §2 item 2).

Files here: `gedrain.patch`, `meas_ge.py`, `gedrain-meas.tsv`, `qs_steps.py` (wrapper printing Quick_Sim's step count;
run with `QS_CODE=<clone>/Code`), `qs_steps.txt`, `cmp.py` / `maxclaim.py` / `cmp_full.tsv` (Quick_Sim span vs our best
recorded claim, all 497).
