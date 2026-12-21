

######## PR #125 Nonhalt of 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA (Dahoas, 2026-11-30T17:39:04Z, open)
Non-halting proof of BB(6) holdout `1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA` (`#29` in the 608-machine holdout list, `#43` in the 797-machine list; singleton TNF symmetry class), with a top-level `Theorem nonhalt : ~ halts tm c0.` via an AVL monoid macro-stepper (`BTree`, `Qs`, `Qa`, `stepSlim`, `iter_pos_slim_sound`) simulating 666,924 macro steps (~1.565 trillion raw TM steps) with zero stored checkpoints into a verified 25,928-step translated cycle (`shift = -150`, `cyc_step_plus`, `cfgCycle_safe`).

| machine                                     | `#` in 608 | file                                                                  | mechanism                                                                                                                  |
| ------------------------------------------- | ---------: | --------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| `1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA` |         29 | `verify/M_1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_HHH1RA.v` (5,297 lines)  | AVL monoid macro-stepper (`BTree`/`Qs`/`Qa`, 666,924 steps, zero checkpoints) + 25,928-step translated cycle (`cfgCycle_safe`) |

**Zero-checkpoint AVL monoid macro simulation (`666,924` steps ≈ `1.565T` TM steps) into a `25,928`-step translated cycle.**

- **AVL monoid `BTree` & automaton summaries (`Qs`, `Qa`, `BTree`, `WFTree`, `stepSlim`)**: Left and right run-length stacks store balanced binary trees (`BTree`) annotated with 8-state (`Qs`) and 4-state (`Qa`) finite-automaton transition summaries, enabling O(log n) sweeps (`sweepBR`, `sweepDL`, `finishWallDL`, `tryDLOnesPacked`, `brWallPrefix`) without storing any intermediate checkpoints. Complete soundness (`WFTree`, automaton homomorphisms, all 29 elementary raw TM rules + `init_to_cfg_BR`, stack primitives, and `stepSlim_sound` / `iter_pos_slim_sound`) lifts every macro step to concrete `-[ tm ]->*` transitions.
- **666,924-step orbit & cycle-entry bridge (`check_orbit_and_entry`, `orbit_and_entry_ok`, `checkCycleEntry22_sound`)**: Running `iter_pos 666924%positive stepSlimOpt (Some ck_0)` directly in the bytecode VM reaches a configuration whose 22-digit prefix matches `target22`, which `checkCycleEntry22_sound` bridges to `evalCyc tail cpCyc0` (`l3_syms = [S1; S1; S0]`, `p115_syms`).
- **25,928-step translated cycle & constructive non-halting closure (`cyc_25928_ok`, `cyc_step_plus`, `cfgCycle_safe`, `nonhalt`)**: Direct 12-case transition lookup `tm_fast` (`tm_fast_eq : tm_fast q h = tm (q, h)`) certifies `iter_pos 25928%positive stepCycOpt (Some cpCyc0) = Some cpCycEnd`, appending the 150-bit word `w150_syms` to the right of `p115_syms` while leaving any arbitrary right tail untouched (`cyc_step_plus`). Constructive strong induction on step budget `n` in `cfgCycle_safe` closes `Theorem nonhalt : ~ halts tm c0.`.

**Checked** on `BB6 @ df2715b` with Coq 8.20.1. Against the pre-built `busycoq` framework (`verify/Individual62.vo`), the file compiles standalone in ~276s with 0 warnings, passes `coqchk -bytecode-compiler yes` (~229s), and passes an external kernel check pinning all 12 cells of `tm = TM_from_str "1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA"`, `c0`, and `Print Assumptions`:

```sh
coqc -Q verify BusyCoq verify/M_1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_HHH1RA.v
```

| file                                                      | `Print Assumptions nonhalt`       |
| --------------------------------------------------------- | --------------------------------- |
| `verify/M_1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_HHH1RA.v`    | `Closed under the global context` |

**File name.** Named `verify/M_1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_HHH1RA.v` with `---` written as `HHH` so the Coq module name starts with `M_` and contains no `-`. The exact RLE string with `---` is in `TM_from_str`. Happy to rename it if you prefer.

**AI disclosure:** This proof was translated from Lean 4 and formalized in Rocq/Coq with AI assistance, and verified against unmodified `busycoq` (`Individual62.v`) with `coqc`, `coqchk`, and `Print Assumptions`. Extra verification and feedback are very welcome.


######## PR #124 Nonhalt of 1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA (Dahoas, 2026-11-30T17:39:01Z, open)
Non-halting proof of BB(6) holdout `1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA` (`#482` in the 608-machine holdout list, `#643` in the 797-machine list), with a top-level `Theorem nonhalt : ~ halts tm c0.` via a binary-`N` triple-crystal round stepper (`DefState`, `denoteShift`, `runRoundsPos`), a verified prefix-free unary `PTrie` multi-round accelerator (`PTrie`, `checkPTrie`, `runMacroPos`, `runMacroPos_sound`), and constructive step-indexed cycle closure (`s0_reaches_sMu`, `sMu_cycle`, `sMu_safe`).

Together with `Module TM53` in `verify/Eqv.v`, proving `1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA` also resolves its TNF equivalence-class sibling (closing 1 canonical holdout class / 2 TNF holdouts in total):

| machine                                     | `#` in 608 | file                                                                  | mechanism                                                                                                                  |
| ------------------------------------------- | ---------: | --------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| `1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA` |        482 | `verify/M_1RB0LD_0RC1RA_1LD1RC_1LE0RF_HHH1LA_1LF0LA.v` (3,641 lines)  | Binary-`N` triple-crystal stepper (`DefState`, `denoteShift`) + verified 1,600-rule `PTrie` accelerator (`runMacroPos`) + `sMu_safe` |
| `1RB0LD_0RC1LF_1LD1RC_1LE0RF_---1LA_1LF0LA` |         —  | *(equivalent via `verify/Eqv.v` `Module TM53`)*                       | `mp_from_str "CVXWD[lYb"` (`1LB0RD_0LC1RF_1RD1LC_1RE0LF_---1RA_1RF0RA` / `1LB0RD_0LC1LA_1RD1LC_1RE0LF_---1RA_1RF0RA` up to initial tape mirror) |

**Binary-`N` triple-crystal round stepper, verified 1,600-rule prefix-free `PTrie` accelerator, and shift-invariant cycle `(dk, dm) = (304544, 14504)`.**

- **1-parameter left & tagged right stack crystals (`RElem`, `DefState`, `denoteShift`, `ones`)**: Configurations decompose into a left run-length stack (`encL`), a bottom mirror-wall crystal `ones m ++ [0]`, and three parametric crystal layers (`DefState` carrying binary `ds_k, ds_m : N` and right defect list `ds_def`), mapped to concrete machine configurations by `denoteShift ke me` so every multi-round certificate remains shift-invariant across all `ke, me : nat`.
- **Verified prefix-free unary `PTrie` multi-round accelerator (`PTrie`, `checkPTrie`, `runMacroPos_sound`)**: An inductive unary prefix trie (`mkMrTrie ptSub_0 .. ptSub_17`, verified once by `mrTrie_ok : checkPTrie ... = true`) encodes 1,600 prefix-free multi-round macro rules over defect prefixes and executes via binary tree iteration (`iter_pos`) over `BinNat.N` counters.
- **Orbit certificates & constructive cycle closure (`s0_reaches_sMu`, `sMu_cycle`, `sMu_safe`, `nonhalt`)**: Initial raw execution (`init_reaches_s0`, 40,954 raw stack steps) reaches `denoteShift 0 0 s0` at `(k, m) = (6, 6)`; `s0_reaches_sMu` (`229,617` macro steps + `189` raw rounds = `346,952` rounds) advances `s0` to `sMu` at `(57831, 2845)`; and for all `ke, me : nat`, `sMu_cycle` (`1,211,606` macro steps + `213` raw rounds = `1,827,264` rounds) advances `denoteShift ke me sMu` to `denoteShift ke me sMuEnd = denoteShift (ke + 304544) (me + 14504) sMu` (`denoteShift_cycle_step` via `N2Nat.inj_add`). Strong induction on step budget `n` in `sMu_safe` closes `Theorem nonhalt : ~ halts tm c0.`.

**Checked** on `BB6 @ df2715b` with Coq 8.20.1. Against the pre-built `busycoq` framework (`verify/Individual62.vo`), the file compiles standalone in ~143s with 0 warnings, passes `coqchk -bytecode-compiler yes`, and passes an external kernel check pinning all 12 cells of `tm = TM_from_str "1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA"`, `c0`, and `Print Assumptions`:

```sh
coqc -Q verify BusyCoq verify/M_1RB0LD_0RC1RA_1LD1RC_1LE0RF_HHH1LA_1LF0LA.v
```

| file                                                      | `Print Assumptions nonhalt`       |
| --------------------------------------------------------- | --------------------------------- |
| `verify/M_1RB0LD_0RC1RA_1LD1RC_1LE0RF_HHH1LA_1LF0LA.v`    | `Closed under the global context` |

**File name.** Named `verify/M_1RB0LD_0RC1RA_1LD1RC_1LE0RF_HHH1LA_1LF0LA.v` with `---` written as `HHH` so the Coq module name starts with `M_` and contains no `-`. The exact RLE string with `---` is in `TM_from_str`. Happy to rename it if you prefer.

**AI disclosure:** This proof was translated from Lean 4 and formalized in Rocq/Coq with AI assistance, and verified against unmodified `busycoq` (`Individual62.v`) with `coqc`, `coqchk`, and `Print Assumptions`. Extra verification and feedback are very welcome.


######## PR #123 Nonhalt of 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE (Dahoas, 2026-11-30T17:38:56Z, open)
Non-halting proof of BB(6) holdout `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE` (`#527` in the 608-machine holdout list, `#697` in the 797-machine list; singleton TNF symmetry class), with a top-level `Theorem nonhalt : ~ halts tm c0.` via a 4-mode segmented macro-transition system (`SegMode`, `RTok`, `RState`, `SegState`, `stepMacro`), a universal call-return parity conservation theorem (`callRA_advances`), and a reflected symbolic verifier over a 132-checkpoint CPS graph (`LTree`, `CPTrie`, `checkSym_sound`, `checkAllCPs_true`).

| machine                                     | `#` in 608 | file                                                                  | mechanism                                                                                                                  |
| ------------------------------------------- | ---------: | --------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE` |        527 | `verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v` (2,869 lines)  | 4-mode segmented macro system (`stepMacro`) + call-return parity conservation (`callRA_advances`) + 132-checkpoint CPS trie |

**4-mode segmented macro-transition system (`stepMacro`), call-return parity conservation (`callRA_advances`), and reflected 132-checkpoint CPS closure.**

- **Segmented macro-transition system & 7-state parity DFA (`SegMode`, `RTok`, `RState`, `SegState`, `ValidSeg`, `stepMacro`, `segmented_step_sound`)**: Configurations at segment boundaries decompose into a control mode (`mRA`, `mRAE`, `mLD1`, `mLD0`), right-sweep counter `k`, left bitstring `Ls : list bool` (`validL`), and right token stack `Rs : list RTok` (`r0`, `r1`, `r2`) validated by a 7-state parity DFA `RState` excluding `sBad` so `C0 -> ---` is unreachable on `ValidSeg` steps. Every `stepMacro s = Some s'` preserves `ValidSeg` and advances `evalCfg` by `-[ tm ]->+` (`segmented_step_sound`).
- **Universal call-return parity conservation (`mLD0_drain_zeros`, `mLD1_return_leads`, `callRA_advances`)**: Constructive strong induction over right-stack excursion depth proves that right-sweep calls (`mRA`) on arbitrary `GoodRetR` tails conserve `Nat.even` parity upon returning to the left interface (`callRA_advances`), lifting concrete prefix steps polymorphically over any valid right tail `W`.
- **Reflected 132-checkpoint CPS verifier & 32-step entry (`LTree`, `CPTrie`, `checkSym`, `checkSym_sound`, `checkAllCPs_true`, `runMacro_32`)**: Left-tape checkpoints are organized in a prefix tree `cpTree` (`132` checkpoints) and verified by `checkSym` (`checkAllCPs_true` via `vm_compute`), establishing `cpInv_advances : forall cfg, CPInv cfg -> Advances cfg CPInv`. From `c0`, `init_reaches_s0_seg` and `runMacro_32` (`32` macro steps) reach `CPInv` (`cpInitL`, `cpInitR`), closing `Theorem nonhalt : ~ halts tm c0.`.

**Checked** on `BB6 @ df2715b` with Coq 8.20.1. Against the pre-built `busycoq` framework (`verify/Individual62.vo`), the file compiles standalone in ~7s with 0 warnings, passes `coqchk -bytecode-compiler yes`, and passes an external kernel check pinning all 12 cells of `tm = TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE"`, `c0`, and `Print Assumptions`:

```sh
coqc -Q verify BusyCoq verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v
```

| file                                                      | `Print Assumptions nonhalt`       |
| --------------------------------------------------------- | --------------------------------- |
| `verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v`    | `Closed under the global context` |

**File name.** Named `verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v` with `---` written as `HHH` so the Coq module name starts with `M_` and contains no `-`. The exact RLE string with `---` is in `TM_from_str`. Happy to rename it if you prefer.

**AI disclosure:** This proof was translated from Lean 4 and formalized in Rocq/Coq with AI assistance, and verified against unmodified `busycoq` (`Individual62.v`) with `coqc`, `coqchk`, and `Print Assumptions`. Extra verification and feedback are very welcome.


######## PR #122 Prove 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA--- nonhalting with a generated pushdown automaton (visvirial, 2026-11-30T14:53:13Z, closed)
This PR proves that `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` does not halt from the blank tape (`Theorem nonhalt : ~ halts tm c0.`). The proof is in the new file `verify/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.v`.

## Background

A proof of this machine was added in f870311 and removed in c94a67d, because its file was mostly data: an automaton with 11,253 states, written out as tables. This PR brings that proof back with the data replaced by a Gallina function that generates the automaton.

## Method

This is the same pushdown saturation method as in f870311:

- The left half of the tape is kept exactly, as a stack.
- The right half is read by a DFA, from its far end towards the head.
- `saturate` computes the saturated set of (state, top of stack, DFA state) triples in the VM.

The checker and the soundness theorem are copied from f870311 unchanged: `saturate`, `cstep_ok`, `runn_ok`, `inb_In`, `chk_r`, `check_all`, and `Section Sound` (`Inv`, `step_inv`, `sound`). `sound` holds for any automaton `d`, any set `P`, and any `rs0`. If the generated automaton or the saturation result were wrong, `check_all` would return `false` and the proof would fail. The proof therefore does not depend on the generator or on `saturate` being correct.

`check_all` checks the following by computation:

- `rs0` is closed.
- `delta 0 0 = 0`.
- The sink state `FF` absorbs.
- Every rule of the machine is closed.
- The configuration after 1000 steps is not accepted.

## How the removal reason is addressed

- **The automaton is generated in Coq, not stored.** Its states are the words of a dictionary. A word is the binary number it spells, far end first. A transition goes to the longest suffix of the word that is in the dictionary. The dictionary has:
  - every word of at most 14 bits;
  - the prefixes of at most 34 bits of the words `(10)^a w (100)^b 1000`, with `a < 18`, `b < 12`, and `w` empty, `1` or `100000`.

  This gives 17,291 states (`Eval vm_compute in nw dic` = 17291). There are more states than before, but nothing needs to be stored. The file has no hidden data. Its only numeric literals of six or more digits are the hash table size 4194301, the same as in f870311, and a 100000 in a comment. The other constants are small parameters of the generator and fuel bounds.
- **File size:** 456 lines and 19 KB. The file in f870311 was 432 lines and 130 KB.
- **Compile time and memory.** The PR is based on `BB6` at `df2715b`. The file was compiled against `df2715b`, with only `Individual62.v` and its dependencies built first. Rocq/Coq 8.20.1, `coqc -Q . BusyCoq`: 27.1 s wall time on a machine busy with other jobs (19.5 s on an idle one). `Qed` takes 12.6 s (10.2 s idle), because the kernel rechecks the `vm_cast_no_check` with the VM. Peak RSS is 2.0 GB. The only warnings are `abstract-large-number`.

The final step is:

```coq
apply (sound gen_d (saturate gen_d) rs). vm_cast_no_check (eq_refl true). Qed.
```

## Print Assumptions

The file has no `Admitted`, `admit`, `Axiom`, `Parameter` or `Conjecture`. `Print Assumptions nonhalt` lists only the standard primitive integer and primitive array declarations and their specification axioms:

```
sub, add, mul, div, mod, PrimInt63.ltb, PrimInt63.eqb, lsl, lsr, land, int,
PArray.array, PArray.make, PArray.get, PArray.set,
Uint63.eqb_refl, Uint63.eqb_correct
```

Compared with f870311, `lsl`, `lsr` and `land` are new. They are used by the generator, and other files in this repository already use them (for example `BigUint.v` and `CTL62.v`).

## Status of the machine

As of `df2715b` (2026-11-29), this machine is not decided in `BB6`: neither spelling (`---` or `HHH`) appears in the tree. The only pull request in ccz181078/busycoq or meithecatte/busycoq that names it is #44, which merged without this proof after c94a67d.

## Credit

- The pushdown saturation proof, its checker and its soundness proof are by Alk (GitHub `alkrssve`, f870311). This PR only replaces the stored automaton with a generated one.
- An independent Lean proof of this machine is in google-deepmind/cryptids (PR #37).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01WFyHvs3X8YnCcmNGiqPsw6

