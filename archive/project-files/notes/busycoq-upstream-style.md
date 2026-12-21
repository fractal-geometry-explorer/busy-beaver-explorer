# busycoq upstream style: lessons from BB6 commit 20f5933 (9 Dec 2026)

The maintainer (ccz181078) merged seven of our equivalence PRs (#128, #129, #131, #139, #140, #141, #142)
as **five short files** in commit
[20f5933](https://github.com/ccz181078/busycoq/commit/20f59334d93f682ee02771ae2605949a3a9b5372) on BB6,
880 lines in all. Read those files before writing any new busycoq proof; they are the style reference.

| Ours (PR) | Ours, size | Theirs on BB6 | Size |
|---|---|---|---|
| #128 F10 doubling pair | `Eqv_Doubling.v` 505 lines | `verify/Eqv_DoublingShort.v` | 148 |
| #129 R04 pair | `Eqv_R04.v` 380 | `verify/Eqv_R04Short.v` | 63 |
| #131 F03 pair | 10 files, `Eqv_F03*.v`, about 4,600 lines | `verify/Eqv_SOC23PairsShort.v` (shared with #141) | 341 |
| #141 SOC23 pair | `Eqv_SOC23Pair.v` 556 | (same file) | |
| #139 + #140 carry-wave trio | `Eqv_CarryWave.v` 591 + `Eqv_CarryWave3.v` 193 | `verify/Eqv_CarryWaveShort.v` | 166 |
| #142 F11 shield pair | `Eqv_F11Shield.v` 582 | `verify/Eqv_F11ShieldShort.v` | 162 |

Every one of our PRs also carried the 414-file `M_1RB1LC_...` directory from #120 and earlier PRs' files,
because each branch was cut from our fork's BB6, which had our earlier PRs merged into it.

## The maintainer's three requests

1. **Target `BB6`**, never `master`, for BB(6) proofs.
2. **One PR = one branch cut directly from upstream BB6.** Fetch `https://github.com/ccz181078/busycoq` BB6 and
   branch from that commit, not from the fork's BB6 (which is not a mirror). No files from other PRs. If two PRs
   truly share new proof code, submit them as one PR, or state the dependency in the description.
3. **Keep proofs short:** reuse existing lemmas and tactics, and abstract shared behaviour before submitting.

## The common shape of all five rewrites

Every file follows one template. Copy it.

```coq
Inductive Frame := ...                          (* abstract configuration: lists / nats *)
Definition decode (b:Variant) (f:Frame) := ...  (* tape for machine b *)
Definition next (f:Frame) : option Frame := ... (* one pure map, shared by all machines *)
Lemma spec b f : match next f with
  | Some f' => decode b f -[machine b]->+ decode b f'
  | None    => halts (machine b) (decode b f) end.
Lemma seed b : c0 -[machine b]->* decode b init.
Lemma model b : halts (machine b) c0 <-> iter_halts next init.     (* via TM.halts_iff *)
Theorem eqv : halts tm1 c0 <-> halts tm2 c0.
Proof. rewrite (model V1), (model V2); reflexivity. Qed.
```

- **Index the machines by a small type** (`bool`, `Inductive Variant := V1 | V2 | V3`, `Table`) with
  `Definition machine i := match i with ...`. Tape-shape definitions (`wave i`, `zig i`, `scan b`, `half b`) do a
  `match` on the index; each step lemma is stated once for all machines and proved by
  `destruct i; <unfold>; es' n & L R` (or `execute_with_shift_rule`). Never duplicate a lemma per machine.
- **One pure `next` map** on a plain data type, then `TM.halts_iff` (with `P := fun _ => True` when no invariant
  is needed) gives `halts <-> iter_halts next init` for each machine; the equivalence is two rewrites.
  No hand-written simulation relation, no `Sim` section, no per-machine `halts_iff`.
- **When halting needs an invariant** (SOC23): a `P x` predicate, a `common_step` lemma
  `P x -> corner x \/ exists y, P y /\ forall b, to_config b x -[machine b]->+ to_config b y`,
  and an `agreement` lemma by strong induction on the halting time (`progress_multistep`, `within_halt`,
  `preceeds_halt`). That replaced our ten-file F03 development.
- **Seeds**: `esx`, `execute`, or for long prefixes
  `without_counter with (n:=...); apply multistep_c_spec; vm_compute` (BC.v), or
  `cconfig_evstep_dec_spec` (Individual62.v). Not custom step counters.
- **Mirror/renaming partners**: `Perm (flip tm) tm' ren` checked by a tiny `compare_tables` tactic, then
  `flip_halts`, `perm_halts`, `perm_halts'` (Permute.v, Flip.v, Eqv.v).
- Header comment: one line, "Original equivalence: #N, by fractal-geometry-explorer." End the file with
  `Print Assumptions <theorem>.` Comments are one or two lines, only where the reader needs the idea.

## Lemmas and tactics to reuse (all on BB6)

| What | Where |
|---|---|
| `halts_iff`, `iter_halts`, `halts_evstep_iff`, `progress_multistep`, `within_halt`, `preceeds_halt`, `halts_evstep`, `progress_trans`, `evstep_trans`, `progress_evstep_trans`, `evstep_progress_trans` | `verify/TM.v` |
| `es`, `esx`, `execute`, `follow10`, `cconfig_evstep_dec_spec`, `TM_from_str` | `verify/Individual62.v` (`es` also in `ES_v2.v`) |
| `es' a b & L R` (parameterised symbolic execution), `execute_with_shift_rule` | `verify/ES_v3.v` |
| **Symbolic return checker** `vsideRL_es` + `vsideRL_es_spec`, `vside_app_seg(_spec)`, `vside_app`, `to_side` | `verify/ES_v3.v` |
| Binary counters: `BinDec`, `BinInc`, `BinDec2`, `LBinDec_spec`, `RBinInc_spec`, `RBinDec2_spec`, `rw_Bin`, `split_bound_v2/_v3`, `BinDec_full`, `BinDec_mulpow2` | `verify/BinaryCounter_v2.v`, `SimplTape.v` |
| `without_counter`, `multistep_c_spec` | `verify/BC.v` |
| `Perm`, `flip_halts`, `perm_halts`, `perm_halts'` | `verify/Permute.v`, `verify/Flip.v`, `verify/Eqv.v` |
| `const_unfold`, `lpow_rotate'`, `lpow_add'` | `verify/Helper.v`, `verify/Individual62.v` |

`vsideRL_es` is the replacement for any custom simulator: give it a left-side or right-side word with a
variable tail (`repr`), a start and end state, and a fuel bound; it symbolically runs the machine and returns
`true` only for a certified return. Combine with `find` over a finite candidate list and `vm_compute` to
check a finite case table (see `Eqv_F11ShieldShort.v`, `checked`/`visit_spec`).

## The fork's BB6 is a mirror only

Never merge our own work into `fractal-geometry-explorer/busycoq` BB6 (that is how the #120 files got into
seven PRs). Fork BB6 should only ever equal upstream BB6. Branching from it is then the same as branching from
upstream, once it is synced; when unsure, branch from upstream's BB6 commit directly.

## Setting up a PR branch (step by step)

State on 9 Dec 2026: fork BB6 was reset to upstream BB6 `e4a955c`; the old fork BB6 (our merges, the #120
files, original `Eqv_*` files) is kept as fork branch `bb6-before-20f5933`. Do not build on that branch.

```sh
cd busycoq                                   # clone of fractal-geometry-explorer/busycoq
git fetch https://github.com/ccz181078/busycoq BB6
UP=$(git rev-parse FETCH_HEAD)               # upstream BB6 head
git checkout -b <your-pr-branch> $UP         # one branch per PR, from upstream, nothing else
cp /path/to/Eqv_Foo.v verify/                # only this PR's files
git add verify/Eqv_Foo.v && git commit -m "BB6: <machine> halts iff <machine>"
git diff --stat $UP..HEAD                    # must list only this PR's files
# compile on this exact tree (see notes/coq-install.md), check Print Assumptions
git push -u origin <your-pr-branch>          # through merge-train/budget/gb.py push; rate rules apply
```

- Open the PR on ccz181078/busycoq with **base `BB6`**, head `fractal-geometry-explorer:<your-pr-branch>`,
  only after the person says yes (project rule). Say in the description which machines, which theorem, and any
  dependency on another open PR.
- Optional: sync fork BB6 first (`git push origin $UP:refs/heads/BB6`, a fast-forward). Only ever push upstream
  commits to fork BB6; **never merge a PR branch into fork BB6**, and do not open fork PRs against BB6.
- If a later PR needs code from an earlier, unmerged one: put both in one PR, or branch the second from the
  first and write "depends on #N" in the description.
- Fork-internal review, if wanted: open the fork PR against a throwaway base branch, not BB6.

## Checklist before opening an upstream PR

- [ ] Branch from **upstream** BB6 head (`git fetch https://github.com/ccz181078/busycoq BB6`), base `BB6`.
- [ ] `git diff --stat upstream/BB6...HEAD` lists only this PR's files (one file is ideal).
- [ ] Is there a related machine group already on BB6 or in another of our PRs? Share the model (one `Variant`
      type, one `next`) instead of a second file.
- [ ] Grep BB6 for an existing lemma/tactic before writing one (counters, symbolic execution, flips, seeds).
- [ ] No custom simulator, no `native_compute` if `vm_compute` works, no Lean-port scaffolding.
- [ ] Ideally under ~200 lines per pair; if much longer, look for the missing abstraction first.
- [ ] Compiles on the current BB6 head; `Print Assumptions` closed under the global context.
- [ ] Description states any dependency on another open PR.
- [ ] Ask the person before opening the PR (project rule), and keep to the GitHub rate rules.

## Things the rewrite revealed

- The F03 pair (`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---`, `..._1RC---`) and the SOC23 pair
  (`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`, `..._1RC---`) run the **same** shift-overflow counter model;
  only the left return head (`A` vs `D`), the left word (`11` vs `01`) and the seed differ
  (`cfgL 2 3 2` vs `cfgL 1 1 2`). The two pairs are not proved equivalent to each other (different seeds), but
  any decision of the counter orbit question transfers between the models.
- The carry-wave trio needs no simulation between machines: one frame map, decoded three ways.
- R04 is a 63-line pure case split: `next` pattern-matches on a few tape cells, and one `esx` closes every case.

## Addendum, 12 Dec 2026: the five rewrites of 10-11 Dec (PR64Counter, PR143_145BEC, SOC199, PR136Radix, PR144Loop4Mono)
Compression 15,177->480 (#64), 40,539->2,040 (#143+#145), 111,966->20,580 (#132-#135), 7,840->1,323 (#136), 8,287->2,377 (#144).
Rule: abstract by what the next step cannot inspect. State macro lemmas for an arbitrary rest of the tape (forall lb rb : side),
prove one block law by induction instead of a long concrete run, and keep counts symbolic (NatMod / Nexpr).
See a scanner as a small transducer (#64: 3 states over 2 letters). Memoize a walk on the low part and reuse it with any high part (#136).
Store the insertion time and the earliest deadline, not every shift (#144). Twins share one file (SOC199; #152/#153 and #154/#155 should too).
Full note: busy-beaver-explorer holdouts/recent-proofs/upstream-prs-150-155-dec12.md.

## Addendum, 12 Dec 2026 (second batch): Long49, #156, Long56, Sk1Class1
- Side calls: use `sideRLs`/`segRLs` (Individual.v) and `Longitudinal.v`. Prove a word law for every call count with one
  small bounded run plus `segRLs_addmul_v2` (Long49's `flow` tactic), not a hand induction.
- Invariant as a price: an inductive grammar over the tape that assigns each suffix a rational price (`Fit`, QArith/lra);
  close by induction on the parse, one case per grammar rule (Long49).
- Never prove that recursive calls return: define the return relation inductively, show by induction on halting time
  that a halt yields a finite derivation of a bad return, then rule it out by descent on derivation size (#156, cf. SOC23).
- Share across machines with a `Section` whose hypotheses are the local rules (`r1`..`r7`, `round_top`) and instantiate
  per table (Long56). Let a tactic derive certificate parameters from the computed orbit (`certify`): no words as data.
- One checker over an `Ops`/`Model` record runs on integers and on symbolic linear forms; search results are untrusted
  proposals that the checker verifies (Sk1Class1).
Full note: busy-beaver-explorer holdouts/recent-proofs/outside-proofs-dec12b.md.

## Addendum, 13 Dec 2026: SOC_Long49b, Eqv_Long45
- Digit-like words of any radix: `gear u v n b w` (one checked step per phase via `gear_one`), composed with
  `gear_pair` into mixed-radix towers (SOC_Long49b.v). Use it instead of a hand induction per letter.
- Large-width closure: carry quantities as affine forms in the free sizes and check coefficients (`Affine`, `Cert`).
- Twin equivalence in ~70 lines: one shared stack machine `f` on (list nat, side), decoded twice with complementary
  frames, `destruct b; esx` per case, `halts_iff` twice (Eqv_Long45.v).
Full note: busy-beaver-explorer holdouts/recent-proofs/outside-proofs-dec13.md.

## Addendum, 17 December 2026 (PR 157, sennemmi)
- Three same-table machines in one PR: a 1,798-line core plus 69- and 121-line siblings via `Perm (flip tm)` and a short entry run. Copy this shape for our same-table groups.
- 22 micro-rules proved by `start_progress` on forms (left word, control letter, right word) with a `Local` (any left context) wrapper, then a `progress_nonhalt_cond` closure. No custom simulator.
- The invariant bounds the phases with a numerical budget instead of computing them (see `holdouts/recent-proofs/busycoq-pr157-dec17.md`).

## Addendum, 17 December 2026 (PR 158, ddwalias)
- One file importing only Individual62; vm_compute used only for a prefix certificate checked by a sound evaluator that stores no data. Invariant: one clause of linear inequalities with a mod-3 residue credit (Bellman-Ford potential), plus an inductive Stack of continuations for nested calls.
