# What busycoq PR 158 teaches (17 December 2026)

busycoq PR 158 (ddwalias, opened 17 December, open, on BB6 `1db1e73`) proves that
`1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` never halts. It is one file of 2,517 lines that imports only
`Individual62`. The watch thread compiled it here: 34 s, closed `Print Assumptions`, and `coqchk` passed in 133 s
(logs in `upstream-watch/busycoq-prs/158/`). Our page (group G07, "nested countdowns with erase sweeps") had the
round rule, the three jumps and 180 stretch rules in Lean. The open step was a closed set: "a leaf finishing inside
a block always leaves a large remainder", the one extra bit our closure search was missing
(`ONE_LEMMA_AWAY.md`, "Closure with the leaf-versus-block bit").

**Update (PR head `5a8f4b5`, same day).** The PR now also proves that `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC`
never halts, in an 85-line file. That machine is this table mirrored, with its states renamed and started in state E
(our pages already record the relation). The new file reuses the runner, the block laws and `ClA`, and adds only the
prefix from the E start. The main file was rewritten to 2,641 lines ("ClA with return continuations"), and both
compile here (29 s and 7 s, closed, `coqchk` OK; logs in `upstream-watch/busycoq-prs/158b/`). The screen for such pairs
already exists: `holdouts/related.py` finds 130 same-table groups among the 608, listed under "Related machines" on
every page. Upstream proofs of one member should be checked against that list.

## How the proof works

1. **A symbolic run-length runner** (section 2): tokens `RP n`, `RZ n` on the right and a few left tokens. A flat,
   non-recursive symbolic stepper is proved sound once (`symRel`). Five macros are checked by it (`checkReq`,
   `checkP0Stages`), including the walk from blank tape to the start word `P0 = rP 1 ++ r1 19 ++ rP 2 ++ r1 92`.
2. **A block machine of calls and returns** (section 4). Beyond `P0` the tape is a list of items, `B z H` (a run of
   `z` pairs, a 1, two pairs, `H` ones) and `J l`. The head *calls* into the list with a value `G` and *returns* with
   a value `g`. `iCall` gives the interaction of a call with one item, and each case is a machine lemma. This is the
   same call/return calculus as #156 (`outside-proofs-dec12b.md`).
3. **The invariant** (section 5) is one clause, `ClA M W`. The first item is large (`M <= z`, with `M >= 500`), and
   every item satisfies `Tail`: a congruence (`z mod 8 = 3`, `H mod 8 = 2`, or the reset cases) and the linear
   inequality

       M + 3·g + 2·z <= H + phi(z, H)

   between the value `g` of the call or return just before the item and the item's own sizes. Here
   `phi(z, H) = 8·[H ≡ 0 mod 3] + 8·[z ≡ 1 mod 3]` is at most 16. It credits the residues lost when a call
   crosses a block, and it was found by a Bellman-Ford search for shortest-path potentials. Nested calls are covered by an inductive
   `Stack`: each pending return carries a continuation proving that `RetKind` and `Tail` are kept when it returns.
   Three return kinds suffice: `g' = 3G + 4`, `3G − 4` or `3G − 12`, or a reset.
4. **A computed prefix, then the barrier** (section 6). An evaluator with persistent continuations (`feed`,
   `runWaves`) runs 389 + 396 "waves" of the block machine by `vm_compute` (`cert_ok`). It stores no certificate
   data, because the evaluator recomputes everything. It ends at two entries `uA`, `uB` for which the
   arithmetic check `barrierOK` holds. From there `ClA` holds with `M = cfA + 7 >= 500`, and the closure takes over.

## Lessons

1. **Our missing bit is an inequality, and it closes.** "The leaf leaves a large remainder" is the comparison
   `M + 3g + 2z <= H + phi` between a call's value and the block it lands in. Our closure search tried to keep it as one
   bit of a finite abstraction, and that set did not close. Kept as a *linear inequality with a residue credit*, it
   is inductive. This is the third outside proof in a week with this shape: a numerical bound read off the words,
   with a small correction. The others are the `Block` budget of PR 157 and Long49's price grammar.
2. **Find the residue credit with shortest paths.** `phi` is a potential on the residues `z mod 3` and `H mod 3`.
   Finding it is a Bellman-Ford problem: residues are nodes and the per-case slack is an edge weight. Our new
   `tools/weighted-ranking` LP does the same thing for k-gram weights, so it could search for such credits directly,
   given the block machine's cases with their slacks.
3. **Large regime by invariant, start by computation.** The invariant asks for `M >= 500`, which leaves room for
   every constant in the inequalities. The run up to that point is computed by a sound evaluator under `vm_compute`.
   Our pages often stop at "the invariant fails for small values". This shows how to split the run there instead.
4. **Style.** One file, no custom imports beyond `Individual62`. It uses `vm_compute` for the prefix certificate only.
   The style notes (`notes/busycoq-upstream-style.md`) record this.

## Follow-ups

1. Restate our G07 page's closure step as `Tail`-style inequalities on our level model (gap and block sizes against
   the parent's counter). Check whether the 180 glue rules preserve a bound `M + a·g + b·z <= H + phi` for some
   residue credit, using an LP over our rules' case slacks.
2. The same inequality shape may close `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` and
   `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`, whose pages also describe nested countdowns.
3. Five same-table groups mix decided and open members (states from `status.json`, 17 December): for example the
   open `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` shares its table with the halting
   `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`. A halting run from another start state does not decide the open
   member, but its pages and decoders are the first thing to reuse.
4. When PR 158 merges, the watch thread records the decision (queued as `upstream-watch-1217b.patch`).
