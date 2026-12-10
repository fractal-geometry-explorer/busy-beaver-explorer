# Upstream queue: what is decided here and where its proof stands upstream

Audit of 7 December 2026, 03:30 UTC (leads-50-20261207 items 41 and 42). Upstream is
[ccz181078/busycoq](https://github.com/ccz181078/busycoq), branch BB6 at `69c20cb` (unchanged since 3 December).
Highest pull request: #131. Sources: every `holdouts/*/status.json` with a decision, `external.json`,
`equivalences.json`, `git ls-remote` of busycoq and of our fork, and one GitHub search for pull requests updated
since 24 November.

## Update, 10 December 2026: three relatives of #146, already upstream as #147 to #149

We decided `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`, `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` and
`1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` here by running #146's proof again on their tables. Alex Havrilla had
already opened busycoq pull requests #147, #148 and #149 for the same three machines a few hours earlier
(9 December 2026, 22:10 to 22:31 UTC). Each is a full copy of #146 with the same changes: the twin's step lemmas, the
right-facing configuration in state E, and for the B starts the entry state `REra true [VZ0] false` and 263,397 entry
steps. **Nothing is to be submitted from here.** Our files (`coq/` in each folder) are an independent cross-check.
They are shorter because two of them import #146 instead of copying it. If the maintainer asks for shorter
versions, that is the form to offer.
Details: [`recent-proofs/upstream-prs-143-146-dec10.md`](recent-proofs/upstream-prs-143-146-dec10.md).

## Update, 9 December 2026: seven equivalences merged in simplified form

The maintainer incorporated #128, #129, #131, #139, #140, #141 and #142 into BB6 as commit
[20f5933](https://github.com/ccz181078/busycoq/commit/20f59334d93f682ee02771ae2605949a3a9b5372), rewritten and without our branch histories. Five files, all closed under the global context:

| File on BB6 | Theorems | From |
|---|---|---|
| `verify/Eqv_DoublingShort.v` (148 lines) | `Doubling.eqv` | #128 (F10 doubling pair) |
| `verify/Eqv_R04Short.v` (63 lines) | `R04.eqv` | #129 (R04 pair) |
| `verify/Eqv_SOC23PairsShort.v` (341 lines) | `SOC23Pairs.eqv_131`, `SOC23Pairs.eqv_141` | #131 (F03 pair, 10 files) and #141 (SOC23 pair): one shared counter model |
| `verify/Eqv_CarryWaveShort.v` (166 lines) | `CarryWave.eqv12`, `CarryWave.eqv13` | #139 and #140 (carry-wave trio) |
| `verify/Eqv_F11ShieldShort.v` (162 lines) | `F11Shield.eqv` | #142 (F11 shield pair), via the symbolic return checker `vsideRL_es` |

The maintainer asked that future BB(6) pull requests target BB6, branch each one directly from upstream BB6
(no unrelated changes such as the 414 files of #120), and reuse existing lemmas and shared abstractions.
Our notes on the rewrite: `/mnt/project-files/notes/busycoq-upstream-style.md` in the project folder.
Still open from us: #120 and #130. The tables below are the audit of 7 December, kept as it was.

## Summary

This repository records 113 decided holdouts (42 halt, 71 never halt).

| Where the proof stands | Machines |
|---|---|
| Merged in busycoq BB6 | 97 (29 halt, 68 never halt) |
| In an open busycoq pull request | 10 (2 of them ours: #120, #130) |
| Outside proof that is not a closed formal proof (GPU records, outside certified computation) | 3 halt |
| No formal proof anywhere, decided here by exact computation only | 3 halt |

**Every decision with a formal proof in this repository is either merged upstream or in one of our open pull
requests.** No decision rests on a Lean proof alone, so item 42 (port Lean-only decisions to Coq) has nothing to
port today. The three unconditional halts-iff pairs proved in Lean are all in open pull requests (#128, #129, #131),
and the fourth (F09) was merged as #77.

## Our open pull requests

None has a comment or review. The maintainer last merged on 3 December (#124, #125 and a FAR file). Open pull
requests by others (#53, #60, #64, #66, #92, #102, #106, #127) are also waiting.

| PR | Opened | Content | Needs |
|---|---|---|---|
| [#120](https://github.com/ccz181078/busycoq/pull/120) | 25 Nov | 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC halts: the A(a, b) orbit to the halt in 400 `native_compute` segments | Review only. Uses `native_compute`; the maintainer rewrote other native proofs on merge (#108, #109), so a request to reuse a shared engine is likely. Optional: a kernel-only or Lean cross-check. |
| [#128](https://github.com/ccz181078/busycoq/pull/128) | 5 Dec | 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA halts iff 1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA (F10 doubling pair) | Review only. |
| [#129](https://github.com/ccz181078/busycoq/pull/129) | 5 Dec | 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD halts iff 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA--- (R04 pair) | Review only. |
| [#130](https://github.com/ccz181078/busycoq/pull/130) | 6 Dec | 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- never halts (port of the Lean `never_halts`, closed, coqchk OK) | Review only. |
| [#131](https://github.com/ccz181078/busycoq/pull/131) | 6 Dec | 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- halts iff 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC--- (F03 pair, Rocq port of DeepMind's word-run reduction) | Review only. |

Recorded in `external.json` by this audit: #128 to #131 (the list stopped at #127), and #130 against its machine,
whose proof-status page now links it.

## Decided here, not upstream

| Machine | What decides it | What an upstream proof would need |
|---|---|---|
| 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- | shok-ing's exact GPU run (halt after about 5.2·10^41 steps); their Rocq checker is sound given the GPU records | The records inside Rocq, or a counter-level accelerator in Coq that reaches bounce 2.84·10^20. Not ours to submit. |
| 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- | Same run as its mirror partner above, parting at visit 101 | Follows from the partner's proof once that exists. |
| 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF | Lean: halts if H^m(10) is odd, m = 114,817,814,715,809; the parity is from an outside certified computation (Yeyito) not repeated here | A checkable certificate of that parity; then the Lean reduction ported with lean2coq plus the map proof. |
| 1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC--- | Exact run reaches the halting rule at pass 731,899,010,930 (C, matches Thomas Reus) | The Lean 2-adic checker run (pending here), then a Coq port. |
| 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF | Same orbit as the machine above (shift proved in Lean) | Follows from the machine above plus the Lean shift. |
| 1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA | Same orbit as the machine above (shift proved in Lean) | Same. |

None of these six can be submitted now: each needs a proof that does not exist yet.

## Ties that are not submissions

The 22 conditional ties in `equivalences.json` (F05 twins and start twins, the T63 group, the F01 and F11 insertion
pairs) are Lean theorems with an open condition. They decide nothing, and upstream has merged only unconditional
equivalences (#77). Halts-iff-a-map theorems are in the same position: visvirial's #127, the first such reduction
offered upstream, has been open since 1 December without review. If #127 is merged, the Lean halts-iff maps here
become candidates for lean2coq ports.

## Recommendation

Post nothing new upstream now. Five of our pull requests are waiting and the maintainer has not reviewed anything
since 3 December. A short, polite comment on #120 (the one halting holdout, open since 25 November) is the only
action worth taking, and only if the person wants it. When a new Lean-only decision lands, port it with
`tools/py/bbtools/lean2coq.py`, compile on the current BB6 head with `Print Assumptions`, push a fork branch, and ask
before opening the pull request.
