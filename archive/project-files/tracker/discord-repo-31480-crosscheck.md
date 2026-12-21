# Discord repo for 1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD vs. our version (13 Nov 2026)

Repo: github.com/hubertchilczuk/BB6-1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD, head 830debc (11 Nov 2026), read with
one shallow clone. Machine = bbchallenge id 31480 in our 608, group G09.

## Headline difference
- **Theirs: a complete non-halting proof**, `Theorem nonhalt : ~ halts tm c0` in `rocq/C/Final.v` (Rocq 8.20 on
  busycoq at 0bd6d38), with 779 `Print Assumptions` outputs all "Closed under the global context".
- **Ours: open.** `status.json` says the epochs are followed exactly for 30 epochs (~7e61 steps), the epoch map
  "may be a Collatz-type problem", and our closure search "did not close" (and used an unsound threshold).
- The spreadsheet tracker says "Simulated to 5.65565e14 steps. May halt." and the newer tracker files it under
  "looks like a lottery". Neither knows of a proof. It is in none of busycoq PRs #43–#68 (as fetched 12 Nov).

## Same picture of the machine
| | theirs | ours |
|---|---|---|
| tape | `Z w^N T u^M tail`, w = item `8` (20 cells), u = `0 1` (10 cells) | engine P, stack of 20-cell half-units, block of 10-cell words |
| within an epoch (their lemma A) | (N+P, M) → (N, M+dM), (P,dM) ∈ {(100,1744), (40,704), (132,2336), (10,168), (3,52), (17,300)} | three cycles: 1,744 round trips per 100 half-units, 704 per 40, 2,336 per 132 |
| epoch change (their lemma B) | block (0 1)^M → about M/2 copies of 8; growth 8.40–8.85 per cycle | block becomes the next stack, 8.72 / 8.80 / 8.85 times larger |
| next epoch | depends on node, r = N mod P, parity of M | depends on residues of the stack size and parities |

Their three extra (P,dM) pairs and the second word `w = 0 3 1` are node types our 30 followed epochs did not show
(or we did not separate). Their lower growth bound 8.40 is below our smallest observed 8.72.

## What they have that we lack
- The finite closed set we were looking for: 385 reachable nodes (6 zone patterns, 4 families with a symbolic k),
  30,628 domain classes, closed under lemma B then lemma A for all M ≥ 500. So the epoch map is **not** Collatz-hard.
- 410 lemma A, 410 descent, 20,122 lemma B and 772 closure files in Rocq, generated from `proof4.json`.
- A Rocq-checked start: blank tape → start node at step 226,258,281.
- It also settles `1LB0LA_1RC0LA_1RF0LD_1RA0RE_1RB---_0RD0LC` (busycoq `Eqv_Misc.v` TM44 proves the two equivalent);
  that machine is not in our 608.

## What we have that they lack
- Lean (theirs is Rocq only), an interactive explainer page, and an explicit 30-epoch trajectory to ~7e61 steps.
- Their PROOF.md still says "not yet formalized in Rocq" (stale; README and PLAN.md say it is done).

## What I verified myself (own simulator, their code not run; `chilczuk-31480-crosscheck/`)
- Blank tape, 226,258,281 steps: state C, head at the left end, tape byte-identical to their `s_226258280.txt`, and
  it decodes to their start node with 224 eights and 2045 pairs.
- Two lemma-A steps on the real run: (224, 2045) → (124, 3789) at step 584,215,355 → (24, 5533) at step
  1,107,029,261, same zone each time, as they state (P = 100, dM = 1744).
- `Final.v` ends in the stated theorem; `PA/summary.txt` lists 779 closed answers; the release asset with the
  generated sources exists.

## Not verified
- The Rocq build itself: the 21,726 generated files (~1 GB) are a release asset and compiling takes ~225 CPU-hours
  and 12 GB RAM. Nobody else is reported to have rebuilt it yet; it is not submitted to busycoq as a PR.
