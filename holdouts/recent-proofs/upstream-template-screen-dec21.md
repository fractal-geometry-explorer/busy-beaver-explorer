# The ten newest upstream proofs, screened against the 460 open machines (21 December 2026)

Item 7 of `notes/brainstorm-30-dec21.md`. `BUSYCOQ_TEMPLATES.md` (24 November) predates the busycoq proofs merged
into BB6 between 17 and 20 December 2026: pull requests 157, 158, 159, 156, 137, 53, 66, 92, 102 and 106, as
simplified by the maintainer (upstream BB6 `2e09779`). Together they decide 13 of the 608 holdouts. This note gives
the decider shape of each one and runs three cheap screens over the 460 machines still open here (by
`holdouts/*/status.json` on main at #952).

**Result: no open machine is decided by these screens.** Here is what they found:

- Only one open machine is a renaming of a newly decided table: the GoodPair twin of PR 159. Item 19 already
  covers it.
- Eleven open machines are two transitions away from PR 102's machine. These are the known PR 93 family. PR 102's
  merged proof now runs on the PR 100 accelerator with a cost cache, which is a new engine for their halt hunts.
- PR 156's FAR automaton is confirmed by our own FAR closure. None of our automatic FAR learners finds it. Token
  windows with the same front end as SOC93 fail at every size tried. So the earlier "no FAR certificate" sweeps do
  not rule out certificates of this kind.
- PR 66's halting machine writes its tape in the same 12-gram language as a cluster of pair-word machines (G05, G06,
  G07). One of them, `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`, is already reduced to a proved event system whose
  next event is out of reach of direct simulation. PR 66's block-word level evaluation is the tool to try there.

Tools and raw output: [`../../tools/upstream-screen/`](../../tools/upstream-screen/).

## 1. The decider shapes

| PR | machine(s) | verdict | file on BB6 | shape |
|---|---|---|---|---|
| 157 | `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` and two mirrored, renamed siblings | never halts | `SOBC157.v` | Shift-overflow bouncer counter. The right word is bits written as `b11`, and the left side is a stack of saved bits. The invariant is a **budget inequality**: a recursive `Block` budget over the zero runs of the counter must stay below the head's block plus a slack. Whatever a top event does lands back in the invariant, so top events are bounded, never computed. |
| 158 | `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` and its mirrored E-start sibling | never halts | `FT7Pair.v` | Symbolic run-length runner plus a **call/return block machine**. The invariant `ClA` is a linear inequality `M + 3g + 2z <= H + phi(z,H)` with a residue credit `phi`, found by Bellman-Ford. Pending returns carry continuations (`Stack`). The prefix up to the large regime is computed by `vm_compute`. |
| 159 | `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | halts | `Return436.v` | **Return counting** with Longitudinal `segRLs`/`sideRLs`. The left blank side restores the hub `01010 A>` from `<A 101`. The tape is a word over `{01, 0111, 001}`. Counting the returns lets one checked evaluator run recursively on a suffix. |
| 156 | `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` | never halts | `SOC93.v` (63 lines) | **One-sided FAR certificate** on the mirrored table. The DFA reads from the far end, keeps the 3 nearest bits exactly and the open run of 1s saturated at 8, and tracks a "gap class" (45 classes). A 45-row `push` table moves between classes. It is a compiled form of Koshta's gap recursion. |
| 137 | `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` | halts | `M_1RB0LC_...HHH1RE.v` | Skelet 1-like. The tape is **split at a computed checkpoint** into a low working tape and a high tape. The high tape either halts or returns at a bounded loss of credit, which each call of the low-tape simulator pays. Runs of `001` and `011` are compressed. No schedule is stored. |
| 53 | `1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA` | never halts | `M_1RB0RA_...HHH1RA.v` | **Block stack with segment returns at one hub.** A root invariant plus excursion bounds. The left stack is segments `(z, m)`, and the right stack is digit-run lengths. Only a drain can fail, and its precondition is local. |
| 66 | `1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC` | halts | `Halt_1RB1LB_1RC0RD.v` | **Levels on a binary pair word** (digits `10`/`11`, model shared with `Eqv_WordPairs`). Each level counts a block through every value below `4^(2+2T)`, then divides the counter by 3. It is followed through 14 levels with block words: literals and repeated periods, where only a lower bound and a stride need evaluating. One checked block transducer handles all levels. |
| 92 | `1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD` | never halts | `M_1RB0RE_...0RA0LD.v` | **Tail cycles with a linear budget.** At the hub, M copies of P and K blocks surround a middle word. A tail cycle spends d blocks and adds at least 12d copies of P. The exits are checked at the least admissible K of each residue class, keeping `M + 12K >= 4500`. The cycle graph is generated from six representatives. |
| 102 | `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---` | halts | `M_1RB0LE_...0RBHHH.v` (308 lines) | **Accelerated run to the halt** on the shared PR 100 engine (`PR100RunShared.v`), with a cache of predicted "shifted scan costs". In each sweep a row of weight h and length c becomes weight h+2 and about half the length. |
| 106 | `1RB0LD_0RC0LE_1RD1RA_0RE1RF_1LF0RC_0LA---` | halts | `Rewrite106.v` | **Two signals sharing one return head.** There are 11 local `segRLs` rules at the cut between signals and tape, including the final failure at `0111`. A tape-expression reduction passes whole periodic streams through one column at a time. |

They fall into four kinds. Six are a numerical potential with an inequality: the budget of 157, the inequality
with residue credit of 158, the `M + 12K` budget of 92, the excursion bounds of 53, and the cost cache of 102 and
137. Three are checked rewriting or return evaluators that make a halt computable: 159, 106 and 66. One is a
generated finite automaton: 156.

## 2. Screen 1: relatives of the 13 newly decided machines

**Same table or same run** (`holdouts/related.json`, 10^7 steps). The 157 trio, the 158 pair, and the decided
groups of 137 and 102 have no open member. The only open relative is
`1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`, PR 159's table started elsewhere, with no shared configuration. This is
item 19 (the GoodPair twin), which is already being worked on.

**Near tables** (`tools/upstream-screen/near.py`): all 720 renamings in both orientations, counting differing
transitions. No open machine is one transition away from any of the 13. Eleven are two away, all from PR 102's
machine (`near2.txt`): the PR 93 family (`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` and siblings,
`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF`, `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`,
`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` and their variants). Their pages already say this, and their halt hunts
ran on our port of PR 93's engine (for example 7.9·10^6 fast steps for `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`).
The new fact is that upstream now proves PR 102 on the PR 100 accelerator with a predicted cost cache. **Lead:** port
`ShiftScan.refresh` to these 11 machines' halt hunts. It may reach further per CPU hour than the PR 93 port.

## 3. Screen 2: PR 156's automaton and our FAR learners

`tools/upstream-screen/soc93far.cpp` codes SOC93's `dfa_trans` and runs it through our event-for-event copy of
busycoq's FAR closure (`tools/far/farclosure.h`). On the mirrored table it **closes: 85,769 events, 3,240 DFA states**,
which matches the Coq proof. On the unmirrored table it reaches a halt, as it should. This validates
`farclosure.h` on a second upstream certificate.

Can our generic learners find a certificate like this one? On `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`, both
orientations:

| learner | settings | result |
|---|---|---|
| `tokfar` windows, `or` tokens (the SOC93 front end) | cap 2, 3, 5, 8; window 2 to 10 | no closure |
| `dwfar` (new): SOC93's exact front end, delayed nearest D bits plus run of 1s capped at 8, with the gap class replaced by a window of the last W tokens | D = 0 to 4, W = 3, 5, 7 | reaches a halt every time, up to 7·10^5 DFA states |
| `sigfar` (behavioural signatures) | depth 2 to 6 | reaches a halt |
| `ktfar` (k-tails) | k = 4 to 16 | reaches a halt |

The gap class is not a function of a bounded token window. On sequences of up to 6 tokens it already depends on
more than the last 5. It is a recursive class: 45 classes, each reached by a token sequence of at most 5 runs, with
back edges to shorter classes. The FAR sweeps of 4 to 7 December (tokfar, armc, blkfar) therefore do not exclude
certificates of SOC93's kind. **Lead (for item 8's tool thread or a FAR thread):** learn the class table instead of
enumerating windows. Keep SOC93's front end. Start from the class "exact token sequence since the last run of 5 or
more", and merge classes by refinement when the closure meets a halt, with `farclosure.h` as the teacher.

## 4. Screen 3: do open machines write the same tape words?

`tools/upstream-screen/samp.c` records 21 tapes (steps 10^7 to 2·10^7) of each of the 460 open and 13 newly decided
machines. `kg.py` then compares their 12-gram languages, with each decided machine in both orientations. A match
needs the decided machine's 12-grams to cover at least 98% of the open machine's 12-gram occurrences and the other
way round, and a high Jaccard index of the two 12-gram sets. The top ten per proof are in `kgram12-top.tsv`. This is
a cheap fingerprint, nothing more. Machines that write pair words (no `00` inside) look alike for that reason alone.

| proof | best open matches (Jaccard of 12-gram sets) | reading |
|---|---|---|
| 159 | `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` (0.993) | the twin, as in Screen 1 |
| 102 | the PR 93 family (0.51 to 0.68) | as in Screen 1 |
| 66 | `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB`, `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB`, `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` and three more with the same 127-gram set (0.87); `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` (0.82); `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` (0.81); `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` and `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` (0.76) | pair-word machines of G05, G06 and G07 |
| 137 | `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` (0.37, 99% coverage both ways) | weak |
| 156, 157, 158, 92, 53, 106 | nothing above 0.31 | no look-alike |

The PR 66 cluster is the one worth a look. PR 66 is a halting proof on pair words: levels whose counter is divided
by 3, evaluated symbolically far beyond simulation, as block words with only a lower bound and a stride. G06's
`1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` (bbchallenge 74982) and its mirrored, restarted copy
`1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` are already reduced, in Lean, to an event system: a carry that runs
through all the digits either sets the last cell, adds a digit, turns the wall into digits, or halts. The first
event comes at about 1.96·10^20 steps. The next is about 2.25·10^10 sweeps later, and its kind is unknown. **Lead:**
represent the counter and wall as PR 66-style block words and evaluate the carry-through events symbolically, to
find the kind of each following event, and so a halt or a pattern. The G07 reservoir machines
(`1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB`, `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`) have the same "next
event is out of reach" shape.

## 5. What is not screened here

- **The inequality templates (157, 158, 92, 53) on block-level models.** No cheap screen tests a potential
  inequality. That needs a machine's block model and an LP over its cases, which is item 8 (the automatic
  potential finder) and item 14. The 18 December note tried 158's inequality by hand on three pages
  (`pr158-inequality-transfer-dec18.md`), and the 17 December note named three Manchester-counter candidates for 157's
  budget (`busycoq-pr157-dec17.md`, follow-up 1). Both remain the right first customers for item 8.
- **106-style rewriting.** The lap-carry transducer screen of 26 November (`followup/lap-carry-transducers.md`)
  already looked for sweeps that are finite transducers on all 608 machines.

## Reproduce

```
cd tools/upstream-screen
python3 near.py                                   # Screen 1, near tables (about 1 minute)
g++ -O2 -o soc93far soc93far.cpp && ./soc93far 1LB0LD_1RC1LE_0RD1RC_1LA0RA_1LF0LC_---1LA   # status 0 = closed
g++ -O2 -o dwfar dwfar.cpp && ./dwfar 1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA 1 3 8 5      # MIRROR D CAP W
./runall.sh                                       # Screen 3 (about 15 s to sample, 10 s to compare)
```
