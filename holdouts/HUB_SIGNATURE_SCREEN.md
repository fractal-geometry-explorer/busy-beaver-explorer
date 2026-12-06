# Hub-signature screen for twins (6 December 2026)

Item 36 of the 6 December leads list: compare the holdouts at the level of their **hub**, the few cells the head
visits most (the cut that the blockjump accelerator of
[`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`](1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/blockjump/README.md)
uses), and look for pairs whose hub sees the same stream of excursions although their tapes differ cell by cell.
The two earlier screens ([EQUIVALENCES.md](EQUIVALENCES.md), cell-level re-sync, and
[REDUCED_EQUIVALENCE_SCREEN.md](REDUCED_EQUIVALENCE_SCREEN.md), turning points up to affine maps) both compare tape
extents; this one compares what happens next to the hub.

**Result.** Two links that look real (the first, on follow-up, partly known already), one weaker one, and a long tail of matches that only say "both are binary
counters for a while". None decides a machine. All of it is heuristic (simulation, 10^9 to 2·10^9 steps per machine).

| Machines | What they share | Evidence | Use |
|---|---|---|---|
| [`1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA`](1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA/README.md) (and its sibling [`1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA`](1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA/README.md)) with [`1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF`](1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF/README.md), mirrored | The same nested binary counter. Both READMEs derived it independently: a counter tick `M_k` of `3·2^(k+2) − 6` steps there, an odd round `[.., A, 2k+1] → [.., A, 2k+3]` of `3·2^((n+3)/2) − 6 = 3·2^(k+2) − 6` steps here, each a recursion in which every level borrows one cell from the block in front. The resets (overflows) differ. | Excursion depths out of the hub are equal, depth for depth, mirrored, over long stretches (81% of the first 4,000 deep excursions match exactly); 293 rare hub windows shared, similarity 0.97. Table distance 7 with A fixed; but the sibling `1RB0RA_0RC0LD_…` is 168016's own table started in state F (listed in `related.json`; screen step 3 missed it because `tdist.py` keeps A as the start), and `1RB0RA_0RC0LE_…` differs from it in one transition. Follow-up below. | Done (follow-up below): the accelerator, ported, takes all three far past their earlier runs. |
| [`1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`](1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/README.md), [`1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`](1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/README.md) and, mirrored, [`1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`](1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC/README.md) | One register system on the 7-cell word `1111110` and long runs of 1s ("one w becomes fifteen 1s"; "growth about 15/7"; "nested counter on `1^6 0` and `1^5 0`"). At 3·10^7 steps the first two end in the same gadget `1^N 0 1^7 1^15 0 1^7 0^2 1^5`, and all three hold `w^n` blocks next to a long run of 1s. | Hub windows shared on every stretch of all three runs (coverage 1.0); the deep excursions climb in the same steps of 12 cells (`L13 R73 L25 R92 L37 …` against `L10 R76 L22 R95 L34 …`). Tables 7 or 8 apart; filed in three work groups (G02, G03, G07) and two 13 November families (F01 for 39050 and 92170, F10 for 180047), with no cross-reference between their READMEs. | Read the three READMEs as one machine: a rule proved for one (for example 180047's round lemma in Lean) is a candidate rule for the other two. |
| [`1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE---`](1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE---/README.md) with [`1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF`](1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF/README.md) | Weaker: both a block that grows in doubling or quadrupling time with a word driven by `2^k` excursions (the "clock" type). | 28 rare windows, alignment 0.49, coverage 1.0. Not checked further. | — |

The rest of the top of the list (see `hubsig/candidates.json`) is of two kinds:

- **Generic binary-counter phases.** Pairs such as `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` with
  `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` match on every window of the first 20,000 excursions (similarity 1.0)
  because for that long both run a binary counter whose other side is visited at the same places of the ruler sequence.
  Their resets are unrelated. The screen cannot tell these apart from real twins on a 10^9-step horizon; a longer
  horizon (or blockjump's per-jump hub streams) is what would.
- **Known or nearly known relations.** For example `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` with the R09 table
  (`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` and siblings): the R09 entry of [FAMILIES.md](FAMILIES.md) already
  places the separator counter one transition from that table.

## Method

1. **Excursion stream** (`hubsig/hubx.c`). Run the machine for 10^9 steps. Every 2^20 steps (or 4× the tape width, if
   larger) the hub is re-chosen as the busiest cell of the last stretch, `±2` cells; it moves only if the new window
   was visited more than twice as often as the old one. An *excursion* starts when the head leaves the hub to one side
   and ends when it comes back; the record is (side, entry state, return state, depth, length). The first 10^7 steps
   are skipped, at most 20,000 excursions are kept. 608 machines take 3 minutes on 4 cores.
2. **Signatures** (`hubsig/match.py`). Excursions shallower than 4 cells are dropped. Every window of 32 consecutive
   excursions becomes a word over (side, level), where the levels of each side are the window's depths grouped by
   gaps of more than 25%, so any monotone change of digit width or offset gives the same word. Both orientations are
   tried (mirror) and the smaller word is kept. Words with fewer than 3 letters or a period of at most 8 are dropped.
3. **Pairs.** Two machines are paired by the number of words they share that occur in at most six machines.
   2,136 pairs share at least one; `hubsig/classify.py` removes the 786 with a recorded link (the known-relation union of
   the 4 December screen, the same work group, or both machines named in the same file of `holdouts/` that names at
   most 40 machines). Of the 1,350 left, 193 share at least 10 words with similarity (shared / fewer of the two) of at least 0.1.
4. **Alignment** (`hubsig/verify2.py`). For those 193, both machines are rerun from step 0 (2·10^9 steps) and the
   first 1,200 excursions of depth at least 6 are aligned with a longest-matching-blocks diff: exact (side, depth)
   agreement, and agreement up to one affine map `d' = r·d + c` fitted on the aligned pairs. The table distance up to
   renaming and mirror (`hubsig/tdist.py`) and the family ids of `families.json` are added. The table in
   `candidates.json` is sorted by the better of the two agreements.
5. The top 30 were looked at by hand (excursion streams side by side, tapes at 3·10^7 steps, the two READMEs).

```sh
cd holdouts/hubsig && gcc -O2 -o hubx hubx.c
cut -d' ' -f2 BB6_holdouts_608.txt > ms.txt; mkdir -p out
xargs -P4 -I{} sh -c './hubx "{}" 1000000000 10000000 20000 > out/"{}".txt' < ms.txt
python3 match.py pairs.json && python3 classify.py pairs.json cls.json 40
python3 verify2.py <machine1> <machine2>          # writes its runs to out0/
```

## Limits

- The horizon is short: 20,000 excursions after 10^7 steps covers the counting phase of most counters and few of
  their resets, which is where twins and look-alikes differ. Running the same signature on the hub streams of the
  generic blockjump (once it exists) would reach the resets.
- A moving hub (bouncers, translated cyclers) gives a stream that depends on when the hub is re-chosen, so those
  machines are under-matched; 5 of the 608 gave no usable window at all.
- A match is a lead for a proof, not a proof: none of the pairs above has a simulation relation yet.

## Follow-up: the nested-counter trio (6 December 2026)

- `1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA` (48098) is the table of `1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF`
  (168016) mirrored, with the states renamed, started in state F. `related.json` had the pair, but the two READMEs
  worked out the system separately. New: `lean/SameTable.lean` in 48098's folder proves in the kernel that 48098
  halts from blank tape iff 168016's table does from state F, and step by step the two tables agree at every phase.
  Started from the same list, the two reach the same next list in the same number of steps (7 of 7 compared).
- `py/accel.py` in 48098's folder is 168016's accelerator ported: a run-length tape, shift rules, and the moves `G(r, k)`
  of `lean/Recursion.lean`, with runs of counter steps done at once. It agrees with the older `py/hybrid.py` at every
  visit of the left end up to 10^60 steps, for 48098 and for its sibling
  `1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA` (54294). Started in state D, it reproduces 168016's own accelerator at
  all 12 phase starts up to 10^4300. Results, all without a halt: 48098 to about 10^97,322 steps (was 10^559),
  54294 to about 10^137,955 (was 10^75), and 168016 to about 10^86,695 (was 10^4300, where its own accelerator stops
  at Python's limit on printing integers).
- 54294 shares the counter (same moves, same step counts) but not the resets: from `[5, 3]` it reaches `[23, 12]`,
  where 168016's table reaches `[22, 9]`.
- All three were already decided (never halt) by DeepMind's outside Lean proof. This repository's own question stays
  the reset map.
