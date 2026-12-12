# Generalizing the visit counter of busycoq #152 to #155 (12 December 2026)

FireflySentinel's proofs (see [`upstream-prs-150-155-dec12.md`](upstream-prs-150-155-dec12.md)) rest on one
observation. A visit to a half-tape acts on fixed-width letters by rules of the form V(c X) = c' V^k(X). So V^a
applied to a whole word can be computed by passing one integer through the word. This note makes that observation
into a general tool and runs it on every open holdout. Tools are in [`tools/visit-carry/`](tools/visit-carry/).

## Result

- **Detector.** `ratios.py` checks every machine, every pair of entry and exit states, both sides, and letter widths
  2 to 6. It looks for letters whose visit orbit stays inside the rules. Each letter gets a ratio: calls passed on per
  visit received, averaged over its orbit's cycle. An "amplifier" has ratio > 1 (like D = 1100, ratio 2) and a "digit"
  has ratio < 1 (binary digits, ratio 1/2). The nested-counter mechanism needs both. **12 open machines have both**:
  the four #152 to #155 machines and 8 others. The 8 form two families, with digits in base 4 (ratio 1/4) and
  amplifiers of ratio 2 or 4.
- **Lazy simulator.** `lazy3.py` is a two-sided simulator in which each letter of a side's tail stores a count of
  pending visits. One visit costs O(1), and pending visits are applied by the letter's orbit arithmetic only when the
  head needs to read that letter. A side whose blank letter has no rule can *overflow*: a call chain reaches the blank
  end and returns in a different state. The simulator tracks the side's capacity (visits it can absorb before an
  overflow). At an overflow it rebuilds the exact raw tape as a stack of frames, each letter holding its cells at the
  moment of its overflowing call, and continues raw. It also counts raw steps exactly.
- **Validation.** On all 12 machines, every lazy configuration (head position, state, and 24 cells on each side)
  occurs, in order, in a raw run from blank tape. The raw-step counts agree exactly with the raw run at the checked
  snapshots (`validate3.py`).
- **Speed (60 s of Python per machine, `bench60.jsonl`):**

| machine | raw-equivalent steps | speedup over raw |
|---|---|---|
| `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` (#155) | 6.3·10^11 | 576,000x |
| `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` (#154) | 6.0·10^11 | 600,000x |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` (#152) | 6.4·10^14 | 5,430,000x |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` (#153) | 6.0·10^14 | 5,428,000x |
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | 9.9·10^7 | 1x |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | 9.8·10^7 | 1x |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 4.9·10^8 | 5x |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 1.1·10^8 | 1x |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 1.6·10^8 | 2x |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 1.8·10^8 | 2x |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | 1.5·10^9 | 17x |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | 9.6·10^7 | 1x |

**No machine is decided.** The tool works where the #152 to #155 structure is real: about 10^6 times faster there.
On the 8 new machines the letter systems exist and are used, since overflows happen and are handled exactly. But most
of the work happens in a region the fixed-width letters do not cover. In those runs that region is a word over
*variable-width* blocks such as `10`, `110` and `1110`. In our status pages these machines are described as "clock
and word map" (G11), "two-level counter on odd blocks" and "word with two counters" (G12). They are the same
mechanism, but the letters are not all the same width.

## What the generalization needs next

1. **Variable-width letters (a prefix code).** Allow letter sets like {10, 110, 1110, ...}, with c' of another width.
   Visit rules are found the same way, and only the parser and the tail bookkeeping change. This should cover the
   concrete regions of the 8 new machines. It is the step most likely to give them the same 10^6 speedup.
2. **Batching top-level rounds.** Even on the #152 to #155 machines, every top-level round is still simulated: one
   visit per round, 256,000 rounds per epoch for #154 and #155. The PRs batch rounds with an evaluator (`evRn`) and then
   with the word map `advance`. A general version: hash the configuration *without* the pending counts. When it repeats,
   and only the pending counts have changed, jump many periods at once up to the next capacity or carry event.
3. **Invariant search.** With epoch maps in hand, the #152 to #155 closing argument (a fixed prefix, a fixed suffix and
   one linear inequality read by a small integer automaton) can be searched for mechanically: fit the automaton
   registers to the epoch words, then check closure.

## Files

- `visit_screen.py`: the `visit()` primitive (calls on the opaque rest of the tape).
- `letters.py`: closed letter systems containing the blank letter.
- `ratios.py` and `ratios.jsonl`: amplifier and digit letters for every open machine (12 machines, 24 systems).
- `lazy3.py`: the two-sided lazy simulator with overflow frames and exact raw-step counts.
- `validate3.py`: checks a lazy run against a raw run. Usage: `validate3.py TM F,B,l|- F,B,l|- SNAPSHOTS EVERY [MAXRAW]`.
  The two specs are the left and right letter systems.
- `bench.py` and `bench60.jsonl`: the speed table above.
