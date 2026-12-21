# Right-end residue of the 1RB1LC binary/Fibonacci pair (8 December 2026)

Thread "Prove rebuilds avoid 1 mod 3 last blocks" (step 2 of the #136 next-steps list in
`notes/upstream-lessons/pr136-generalization.md`). Machines:

- `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` (binary counter, bbchallenge 56057)
- `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` (Fibonacci sibling, 148028)

## 1. The halt condition as a residue of the word

At an overflow event the tape is `C>0 (1 0)^z W`, W read in cell pairs (`1 0` = digit 0, `1 1` = digit 1).
Let **k = the number of trailing 1 digits of W**. The last block of 1s on the tape is then 2k cells long
(a run of j inner 1 digits gives a block of 2j + 1 cells; the final run has no closing `1 0`).

- Binary machine: Lean `edge_stops` (halt iff the last block, entered in E, is 1 mod 3). 2k ≡ 1 (mod 3) iff
  **k ≡ 2 (mod 3)**. A right sweep entered in E passes an inner block only if it is 1 mod 3, that is a run of
  1 digits of length 0 mod 3, and turns back otherwise.
- Sibling: Lean `halts_iff_edge` (halt iff F reaches the blank at the right). On 1s the sweep cycles B -> D -> E;
  entered in B the last block reaches the blank in E (then F on blank, halt) iff its length is 2 mod 3, again
  **k ≡ 2 (mod 3)**.

So for both machines the question is whether k ≡ 2 (mod 3) can hold at a moment when a sweep reaches the end.

## 2. What the run does with k

`events_to_1.5e67.txt` (binary, accelerated run, 1,271 events to 1.497·10^67 steps, 29 rebuilds): k is 3 at
1,230 events, 4 at 20, 6 at 14, 7 at 6, 1 at 1. **k mod 3 is never 2** (0 at 1,244 events, 1 at 27).
Sibling, direct C run to 2.2·10^9 steps (`sib_chain.txt`): 149 events, k mod 3 never 2.

The epoch cycle of k (standard tail `(1 1 b)^m 1^k`, the slots of R three digits apart):

| step of the epoch | end of the tape visited? | k |
|---|---|---|
| ordinary carries | no | unchanged (3) |
| marker reaches the last slot (top bit of R set) | no | 3 -> 6 (+3 per top 1 bit) |
| R overflows (carry out of the top slot) | yes: E then B (binary), D then B (sibling) | -> 4 |
| rebuild | yes: B | -> 3 |

## 3. The end-visit outcome depends only on k mod 3 (perturbation test)

`kvar2.py` / `kvar3.py`: for every real event whose transition visits the right end, replace the trailing run by
k' = 1..9 ones and run to the next event (exact C simulator `ev.c`). Outputs `kvar_binary.out`,
`kvar_binary_late.out`, `kvar_sibling.out`. With a standard tail (all rows from 1.5·10^6 steps on, both machines):

| k' mod 3 | outcome | next k |
|---|---|---|
| 2 | **halt** at this end visit | - |
| 0 | R overflow: end visits E,B (sibling D,B), no rebuild yet | 4 (≡ 1) |
| 1 | rebuild: end visit B | 3 (≡ 0) |

Exceptions, all safe: k' = 1 exactly gives a next k of 2 or 5 in some sibling rows (a later halt would follow), but
the run never has k = 1 after a carry; rows whose tail has only 2 slots (early epochs) give EBB/BEBB variants with
next k in {3, 4, 7}.

`pert.py` (binary, event at step 15,067,015, z = 10, the event before the rebuild of 17,682,600): the rebuild writes
the same tail `... (110)^m 111` (k = 3) **for every z from 10 to 21 and every tail slot count 0 to 10**; only its
duration changes (it doubles per tail slot: the rebuild counts through the tail). k' ≡ 2 halts in all cases.

So the residue map ρ = k mod 3 is: 0 -> 1 (overflow) -> 0 (rebuild), with 2 absorbing (= halt), and the ordinary
and marker carries add multiples of 3 as long as the last slots are three digits apart. Since every rebuild in the
run writes k = 3, ρ never reaches 2.

## 4. What a proof still needs

1. **Locality of the end visits**: the right end is reached only at the R overflow and at the rebuild, and what
   happens there depends only on the tail `(1 1 b)^m 1^k` (m ≥ 3). Empirically true; a proof needs the tick laws
   for all layouts (still open, the Lean certificate checks only the layouts the run meets).
2. **The rebuild writes k = 3** (from k ≡ 1). Robust under every perturbation tried (z, slot count, k ∈ {1,4,7,10}),
   which suggests it is a local fact about the tail, provable once the rebuild's end phase is written as shift rules.
   Its end phase grows a unary block at the end of the tape by 6 cells (one tail slot) per round, then cuts it back
   to `(1^5 0)^m 1^6` cells (`plain.py` trace of the rebuild at 1.77·10^7 steps).
3. **Merges add 0 mod 3**: needs the last slots to stay three digits apart. In the early epochs (tails like
   `...1 0 1 0 1 1 1`) a carry took k from 3 to 7 without visiting the end, so this is a property of the tail layout.

**A risk to watch.** The number of standard `(1 1 b)` slots that the rebuild leaves at the end of W falls by 2
every two epochs: 17, 17, 18, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8, 5, 6 (rebuilds from 1.77·10^7 to 1.5·10^67
steps). At this rate it reaches 0 to 2 about six epochs after 10^67. The perturbation test says k ≡ 2 still halts
and k ∈ {3, 4} is still safe with 0 to 2 slots, but carries through a non-standard tail can add 4 instead of 3
(section 4.3), so this is where a halt could appear. Following the run that far needs the accelerated simulator
past 10^100 steps (it took about 40 minutes to reach 1.5·10^67).

## 5. For PR 136's method (step 4)

The deciding quantity is a residue (k mod 3), and the map on it is finite: two non-halting states and one halting
state, with the outcome of each end visit fixed by the residue alone. It is not a regime-A counter (nothing is
counted mod 2^M); the residue is carried by the word's tail, and the counters only decide *when* the end is visited.
A residue proof is therefore a 3-state invariant, and its missing parts are items 1 to 3 above, all statements about
the tail of the word, not about the size of z or R.

## Files

- `ev.c`: exact event-to-event simulator from `z W` (any machine with the same event shape: `./ev NEV MAXSTEPS [MACHINE]`)
- `kvar2.py GAP T0` (binary, reads `events_to_1.5e67.txt` as ev100.txt), `kvar3.py GAP T0 EVENTS MACHINE` (any)
- `pert.py`: z, slot-count and k variations of one pre-rebuild event
- `trans.py`: k transitions along a chain (`chain11.txt` binary to 8.5·10^9, `sib_chain.txt` sibling to 2.2·10^9)
- `accel.py` copy and `dump.py`/`entries.py`: right-end arrival logs from the accelerated simulator (`run45.json`)
