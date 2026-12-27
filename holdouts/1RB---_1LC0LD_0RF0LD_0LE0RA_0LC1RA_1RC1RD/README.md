# 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD

bbchallenge id 70770. Group G01. **Two-level Collatz**: a number n is multiplied by 3/2 or 9/8 per pass, and a
small counter k in the tail word moves by −2…+1 or is multiplied by 3/2. The map covers every configuration except
Z_k with n < 12k + 12, the only place a halt can come from. **The map is proved in Lean's kernel** for every tail
and n outside that region, and the orbit from blank tape is checked in Lean for more than 750 million passes (no halt in
10^149,000,000 steps). **The region is mapped in Lean too** (`lean/ZMap.lean`, `zregion`): from Z_k with n < 12k + 12 the
machine halts in that pass exactly when k is odd and n = 12k + 9, and otherwise reaches a next E-event with an
explicit new tail. **The exits are closed for k < 20** (`lean/ExitMap.lean`, native): every one of the 2,502 other
region starts with k < 20 halts (7 do) or is back at a tail of the map within 12 passes, so the machine halts exactly
when the orbit of the extended map does, as long as that orbit never meets a region start with k ≥ 20
(`halts_iff_blank`). **With no hypothesis** (`lean/Hybrid.lean`, kernel): the machine halts iff a hybrid run halts
that follows the map and, at a region start the map does not cover, runs the machine step by step until the next
E-event it can read (`halts_iff_hybrid_kernel`). Open; probviously non-halting, because k would have to catch up with n.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 1LC | 0LD |
| C | 0RF | 0LD |
| D | 0LE | 0RA |
| E | 0LC | 1RA |
| F | 1RC | 1RD |

## What it does

Sample the run at an **E-event**: the head, in state E, at the left end of the tape on the first of six 0s,

    E> 0^6 (10)^n T            (blank beyond T; n maximal)

From blank tape the first is (T, n) = (`1`, 0) at step 18. The tail T is always one of

    1,    X_k = 000 (10)^k 1,    Y_k = 11 (01)^k,    Z_k = 000 (10)^k 0001

and the next E-event is:

| tail | rule |
|---|---|
| `1` | n even → (`1`, (3n+6)/2); n odd → (X_0, (3n+1)/2) |
| Z_k | n even → (`1`, (3n−d)/2); n odd → (X_0, (3n−d−5)/2), d = 6⌊(3k−2)/2⌋; **valid for n ≥ 12k+12** |
| X_k | n' = (9n+c)/8, by n mod 8 = 0…7: Y_{k−1}, Y_k, X_{k+1}, X_k, X_{k+1}, Y_{k−2}, Y_{k−1}, M(k); c = 24, 15, −2, 13, 4, 27, 18, 1 |
| Y_k | n' = (9n+c)/8, by n mod 8 = 0…7: Y_{k−2}, Y_{k−1}, M(k), Y_{k−1}, Y_k, X_{k+1}, X_k, X_{k+1}; c = 24, 15, −2, 21, 12, −5, 10, 1 |

Here M(k) = X_{3k/2+3} for even k and Z_{(3k+1)/2} for odd k. An index below 0 gives the tail `1`, except that X_0
at n ≡ 5 gives X_0 (c = 19) and Y_0 at n ≡ 0 gives X_0 (c = 16). So the run alternates between phases of 3/2 passes
(tail `1`) and phases of 9/8 passes (X/Y tails), in which the small counter k wanders by −2…+1 and grows by half at
1 pass in 8. A phase ends when k runs out, or at a Z_k, which subtracts about 4.5k in a 3/2 pass.

From blank tape: n = 0, 3, 5, 8, 12, 21, 32, 39, …, (`1`, 48351) at step 2.1·10¹⁰.

**Halting condition.** The X and Y rules hold for every n ≥ 0, and the Z rule for n ≥ 12k + 12. Below that bound
the n-block runs out before the tail block does, and the machine can halt (for example from Z_15 with n = 189).

**The region Z_k, n < 12k + 12.** There the whole pass is the 9/8 phase of a Z tail: each group of nine rounds
uses 24 of n and 2 of k, so the pass ends with n' = (9n + c)/8 and the rest of the tail block, about k − n/12,
still on the tape, followed by a new end word. Writing n = 24j + 24 + r (r < 24) and k = 2j + s, the next E-event
depends only on r and s (generic in the rest s − C_r):

| n mod 24 | next tail (e = s − C_r ≥ 0) |
|---|---|
| 0, 1, 5, 6 | `11 (01)^e 00001` |
| 8, 9, 13, 14 | `11 (01)^e 001` |
| 16, 17, 21, 22 | `11 (01)^e 1` |
| 2, 19, 20 | Z_{e+c} = `000 (10)^(e+c) 0001` |
| 3, 4, 10 | `000 (10)^(e+c) 01` |
| 11, 12, 18 | `000 (10)^(e+c) 11` |
| 7, 15, 23 | by s mod 8: X, `000 (10)^b 11`, `000 (10)^b 000101`, Z_b or `000 (10)^b 000 (10)^3 1`, with b = 9e + c |

For n ≡ 7 (mod 8) the rest of the block is itself multiplied by 9/8 (rounds `L (01)^(9i+c) 000 (10)^(8x+y) 0001 B>`,
the same mechanism one level down). Near the boundary (s small) the tail becomes a short word, often `1` or X_0.
**The only halts are k odd, n = 12k + 9** (`(10)^(27j+28) A> 1` after the pass). Proved in Lean's kernel for every
k and n (`zregion`, below). The new tails are not among 1, X, Y, Z: followed by direct simulation, the 1,248 region
starts with k < 14 return to the mapped tails within 11 passes (1,220 of them), halt (15: the 7 of the line
n = 12k + 9, and 8 more one to nine passes later, e.g. Z_3 at n = 23, Z_4 at n = 20, Z_12 at n = 3), or start at
n = 2, where Z_k gives Z_{k+1} at n = 2 forever (13).

**The exits of the region.** The new tails are not a small family. Followed by direct simulation, the 4,320 region
starts with 14 ≤ k < 30 meet 57 shapes of tail words on the way back (`11 (01)^a 0^b 1`, `000 (10)^a 000 (10)^b 1`,
`(0001010)^a 101`, …), and the list grows with k. An end word after a tail is rewritten in every pass, not carried
along: X_k, Y_k or Z_k followed by `0001` gives the map's next event with `0001` still behind it in only 26, 9 and 0
of 240 starts (`py/exit_survey.py suffix`). So instead of a map on lists of blocks, the exits are closed for small k
by a table. `py/gen_exits.py 20` follows each of the 2,502 region starts with k < 20 (other than n = 2 and the
halting line, which ZMap.lean handles for every k) to its fate, and `lean/ExitTab.lean` checks every entry with the
list simulator of `tools/lean/TM/Fin.lean` (`exitTab_ok`, compiled evaluation, about 9 minutes): 7 halt within 6
passes, at (k, n) = (3, 23), (6, 15), (7, 41), (8, 40), (14, 90), (15, 60), (16, 59); the others reach an E-event
with tail 1, X, Y or Z within 12 passes (615 in one pass, 1,139 in two). `lean/ExitMap.lean` then extends the map
(`step2`: the map, n = 2, the halting line, Z_0 with n ≥ 24, and the table) and proves

- `exit_reenters`: every region start with k < 20 halts, or reaches an E-event where the map applies (or n = 2), or
  reaches a region start with k ≥ 20 (the block can grow: Z_17 at n = 7 goes to Z_20 at n = 8);
- `halts_iff_blank`: if the extended orbit from blank tape never meets a region start with k ≥ 20, the machine
  halts if and only if that orbit reaches a halt.

The same table for k < 30 (5,547 starts, 14 halts, back within 16 passes) passes too, in 45 minutes; it is not the
committed one, to keep `check.sh` short.

**Heuristic.** k is reset at every phase and grows by half only at 1 pass in 8 (and only when it is even), while n
grows at every pass. Along the orbit the fraction of Z-events with k ≥ K falls like K^−1.1 to K^−1.7 (0.6% for
K = 100, 0.04% for K = 1000). The chance of some phase reaching k ≈ n/12 is therefore about (n/12)^−1.2 per phase,
about 10⁻⁵ at the end of direct simulation and negligible after that. The tightest Z-event of the orbit is at pass 28
(n = 3989, k = 5), with n/(12k+12) = 55; after pass 70 the ratio is above 10⁶.

**The hybrid orbit, far (14 December 2026, brainstorm-50-dec14 item 31).** `halts_iff_hybrid_kernel` falls back to
machine steps only at region starts, so the orbit of the map is the hybrid run for as long as it meets none.
`py/hybrid_far.py` (the map of `py/emap.py` with gmpy2, run under longrun) follows it for **3·10<sup>7</sup> passes,
300 times the 10<sup>5</sup> of `orbit_100k`: no region start (no stuck node), so no halt.** n then has 2,411,287
digits (by the n² growth of the step count, as at 10<sup>5</sup> passes, roughly 10<sup>4,800,000</sup> steps; an
estimate, not summed). There were 1,150,468 Z-events and 2,360,894 returns to tail `1`; the largest index is
still k = 43,343 (passes 10<sup>6</sup> to 10<sup>7</sup>; at most 27,245 after 10<sup>7</sup>). The tightest Z-event
is still pass 28; the smallest n/(12k+12) is above 2<sup>26,782</sup> for passes 10<sup>5</sup> to 10<sup>6</sup>, above
2<sup>267,689</sup> for 10<sup>6</sup> to 10<sup>7</sup> and above 2<sup>2,668,967</sup> for 10<sup>7</sup> to
3·10<sup>7</sup>,: k stays tiny next to n, so a halt is as far away as before. Job
`1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD-hybrid-far` (about 70 minutes, one core).

## What is proved

| level | result | where |
|---|---|---|
| kernel | the halting configurations; no halt in 10⁴ steps | `lean/Blank.lean` (generated) |
| native | no halt in 10⁷ steps | `lean/Blank.lean` |
| kernel | **the map**: for every tail T and every n, except Z_k with k = 0 or n < 12k + 12, the machine goes from `Ev n T` to the E-event `next T n` gives, in exactly the number of steps it gives (`next_sound`; axioms propext, Quot.sound) | `lean/Map.lean`, `lean/Cases.lean` |
| kernel | blank tape reaches `Ev 0 .one` in 18 steps (`init_E`); the first 3,000 passes stay in the proved region, so no halt in the first 10⁴⁵⁰ steps (`orbit_3k`, `no_halt_3k`); pass 37 is at step 20,999,239,576, as direct simulation finds (`orbitT_37`) | `lean/Orbit.lean` |
| native | the first 10⁵ passes stay in the proved region: no halt in the first 10¹⁶⁰⁰⁰ steps (`orbit_100k`, `no_halt_100k`) | `lean/Orbit.lean` |
| native | more than 750 million passes, many at once from the low digits of n: no halt in the first 10^149,000,000 steps (`no_halt_far`, 16 minutes) | `lean/Walk.lean`, `lean/FarRun.lean`, `tools/lean/TM/MixedWalk.lean` |
| kernel | **the region**: for every k and n with n < 12k + 12 (and Z_0 with any n), `Ev n (.Z k)` halts in its pass iff k is odd and n = 12k + 9 (`zregion_halt`), and otherwise reaches an E-event `EvT n' T = E> 0^6 (10)^n' T` (`zregion_ev`); the 190 lemmas `zw_<case>` give n', T and the step count of each family (axioms propext, Classical.choice, Quot.sound) | `lean/ZMap.lean`, `lean/ZRegion0.lean` … `ZRegion5.lean` |
| kernel | **leaving the map is rare**: among any 8^j values of n in a row from N on, with tail `1`, at most a share 100/N leaves the map within j passes (`rare`; `rare_tail` for the other tails) | `lean/Rare.lean` |
| native | **the exits for k < 20**: a fate for each of the 2,502 region starts with k < 20 besides n = 2 and the halting line, each checked by the list simulator (`exitTab_ok`); every start halts, returns to the map, or reaches a region start with k ≥ 20 (`exit_reenters`); halting from blank tape is exactly halting of the extended orbit while it avoids region starts with k ≥ 20 (`halts_iff_blank`). Axioms: propext, Classical.choice, Quot.sound, and the native_decide of `exitTab_ok` | `lean/Exits.lean`, `lean/ExitTab.lean` (`py/gen_exits.py 20`), `lean/ExitMap.lean` |
| kernel | **a halts-iff with no hypothesis** (10 December): the hybrid run of `tools/lean/TM/Hybrid.lean` applies the extended map at E-events and, where it is stuck, runs the machine one step at a time and reads the configuration back as an E-event `Ev n T` when it is one. `halts_iff_hybrid_kernel`: the machine halts from blank tape iff the hybrid run of the table-free map (`step1`) from `Ev 0 .one` reaches `halt` (axioms propext, Classical.choice, Quot.sound only); `halts_iff_hybrid`: the same with the exit table (adds the native_decide of `exitTab_ok`); `hrun_of_orbit2`: while the orbit of `step2` is not stuck, the hybrid run is that orbit; `reenter_Z20`: from Z_20 at n = 8 (where `step2` is stuck) the run reads Z_16 at n = 17 after 8,510 steps and is back on `step2`. Excluding the stuck case itself is as hard as the halting question (a halt also needs k to catch up with n), so this is the strongest form the statement can take without a theory of the exits | `lean/Hybrid.lean` |
| native | the same table for k < 30 (5,547 starts), checked by hand in 45 minutes | `py/gen_exits.py 30`, then `lean/check.sh` |
| trusted | the exits do not form a small family: 57 shapes of tail words for 14 ≤ k < 30; an end word after a tail is rewritten in every pass | `py/exit_survey.py follow 14 30`, `py/exit_survey.py suffix` |
| trusted | the region families against direct simulation: all 8,040 region starts with k < 36, and 300 random starts with k < 300, no mismatch | `py/zmap.py check 36`, `py/zmap.py sample 300` |
| trusted | what follows a region start: of the 1,248 with k < 14, 1,220 reach a mapped tail within 11 passes, 15 halt, 13 loop at n = 2 | above |
| trusted | the map against direct simulation: a grid of every tail with k < 25 at 120 values of n each (Z_k from n = 12k+12): 9120 starts, no mismatch; 200 rules measured independently by direct simulation agree | `py/emap.py grid 25 120`, `py/emap.py rule`, `py/rules.json` |
| trusted | the 38 E-events of the blank run up to 2.1·10¹⁰ steps follow the map | `py/emap.py blank 2.2e10` |
| trusted | 10⁶ passes from (`1`, 0): n then has 80,583 digits, k never above 2,972, tightest margin n/(12k+12) still 55 (pass 28); 7.4·10⁶ passes of a 10⁷ run: largest k 22,853 (near pass 1.5·10⁶, n with about 112,000 digits) | `py/margins.py 1e6`, `py/margins.py 1e7` |
| heuristic | a halt needs k ≈ n/12; chance about (n/12)^−1.2 per phase | above |

### How the map is proved

`py/gen_map.py` writes `lean/Cases.lean`: 83 case theorems, one per family of E-events (tail `1` by n mod 2; X_k
and Y_k by n mod 8 with n = 8m+8+r or n = r, and k generic from some K on plus the k < K left over, or by parity of
k where the next tail is M(k); Z_k by the parities of k and n, with n = 24j + 2z + c). Each theorem is a chain of
segments proved by the symbolic simulator (`py/symtm2.py`, a copy of `tools/py/bbtools/symtm.py` that also crosses a
repeat with literal cells between it and the head, and splits long literal runs into segments of 40 steps) and of
loops: `srX`, `srY`, `srY0` (three rounds of the 9/8 phase, `(10)^(9i+3) E> (10)^(8x+8+r) T`), `one_even`,
`one_odd` (a round of the 3/2 phase, also used on the tail) and `srZ1`, `srZ2` (nine rounds with a Z tail), each
proved for one round and iterated by induction (`TM.iter` in `lean/Chain.lean`, with the step count in closed form
by `iterT_lin`). Between pieces the tapes are matched by normalizing both sides (`tape_eq` in `py/chain.py`). The
expected next event is read off `py/emap.py` at sample points and fitted linearly; Lean checks it. `py/gen_mapdef.py`
then writes `lean/Map.lean`, the map `next` as a Lean function and `next_sound` from the cases. The framework
(`py/chain.py`, `py/symtm2.py`, `lean/Chain.lean`) is shared with `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` and
`1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD`, which use it by path.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/lean/check.sh   # about 17 min
holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/lean/check_far.sh   # 10^149,000,000 steps, about 18 min
cd holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/py
python3 gen_map.py && python3 gen_mapdef.py   # regenerate lean/Cases.lean, cases.json, Map.lean (a few min)
python3 emap.py rule 000101010101     # measured rules of a tail, compared with the map
python3 emap.py grid 25 120           # the map against direct simulation
python3 emap.py blank 2.2e10          # the blank run's E-events against the map
python3 emap.py far 100000            # 10^5 passes
python3 gen_zreg.py && python3 gen_zmapdef.py   # regenerate lean/ZRegion*.lean, zreg.json, ZMap.lean (about 2 min)
python3 zmap.py check 36              # the region families against direct simulation
python3 gen_exits.py 20               # regenerate lean/ExitTab.lean, exits.json (2 min; Lean checks it in 9 min)
python3 exit_survey.py follow 14 30   # where the exits go, and the shapes of their tail words
python3 exit_survey.py suffix         # an end word after a tail is not passive
python3 margins.py 1e7                # 10^7 passes with margin statistics (about 2 h)
python3 rare_count.py; python3 rare_count.py tails   # how often a start leaves the map (15 s)
python3 zpage.py                      # the region map section of status.json (then holdouts/build_pages.py)
```

`py/emap.py` uses `../1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/py/g01tools.py` and its C simulator `c/from.c`.

## Further work

- Non-halting. The map is proved, so what is left is a statement about one orbit of an explicit map: k never
  catches up with n at a Z-event. No simple invariant k ≤ f(n) is in sight. Within a 9/8 phase the residues n mod 8
  that move k are themselves an orbit of n → (9n+c)/8, and that map is a bijection on residues mod 8^j, so every
  finite sequence of residues, including ones that pump k by 3/2 several times in a row, occurs for some n. A bound
  on k would therefore be a Collatz-type statement about this orbit. Empirically only n = 8, 11, 13, 15 among the
  3·10⁵ starts (`1`, n) with n < 3·10⁵ reach the uncovered region within 200 passes.
- The exits of the region are closed for k < 20 (a table checked in Lean), so the halts-iff holds as long as the
  orbit avoids region starts with k ≥ 20. Closing them for every k needs a theory of the exit words, which are not a
  list of blocks with fixed end words (the end word is rewritten in every pass, see above). Inside the region the
  pass consumes about n/12 of the block and multiplies n by 9/8, so for k ≫ n the exit is again deep in a region of
  its own kind; a closed description would be a map on these nested countdowns.
- This machine and `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` are both a Collatz map driven by a tail or context
  word, but the words behave differently: here they form one counter, there they form a ternary-like counter.

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state E reading 1 with only 0s to its left. Read rightwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m modulo 2, 8 or 24 (the smallest modulus that works for the context)) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (33 events) the class map predicts the next event in all 22 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD L E 1 check 3e9`
- **646 rounds of the class map without a halt** (heuristic). Iterated with exact integers from the event at step 146,886 of the run (A = `1 0^4`, U = `01`, m = 90, B = `(empty)`): 646 rounds without meeting a halting class; m then has 192 bits (about 10^117 steps of the machine). 81 distinct contexts occur, the longest of 1,049 cells. The iteration stops there, at a context too large for the six simulations (a second long block has formed); this is a limit of the tool, not an event of the machine. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD L E 1 orbit 646`
- **No halting class among 103 contexts** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 103 contexts expanded, 143 found, to depth 11. None of them halts; the search is not complete (the set of contexts keeps growing), and it says nothing about a halt that needs a context as long as the block itself. 682 classes could not be computed (their six simulations disagree or are too long). Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD L E 1 bfs 103`

## How rarely the counter catches up (27 December 2026)

**Lean (`rare`, `rare_tail`, `lean/Rare.lean`, kernel).** For every N and j: among any 8^j numbers n in a row from N on, with tail `1`,
at most a share **100/N** leaves the map within j passes. From a tail X_k, Y_k or Z_k (k ≥ 1) the share is at most
(12k + 100)/N. All the others run on for at least j steps without a halt (`runs`).

**Why.**

* The passes from `1` and Z_k read n mod 2, those from X_k and Y_k read n mod 8. Over a block of 8^j starts these remainders are
  exactly equally frequent in every pass (`mix8`), because n is always multiplied by an odd number.
* Give a tail with index k the weight 12k + 100, and `1` the weight 100. Leaving the map needs n < 12k + 12, so n below the weight. Summed over the
  eight remainders, the weights of the next tails are at most 179/20 of the old weight (`X_sum`, `Y_sum`). An average
  weight grows at most by 179/160 in a pass, while n grows by 9/8 = 180/160.
* So weight / n falls on average, and by induction on the number of digits it bounds the share that ever leaves (`bound`).

By counting (`py/rare_count.py`), leaving is much rarer still. From tail `1`, only n = 8, 11, 13 and 15 below 40,000 leave the
map at all. From X_400, out of 4,096 starts from n = 4,900 on, 140 leave within 4 passes, and none from n = 9,800 on. The
bound is far from sharp.

After the 3·10^7 passes followed above, n has 2,411,287 digits. Among starts of that size at most one in 10^2,411,280 leaves the map
within the window of j passes. This counts starting numbers. It does not say anything about the one number of the real run, so the
machine stays open.

## Hundreds of millions of passes in Lean (27 December 2026)

A pass from X_k or Y_k reads n mod 8, one from `1` or Z_k reads n mod 2, and the rest of n is only multiplied. So the passes that use up
the last 48·2^t binary digits of n can be computed on numbers of that length: half of them first, then the other half on the digits that
those passes leave, and the high part of n is multiplied in once at the end. `tools/lean/TM/MixedWalk.lean` proves this halving for any map
of this form (`run_sound`); `rule` in `lean/Walk.lean` proves that the map of `lean/Map.lean` has it, with the bound n ≥ 12k + 12 of the
Z tails checked for every jump. `no_halt_far` (`lean/FarRun.lean`) makes twelve jumps of each size 48·2^t for t < 22. n then has more than
74.5 million decimal digits, the bad region was never entered, and the last pass takes at least n² steps, so there is **no halt in the first
10^149,000,000 steps**. The run before had 3·10^7 passes, with an unproved program.

## Pages

- [`pages/holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/explainer.html`](../../pages/holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/explainer.html)
- [`pages/holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/proof-status.html`](../../pages/holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/proof-status.html)
