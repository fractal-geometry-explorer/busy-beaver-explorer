# Stack family "halving" (2-adic halving towers): results

Thread "Simulate other stack-reduced families", 3-4 December 2026. Repository paths are relative to the checkout
(/home/user/bbe); every new or changed file is mirrored under this folder with the same path.
Levels: kernel/native = Lean-checked here; trusted = C/Python computation; heuristic = observation.

## Decisive findings

No halt was found and no machine was decided. The one large advance is
**1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB**: DeepMind's era map (`nextStack516`) turns out to run along an
explicit trunk C0(k) = [72k+8, 36k+2], visited at era 27k+2 for every k that is not skipped, and a residue-class
computation shows that every k < 2^64 returns to the trunk with even weight (DeepMind's even-weight shield then
excludes the halt): **no halt in the first 27·2^64 + 2 eras, at least 6.7·10^59 machine steps (about 1.2·10^62)**,
previously 1.6·10^26 (trusted). Its excursions are a genuine 2-adic halving tower (the jump grows without bound
along 2-adic limits of k), so finitely many classes cannot finish the proof; a level map for the deep classes
would.

## Per machine

| machine | rule T (era map) | depth reached (previous bound) | verdict / lead |
|---|---|---|---|
| 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB | DeepMind `nextStack516` on unary stacks R (A>0 then blocks 1^(d+1)); weight W = sum(d+1) grows by 4 (5 after a scan stops on a d = 0 block); halt only from odd W. Trunk C0(k) = [72k+8, 36k+2] at era 27k+2, excursions through hubs [2a+4, 2z+a+c, z] halving a | 10^10 eras exactly (9.98·10^29 steps); all k < 2^64 by residue classes = 27·2^64 eras, ≥ 6.7·10^59 steps (was 1.6·10^26) | open; no odd-weight era ever; Lean (kernel) proves the trunk return for k in 9 classes mod 64 (31/32 of all k) and every k ≥ 64 outside 4 classes mod 128; full proof needs a level map for the 2-adic deep classes |
| 1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD | DeepMind `nextStack752`, the same family as the row above (encUnary, weight mod 4); the repo's pass map and return map [a, 2a+1] -> [a+12k, ...] are its era map | unchanged: kernel 3.46·10^18 passes (2^62 return map), computed 1.4·10^22 passes (2^74) | open; prior work already is the trunk/residue-class analysis done here for its sibling; nothing new added |
| 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- (+5 E1 siblings/renamings: 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE, 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE, 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---, 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---, 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---) | DeepMind mCR0..mCR4 pair stacks; decoded earlier as: round trip = running XOR on 4-cell letters (Lean, bulk), plus a right-end tail machine G fed one parity bit per round trip | exact runs 1.7–2.0·10^11 steps each with `c/chunkrun.c` (was 10^10); longrun jobs to 10^13 registered | open; stack items are small (bounded block lengths), so no era map with large counts exists: the depth gain is plain simulation (10x); the open part is still a regular invariant of the right-end tails |
| 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC | DeepMind 3-mode (DR, FL, DB) single-0 digit stacks, parity-peeling drains; tape: odd blocks, single 0s | 1.6·10^11 steps exact (was 10^11); longrun to 10^13 registered | open; small digits, no acceleration beyond simulation |
| 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA | DeepMind 3-mode (MA, MF, MD) runs of 0s with 1-blocks {1,2,3} left / {1,2} right; DeepMind proves `exc2_halts`: D on 0 with `0 111 0` right of it always halts | 2.4·10^11 steps exact (was 10^9); longrun to 10^13 registered | open; doorway statistic: in 10^10 steps D>0 sees `0 1 0` 8.3·10^8 times, `0 11 0` 2.75·10^6 times, `0 1^m 0` (m ≥ 3) never |
| 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE | block-list sweep with 4v+3 carry (Lean `visit`, `nonhalt_of_orbit`) | unchanged: 10^4000 steps (trusted, fastrun.py) | open; prior depth far beyond anything a stack simulator adds; nothing new |
| 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA | map G on (fs, b, rest) (Lean); halts iff a pass reaches the right end with last block 2^k − 1 | unchanged: 2·10^10 G steps, 2.6·10^27 machine steps | open, Collatz-like (the 2^k − 1 residue); nothing new |


## 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB in detail

**Rule T.** A mode-0 configuration `0^inf A>0 1^(d1+1) 0 1^(d2+1) 0 ... 0^inf` is the list R = [d1, ..., dn]. One
era (DeepMind's `nextStack516`, `scanOut`/`turnBOut`/`drainScanOut`): with k = d1 + 1, B eats k two cells at a time
(each pair a word `w10`); if k is odd it crosses the separator (`w010`) and continues with k = d2, and so on; at an
even k (or the right end) it turns, and the leftward drain rebuilds the blocks from the word list. Reaching the right
end with k odd is the halt (`scan_odd_tail_halts`). DeepMind proves (Lean, their repository) that for even weight the
machine follows the map and W grows by 4 or 5, so a halt needs an odd-weight era first, i.e. a scan that crosses an
odd block and stops on a block with d = 0. Run-length form: the word list is a list of counts, so an era costs
O(len R); exact machine steps per era: 9 + 2·eat + 3·cross + Σ over drained segments (2ac + a(a−1) + 4a) + 3 per
w010 + 2c_final (`era_steps`).

**Validation.** `py/era.py validate 3e6`: every mode-0 configuration of the first 3·10^6 raw steps is the next era of
the previous (140 eras; blank tape reaches [3] at step 5). `validate_steps 1e7`: the step formula is exact on all 212
eras of the first 10^7 steps. C (`c/erarun.c`) = Python on 3,000 eras (lists) and 10^5 eras (step sums).

**Run.** 10^10 eras from [3], 9.98·10^29 steps (≈ 0.998·eras³), 6.5 min: every era of even weight (W = 4e + 4),
lists of 2–5 entries, smallest entry 5 after era 11 (the small entries 5, 6, 8, 12 appear at eras near 3·2^j: the
halving tower), scans that reach the right end with even k: 3.0·10^9.

**Trunk and residues.** C0(k) = [72k+8, 36k+2] is reached exactly at era 27k + 2 or skipped; from C0(k) the orbit
reaches C0(k+d) in 27d eras (to 10^10 eras: d = 1 for 346,498,773 k, d = 2 for 11,935,695, d = 3 for 69).
`py/trunk.py 64` (65 s): symbolic iteration on classes k = p + q·u closes every class mod 2^64 (d = 1..4) except
17,248 classes of modulus 2^65 (measure 4.7·10^-16), whose members below 2^64 are run directly (d = 4, 5). Measure of
d = 1: 991/1024. So every k < 2^64 returns without an odd-weight era: no halt in the first 27·2^64 + 2 eras (≥ 6.7·10^59
steps, rigorous from the step formula; ≈ 1.2·10^62 by the cubic law).

**Invariant.** The even-weight shield (DeepMind) holds on every era computed and on every class closed. It is not
closed by itself (DeepMind's own counterexamples: [0, 0] and H_8(5, 4) reach odd weight and halt), and no small
modulus closes it on the orbit: the excursions depend on unboundedly many 2-adic digits of k (open classes: 336 at
2^32, 17,248 at 2^64, the jump d unbounded). A decision needs a level map for those deep classes (H2) — or a halting
class, which the trunk would hit at its first member.

**Lean** (`lean/Era.lean`, `lean/EraCover.lean`, generated by `py/eralean.py 6`; core Lean, no Mathlib): the map in
run-length form, `start` (iter 2 [3] = C0 0, kernel), `trunk_native_100000` (the first 2.7·10^6 eras from C0 0 keep
the trunk pattern, native_decide), and for the 9 classes closed at modulus ≤ 2^6, 270 one-era lemmas proved for every
u by unfolding with `omega` and the class theorems `cls_p_q : iter (27d) (C0 (p+q·u)) = some (C0 (p+q·u+d))`; `returns`:
every k ≥ 64 outside 4 residues mod 128 returns to the trunk (kernel). Not linked to the machine in this repository:
that link is DeepMind's `step_mode0_exact` (their Lean), checked here only by the Python validation.

**Open questions.** (1) Self-similarity of the deep classes (a level map k -> k' on the open classes). (2) Port the
link (`step_mode0_exact`) to this repository's library (the block map in `lean/Blocks.lean` is a starting point).
(3) The sibling 1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD has exactly this structure (its return map to 2^62 in Lean);
its Return62 machinery could be reused to make the 2^64 statement here kernel-checked.

## Longrun jobs (registered with `longrun.py init`, not run)

Each continues the exact chunk simulation (`c/chunkrun.c`, checkpointed, `--verify` checks the stored tape hash) to
10^13 steps, about 2 hours of one core each:

- `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE-chunkrun-1e13`
- `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE-chunkrun-1e13`
- `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE----chunkrun-1e13`
- `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD----chunkrun-1e13`
- `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB----chunkrun-1e13`
- `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD----chunkrun-1e13`
- `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC-chunkrun-1e13`
- `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA-chunkrun-1e13`

## The sweeping machines (8): why there is no era map with large counts

For the six E1 siblings and 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC and 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA
DeepMind's stacks hold small entries (zero-run lengths bounded by a few cells, block lengths 1–3, a mod-4 separator
code); a sweep is linear in the tape, so the reduced rule T is no faster than the machine. The gain here is exact
simulation with memoised 16-cell chunks (`c/chunkrun.c`, 1.5·10^9 steps/s, 10x `tools/c/tmrun.c`), validated against its
own single-step mode by tape hash on all eight machines. Runs (2.5 min each): 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE
2.0·10^11; 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE 1.9·10^11; 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE--- 1.9·10^11;
1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- 1.7·10^11; 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- 1.8·10^11;
1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- 2.0·10^11; 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC 1.6·10^11;
1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA 2.4·10^11; no halt. For the cluster the decisive object remains the
right-end tail (see 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md); a bit-parallel simulator (bulk as running-XOR
bitset, tail by the machine) would reach ~10^14–10^15 steps but was not built.

1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA: DeepMind's `exc2_halts` gives an explicit doorway (D on 0 with `0 1 1 1 0`
to its right halts, any context; confirmed on 3,000 random small stacks by `py/exc2check.py`). Over 10^10 steps
(`c/exc2watch.c`) the right context of D>0 is `0 1 0` 828,267,678 times, `0 1 1 0` 2,750,029 times, `0 1^m 0` (m ≥ 3)
never.

## Changed and new files (all mirrored here)

- holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/: py/era.py, py/trunk.py, py/eralean.py, c/erarun.c,
  lean/Era.lean, lean/EraCover.lean (new, in check.sh; check.sh passes, 6 minutes with the library), lean/check.sh,
  README.md, status.json
- holdouts/1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA/: c/exc2watch.c, py/exc2check.py (new)
- the eight sweeping machines: c/chunkrun.c (new), README.md (section "Exact long run"), status.json (one trusted claim)
