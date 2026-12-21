# Item 7: every collision cascade ends before the word runs out (G12 word-and-counter family)

Six machines: 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---, 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---,
1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---, 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---,
1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---, 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---.

## Outcome

1. The lemma as stated on the board (one margin argument for all six) is false. Exhaustive tests from every
   anomaly configuration (word [2B+2] or [2B,1], every aligned counter, 8 anomalies on) show that in every machine
   the counter value 2^(B-1) at a one-block anomaly halts, plus one to three other values per B. Every other value
   wins all its races. So the open part is an orbit condition (Collatz-like), not a size estimate.
2. For 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE--- the reduction is proved in Lean (lean/Cascade.lean, about 1,000
   lines, standard axioms only): `not_halts_of_no_pow : (∀ k a, brun k start ≠ some ⟨[2a+2], a, []⟩) → ¬ HaltsFromBlank`.

## The invariant J (1RE)

w = wn W (word number, φ steps left), B = bw W (bits, wn W < 2^B), v = lowv a G (counter value up to the first
misaligned gap), K = a + psum G (counter length), kn = knext a G.

- no misaligned gap: w + 2v + 1 ≤ 2^(B+1)
- first misaligned gap ≡ 0: K ≤ B ∧ ((w + 2v = 2^B + 1 ∧ kn + 1 ≤ B) ∨ 2^(K+1) + 2 ≤ w + 2v)
- first misaligned gap ≡ 1: K + 2 ≤ B ∧ 2^(K+1) + 1 ≤ w + 2v
- plus goodW W, 1 ≤ a, nmis G ≤ 1.

Kept by every bstep step except bad = ⟨[2a+2], a, []⟩. A misaligned gap forces w ≥ 3, so no lost race.

## Files

- lean/Cascade.lean: copy of the repo file.
- py/: analysis scripts (scratch); py/m1: Python bstep for 1RE and the J checker used before the Lean proof.
- results/: outputs (.syn4: 8 anomalies; .syn3: 3 anomalies; .ce: repo script cascade_epochs.py).
- Repo script: holdouts/1RB0RF_..._0LC---/py/cascade_epochs.py MACHINE BMIN BMAX [NANOM].

## Next

- Port J to the four machines whose cascades only append to the word (0LC, 0RB, 1RC pair); their margins are larger.
- 1RA loses races harmlessly; it needs an invariant that allows a pending gap at the anomaly.

## Phase 2 (7 Dec, 09:25 UTC): 0RB, 1RB0RF_..._1RC---, 1RB1RF_..._1RC---
- Proved in Lean: lean/Cascade.lean in each of the three folders, not_halts_of_no_pow (same statement as 1RE).
  Invariant J = 1RE's Jnum plus a clause for an even last block (ev W -> aligned counter, K+2 <= B, 2^(K+1)+1 <= wn).
  Collisions: N_L (old pending gap bounds the counter by the word) + N_D (appended blocks outweigh new counter) + J_of_D.
  1RB1RF_1RC: xanu row [1,5] with no gaps checked directly (wn >= 9).
- Copies: lean/Cascade_0RB.lean, Cascade_1RB0RF_1RC.lean, Cascade_1RB1RF_1RC.lean.
- Patch: merge-train/incoming/g12-cascade-three.patch (on main b9fd5029).
- Left: 0LC (should carry over the same way; not attempted), 1RA (needs a different invariant: loses races harmlessly).

## 0LC (7 Dec, ~10:00 UTC)
- lean/Cascade.lean in the 0LC folder: same J as 1RE (goodW, no ev clause), J_anu5 for the [1,x] one-unit anomaly. Patch g12-cascade-0lc.patch (after g12-cascade-three).

## 1RA findings (7 Dec)
- Harness 1ra/Ev3.lean (run with LEAN_PATH on the 1RA lean/out): from every aligned counter at [2B+2] and [1,2B], B = 3..8, 20000 bstep steps.
- bstep's "lost" set is much larger than the halting set: per B, 4/3/8/14/27/49 starts (B=3..8) reach the one-unit anomaly [1,x], a=1 with one misaligned gap pending
  (a case bstep does not cover), and 1-3 starts per B end in hcoll/other. The machine itself halts on only 1-3 counters per B (cascade_epochs.py).
- So a size invariant cannot exclude `lost` for this map: first the map needs rules for the one-unit anomaly with a pending gap
  (extend xleaves/gen_xmap for 1RA), then an invariant that allows one pending gap at an anomaly (two-gap Jnum).
- Orbit from start (tr.txt): anomalies with a pending gap occur at steps 1, 37, 187158; gap-1 cascades leave the word
  shrinking (like 1RE's mode 1), gap-0 cascades append (B 18 -> 28).

## 1RA two-gap invariant (7 Dec, after the map extension, patch g12-1ra-anu-pending)

Gap positions: a misaligned gap g at start s has effective position e = s + g/3 (= knext for the first one).
Fuel: a regular step does w -= 2, v += 1 (w+2v constant). XCOLL1 on a single gap 3q+1 at e: e -> e+1, w -= 4, v -> 1;
T = w + 2v + 2^(e+1) is conserved along a drift, so a lone gap 3q+1 always drifts up until the word ends (XANU/AN).

Candidate J2 (Ev5.lean J2s; closed on the census B=3..8, 100k steps/start, except at X):
  goodH W, 1 <= a, nmis <= 2, U: w + 2v <= 2^(B+1) + 1 (the +1 is needed: XCOLL1 at w=2 reads the word's end)
  no gap:   K <= B + 1
  one gap:  e1 <= B
  two gaps: second gap 3q+1; if first 3q+1: 2^(e2+1)+1 <= w+2v and e2+3 <= B;
            if first 3q: 2^(e1+1)+1 <= w+2v and e2 <= B.
X (exception) = an anomaly comes next (ended W, or oneW W with a = 1) while exactly one gap, of length 3q, is pending.
J2 -> not lost (hcoll needs a second gap 0; ended/xanu with 2 pending excluded by fuel).
Census: X reached from 28 starts (incl. every pow 2^(B-1) start); all 11 real halts go through X.
Target theorem: the machine never halts unless the bstep orbit from step 27 hits X.

### 1RA J2, refined (Ev9.lean J2s; census B=3..7 clean; Ev7 variant clean B=3..9)
m1/m2 residues of first/second misaligned gap, e1/e2 effective positions, K = a+psum G, U := w+2v <= 2^(B+1)+1.
  none:   w+2v <= 2^(B+1)+2^B+1 and (w even -> U)       [edge: xg?15 reads the word's end, w'=2^B-1, v'=2^(e1+1)+1]
  0:      U and K <= B+1        1: U and K <= B
  0|1:    U, K <= B, 2^(e1+1)+1 <= w+2v
  1|1:    U, K <= B, 2^(e2+2)+1 <= T where T = w+2v+2^(e1+1) (T conserved by regular steps, nondecreasing at gap-1 drifts)
  ?|0:    impossible (so xzz/hcoll never apply)
  ev W -> nmis=0, K+2<=B, 2^(K+1)+1<=w (as 1RC)
X = anomaly next (ended, or oneW with a=1) with one gap 3q pending, OR W=[2a+2] with G = 1 :: _ (AN1 corner:
the new 0-gap at e=a=B cannot be reached; analog of the sisters' pow).
Families used on census (Ev8 fam): AN1 AN2 COLL0 XANU xg00 xg10 xg01{0,2,3,5} xg11{0,2,3}. Gap-1 drifts: w'=w-4,
B'=B, v'=1, e1' >= e1+1, e2 unchanged, merge '1|1' -> '0' at e2+2. g0 families and COLL0 grow the word (dB 3..16).

### 1RA fuel invariant J3 (7 Dec, later)
J2 alone is not inductive (gap-1 collisions at the word's end). Fix: a fuel counter that counts every misaligned
gap 3q+1 as a bit: vh a [] = 2^(a-1), vh a (g::G) = 2^(a-1) + vh (a + (g+2)/3) G (Fuel.lean).
T = w + 2·vh is kept by regular steps, wide steps and drifts (views A/C/D: w' = w-4, vh' = vh+2 at most).
  F1c: mres G = some 1 -> w + 2 vh <= 2^(B+1) + 2^B + 1.          J3 = J2 ∧ F1c.
  Xc3 (new exception): W = [3,x], a = 1, lead2 G = (t, 1::X), 2^(B+1) + 2^(e1+2) < 2(w + 2 vh)  (view F at the word's end).
  Xe = Xc ∨ Xc3.
Tests: exhaustive (goodH words B <= 7, a <= 3, gap lists len <= 5, psum <= B+1): J3 inductive outside Xe.
Census Ev12 (N=100000/start): B = 3..9 no failure (X counts 3/13/76 at B = 7/8/9 are Xc hits from arbitrary starts).
Lean (1ra lean folder, files RowsBase/Rows*/Step3a/Step3w/Step3x/Step3y, generator py/gen_rows.py):
  per-arm facts of every collision family generated from XRace's *_total pattern lines, closed by the
  `pow_facts` tactic (PowTac.lean); abstract lemmas J3_ACD, J3_B, J3_F, J3_g0, J3_anu; glue J3_xstep, J3_step;
  final: not_halts_of_no_exception : (∀ k c, brun k start = some c → ¬ Xe c) → ¬ HaltsFromBlank.
