# Turning busycoq PR 136's modular counter into a method (8 December 2026)

Thread "Extend #136 modular counter proofs". Question: which open holdouts have a counter whose fate is decided by
its residues, so that PR 136's trick (track the counter mod 2^M instead of simulating) can decide them? Scripts and
outputs: [`pr136-method/`](pr136-method/). Background: [`upstream-prs-132-137-dec08.md`](upstream-prs-132-137-dec08.md), section 2.

**Short answer.** No open holdout we have decoded is in PR 136's regime today. Every deep halting candidate we
reviewed is stopped by something residues cannot get around: the map uses up one digit per step (Collatz type),
the deciding branch depends on sizes, or a halt needs two large numbers to be exactly equal. The places where the
method could apply are the counter machines whose overflow or restructure rule is not decoded yet. For those,
decoding comes first. The closest live use is not PR 136 but PR 137's "hidden part" lemma, for the halt evidence
of `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` (section 5).

## 1. What PR 136 actually needs, in three pieces

Checked against the PR's own Coq (`pr136-method/pr136.v`, fetched from `refs/pull/136/head`).

1. **An additive map that only looks at low bits.** `stepA` adds to x a quantity fixed by its low bits
   (x ≡ 3 mod 4: +6; x ≡ 5 mod 8: +22; otherwise 2^(a+5) + 38 and similar, a a count of trailing zeros or ones). It
   never divides, so x mod 2^K after any number of steps depends only on x mod 2^K (plus the rare steps that look
   higher, which the tables mark as "stop"). This is why tables over 9 bits can be lifted level by level to 368 bits
   and a jump of up to about 2^360 bounces can be certified (`checkPartA`, 202 jumps).
2. **A count needed only modulo 2^M.** The bounce count feeds a left counter that is later read one bit per visit
   from its low end, so only as many low bits matter as visits remain. M falls from 140 to 1 along the jump list.
3. **The count mod 2^M often comes for free.** Every increment of `stepA` is 6 mod 16 (6, 22, 2^(a+5)+38 with
   a ≥ 1, 2^(r+7)+102, 2^(m+9)−26, ...), so 6·count ≡ x' − x0 (mod 16): the count mod 8 follows from the two
   endpoints alone. `pr136check.py` confirms this for **all 202 jumps** and reproduces the 43 short jumps
   (len ≤ 29) exactly by brute force (`pr136check.out`). So for the largest jumps (len 319 to 368, M ≤ 3) the hard part
   of the certificate is the endpoint x', not the count.

The general version of piece 3: if some quantity φ(x), linear mod 2^M, goes up by the same amount at every step,
the count mod 2^M is φ(x') − φ(x0). For an additive map, look for one by checking the increments mod 2^k.

## 2. Precision regimes: when tracking residues pays

Write a macro map's cost as the number of low digits (base 2 or 3) of its input that each step uses up. Four regimes:

| regime | cost per step | how far residues reach | our tools |
|---|---|---|---|
| A. additive, low bits only (PR 136) | 0 | astronomically many steps, if the steps can be lifted in tables | none yet |
| B. tower levels (+, ×, b^x, one division per level) | O(1) per level | as many levels as the precision buys | `tools/py/bbtools/towerres.py` (H2, 4 Dec) |
| C. affine walks x → (Ax + B)/D | 1 digit per step | as many steps as digits kept; total work grows with the step count | `tools/sweep/residue.py` |
| D. size-driven (comparisons, ×3 then halve to a range) | low digits do not decide | nothing | none |

Two more ways residues fail whatever the regime: (E) the halt is an **exact equality** between two big numbers
built independently (residues can rule a value out, never in), and (F) the branch is chosen by the **top** digits.
PR 136 is in regime A, and its halting branch is a residue (a bit read at the left end), so neither fails.

## 3. Screen of the 40 Lean-proved maps (`tools/sweep/maps`)

`profile2.py` takes states on each map's real orbit, changes one big variable above digit 60 (v → v + j·p^60,
p = 2 or 3), follows both orbits for up to 300 steps, and records how fast the two lose agreement in their low
digits or take different branches. Full table: [`pr136-method/screen_table.md`](pr136-method/screen_table.md).

- **Regime C (one digit per step):** all parity-3/2, reset-table, power-of-2/3 and stack maps that have a big
  variable: `1RB0LD_1RC1RA_...`, `1RB0LF_1LC1RA_...`, `1RB0RB_1LB0LC_...`, `1RB0RB_1LC1RE_...`, `1RB0RD_0RC1RE_...`,
  `1RB0RE_1LC1LD_...`, `1RB1LA_0LC0RC_...`, `1RB1LA_1LC0RE_..._0LD`, `1RB1LD_1RC1RE_...`, `1RB1RA_0LC1LE_...`
  (Antihydra), `1RB1RC_1LC1LE_...`, `1RB1RE_1LC1LD_...`; also `1RB0RF_0LC1RE_...` (0.56 bits per step),
  `1RB0RF_1RC1RF_...` (2 bits per step) and the 1RB1LA_1LC1RD segmented counter (about 4 bits per step).
- **No low-digit loss, but decided by sizes (regime D or E):** the subtractive-3x maps (`1RB1RB_1LC0RE_...`,
  `1RB1RC_1LC1LC_...`, `1RB1RE_1LC0RA_0RD1LB_...`, `1RB1LF_0RC1RD_...`), `1RB1LC_1RC0LD_...` (N → 3N − 20·2^j + 6j
  + 24 is exact on low bits, but j is the size of N and a halt needs the exact remainder m = 0),
  `1RB1RE_1LC0RA_1RD0LB_...` (a halt needs n = 10·2^i − i − 7 exactly), the countdown variable of
  `1RB1LA_1LC0RE_1LF1LD_1RE0LC_...`, and the phase lists of `1RB1RE_1LC1RE_...`.
- 14 maps had no state with a 200-bit number in their first 20,000 steps (frame maps and a few others) and 4
  modules need a tag-aware sampler; they were skipped.

None is in regime A for the variable that decides the halt. That is expected: these machines were reduced to
explicit maps because they are Collatz-like.

## 4. The deep halting candidates

From `notes/halt-time-estimates-20261130.md`, "probably halts but far out of reach". Each one's deciding residue is
the parity of a number reached by a step that divides at every step:

| machine | what decides the next halt chance | regime |
|---|---|---|
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | parity after ~10^22 steps of a 3/2 map | C, precision ~10^22 bits |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | n mod 4 along an epoch with a 24.7-million-digit countdown | C |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | n mod 3 after ~5·10^2901 phases | C |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | parity of term A4 (39,991 digits) of a 3/2 sequence | C |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`, `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | two parities at the end of a budget of ~2^400,000 / 2^1478 pairs | C |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | parities of a 3k/2 map for ~10^1138 steps | C |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | y mod 4 after 10^101 steps of ⌊3x/2⌋+7 | C (H2 note says the same) |

PR 136's precision budget is "as many bits as the run still reads". Here that is as many bits as there are steps,
so these stay cryptids. Neither PR 136 nor H2 helps.

Equality-type doors (E), for the record: the four `1RB1LA_1LC1RD_1LA0LC_1RE0RB_*` machines (a halt needs the unread
top of X to equal (2D+1)·2^s − 1, Coq `halts_iff_r5_match`), the stride-k pair `1RB1LD_1RC1RE_1LA0RA_...`
(a timer born with exactly 4 words), and the two maps above. Residues can only show a match is not excluded.

## 5. Where the method can still apply

1. **Additive counters with an undecoded event rule.** These are in regime A while they count, and nothing else
   in our toolbox handles astronomically many counting steps when the event outcome depends on the count's residue:
   - `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` and `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`: two counters at
     a hub (left −1, right +1 per event, proved in Lean); the overflow is not decoded and the accelerated runs stop at
     3.1·10^11 and 1.2·10^10 steps. At 2·10^10 steps the first one's left end grows by two cells per doubling of
     time (`tmrun records`), with a block 1^(2t+1) growing by 2 per record. Decode the overflow, then ask whether
     its outcome depends only on residues of the counters.
   - `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` and its sibling `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`: each
     event adds 2^z to a binary counter R, and a halt needs the last block to have length 1 mod 3 when the right end
     is reached (Lean `edge_stops`). That is a residue condition, which is the right shape for a mod-3 invariant over
     the restructure map. The restructure rule is the missing piece.
2. **Making a found halt provable (PR 136's real use).** When a hunt finds a halt after astronomically many steps,
   the proof should not compute the step count. It should carry each counter only to the precision the rest of the
   run reads (PR 136) and treat deep parts of the tape as a hidden part that answers a short schedule (PR 137).
   The live case is **`1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`** (`notes/skelet1-class2-pair/`). Its halt
   evidence trims the huge low region to a symbolic stand-in H. Round 10 there found every symbolic value is
   H + c with |c| < 2^17, and comparisons only need the stand-in to stay above 65,536. That is PR 136's "only M bits
   matter" in size form, and the open trim lemma (L1 to L3 in `LEMMA.md`) has the same shape as PR 137's `SafeM`:
   the visible top items run exactly, and the hidden low region is shown by a potential argument to answer every
   overflow request the schedule makes. Writing L1 to L3 as a `SafeM`-style statement (requests = overflow
   deliveries; budget = number of deliveries before the halt) would reuse a proof structure that already passed
   busycoq review.
3. **A reusable engine for regime A.** PR 136's `Tree462` lifting is specific to `stepA`, but the idea is general:
   for x → x + d(x) with d set by the low bits, the run of the low K bits is a function of those bits until a carry
   leaves them or a step needs bits above K. On 2K bits the high half only takes the carries, so its run is an
   odometer driven by the low half's return map. Worth building once there is a target from item 1. A first check
   for any such map is piece 3: look for an invariant increment mod 2^k, which gives counts mod 2^M without tables.

## 6. Next steps, ranked

1. Decode the overflow of `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` (and its partner `1RB0RD_1LC1RE_...`), so that
   its counting phases become regime-A jumps. The accelerated runs are at only about 10^11 steps.
2. Restructure rule of `1RB1LC_1LA1RE_...`; then test whether block length mod 3 at the right end is fixed by
   residues the restructure preserves. A positive answer would be a non-halting proof by a residue invariant.
3. For the `1RB0LC_1RC0RC_...` halt: phrase the trim lemma as PR 137's SafeM (section 5.2). This is for whoever owns
   `notes/skelet1-class2-pair/`.
4. Leave the regime-C cryptids alone, as far as this method is concerned.

## Files

- `pr136-method/pr136check.py`: the jump-list checks of section 1 (`python3 pr136check.py [pr136.v]`); output in
  `pr136check.out`.
- `pr136-method/profile2.py`: the precision screen of section 3 (`SWEEP=<repo>/tools/sweep python3 profile2.py [SLUG ...]`);
  `profile.py` is the first, branch-label-only version. Output in `profile2.out`, table in `screen_table.md`.
- `pr136-method/pr136.v`: PR 136's proof file, as fetched.
