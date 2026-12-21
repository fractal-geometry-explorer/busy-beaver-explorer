# Decoding the resets of the two #136 counter machines (8 December 2026)

Thread "Decode the counter resets for #136 jumps" (step 1 of the #136 next-steps list in
`notes/upstream-lessons/pr136-generalization.md`, section 6). Machines:

- `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` (called M2 below)
- `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` (called M1 below)

Status: the shape of the reset is decoded for M2 and seen to be the same for M1; the exact
word-level reset table is **not** finished. Trust level of everything here: direct C simulation
(exact) and the cjump accelerator (trusted computation), plus perturbation experiments.

## 1. The plan of both machines (one epoch)

The tape is `[left end] L [hub] R [right end]`.

- **L** (M2: 5-cell digits `11011` = 1, `01011` = 0 plus a 1-cell lowest digit) loses 1 per hub event.
- **R** (M2: 4-cell digits `1110`/`1111`) gains 1 per hub event (both proved in Lean, `lean/Counter.lean`).
- **Left reset (frequent, simple).** When L reaches 0 the borrow runs to the left end, which adds
  one digit (M1) or half a digit (M2, alternating `0 2 4^k` / `0 4^k` at the end) and refills L to all
  ones. So L-cycles last exactly 2^m events with m growing (M2: 2^21, 2^22, 2^22, 2^23, 2^23, ...
  hub events between left-end visits 84..88, counted by direct simulation). Each L-cycle adds 2^m to R.
- **Right overflow (rare, the real reset).** When R's carry runs off R's aligned digits (into a
  stretch of zero digits in the wrong 4-cell phase, or into the right end), the machine performs a
  relayout. In M2 this happens about every 10 left resets: steps 4.8·10^6, 1.0·10^8, 2.8·10^8,
  5.0·10^9, 1.37·10^10, 1.64·10^11, 9.9·10^12 (hub at -73, -100, -125, -130, -145, -155).
  In M1: 2.1·10^5, 3.2·10^5, 1.0·10^8, 9.6·10^8, 1.34·10^11, 9.6·10^12, 1.98·10^17 (hub at
  -37, -39, -83, -136, -215, -224, -305/-293).

This is the community's "shift overflow counter" shape (Ligocki 2023): on overflow the hub moves and
the counters are re-parsed in a new phase.

## 2. What the right overflow does (M2, checked at the reset of step 4.9857·10^9)

Perturbation test (`pert.py`; snapshot at step 4,985,000,000, flip one L digit `11011`<->`01011`,
run to the first event at the new hub, compare with the unperturbed run):

| L digit flipped | cells changed in the result |
|---|---|
| 1-4 | 13-31 cells spread over -217..-17 (the new gearbox and the new R) |
| 5-24 | only the flipped digit itself, plus 0-2 cells beside it |

So the reset **shifts**: the hub moves left by s L-digits (here s = 5, 25 cells), the old L digits
≥ s become the new L unchanged, and only the low s digits of L (with R's low part and the hub
gearbox) are rebuilt into the new right side. The shifts seen so far are 25, 5, 15, 10 cells, i.e.
s = 5, 1, 3, 2, all multiples of the L digit width; 5s ≡ s (mod 4) re-aligns R's 4-cell phase, which
is consistent with the stretch of misaligned zero digits (`0111`, `1101`, `1011` instead of `1110`)
that each post-reset R ends in (tapes in `log_M2.jsonl`).

R's own low part does not survive: at overflow R's aligned digits are all ones -> all zeros, so the
old junk J is wiped. The new junk comes from L's low s digits and the gearbox.

## 3. The counting map in residue form

Let epoch k start with L = L_start,k (m_k digits) and R = J_k below 2^{D_k} (D_k aligned digits).
Then:

- E_k (hub events in the epoch) = 2^{D_k} - J_k.
- Every left reset inside the epoch refills L to 2^m - 1 with m ≥ s, and every L-cycle has length a
  multiple of 2^s, so at the overflow
  **L_k ≡ L_start,k - E_k ≡ L_start,k + J_k (mod 2^{s_k})**.
- The reset reads L_k mod 2^{s_k} (plus the phase, i.e. hub position mod 4 against the right end) and
  sets L_start,k+1 = ⌊L_k / 2^{s_k}⌋ and a new J_{k+1}.

So the count E_k is only needed modulo 2^{s_k} (PR 136's piece 2), and both counters are in regime A
while they count (each event is exactly -1 / +1; no digit is consumed). The reset itself is a shift:
x -> ⌊x / 2^s⌋ + (junk), so going back n epochs needs about s_k + ... + s_{k-n} digits of the older
L. Because a left reset refills L completely and L has m ≈ 20-35 digits, that dependence is bounded:
L_k mod 2^{s_k} is a function of the last ~m/s epochs' junk words. Whether the reset outcome is a
function of bounded residues therefore comes down to the finite table

  (L_k mod 2^{s_k}, phase, gearbox type) -> (s_{k+1}, J_{k+1}, new phase, gearbox type),

which is the part still to be tabulated. Precision-wise this is regime C (s digits per reset), but
resets are rare (one per ~10 doublings of the time), so ~25 resets cover 10^50 steps.

## 4. Accelerated runs (new depths)

cjump with longer separators allowed (`cjump-sepmax.patch`: GAPMAX/SEPMAX 40 instead of 24, stretch
models tried as soon as a plain model leaves less than 2^12 room; driver `cj_log.py`):

- M1: no halt to 1.98·10^17 steps (README had 3.09·10^11).
- M2: no halt to 1.25·10^13 steps (README had 1.16·10^10). It slows after 9.9·10^12: R's parse
  stops at digit 16, where a misaligned stretch starts, so jumps are capped at 2^16 events.

## Files

- `tm.c`, `snap.c`, `hist.c`, `rf.c` (direct C: event tapes, snapshots, hub histograms, run from a
  file with cell flips), `tok.py`, `parseL.py`, `pert.py` (the perturbation test), `cj_log.py`
  (accelerated run that logs the tape at every relearn, i.e. every reset), `log_*.jsonl`.

## 5. Reset data for M2 (from the post-reset tapes in `log_M2.jsonl`)

Z = the long run of zero digits (rotations of `1110`) that every post-reset R ends in; phase =
(start of Z − hub) mod 4, where phase 1 means Z is aligned with R's digits (R digits start at hub+5).

| step | hub | Z start | Z digits | phase | right end | next shift (cells) | s |
|---|---|---|---|---|---|---|---|
| 2.81e8 | -100 | -34 | 12 | 2 | 33 | 25 | 5 |
| 4.99e9 | -125 | -40 | 14 | 1 | 35 | 5 | 1 |
| 1.37e10 | -130 | -46 | 16 | 0 | 37 | 15 | 3 |
| 1.64e11 | -145 | -52 | 18 | 1 | 39 | 10 | 2 |
| 9.92e12 | -155 | -40 | 16 | 3 | 43 | | |

Regularities: the right end moves right by 2 cells per reset, Z's start moves left by 6 cells and Z grows
by 2 digits per reset (first four rows). When Z keeps its start, the new phase is
phase' ≡ phase + 2 + s (mod 4) (holds for rows 1-3). Row 4 -> 5 breaks the pattern (Z restarts at -40).
The shift s is **not** a function of the phase alone (phase 1 gave s = 1 and s = 2), so the table must
also read L mod 2^s and the junk between hub and Z. Only five resets are observed so far (each costs
about 30 times the time of the previous one); the accelerated run stalls after 9.9e12 because R's parse
stops where the misaligned Z begins. Getting more rows needs the accelerator to parse misaligned Z
(next step).

## 6. Deeper runs with separators carried across relayouts (later on 8 December)

The stall of M2 at 9.9e12 was a separator (`111101110`) learned in an earlier layout that reappears
further out after a relayout; cjump forgets separators on relearn, so it misread its first 4 cells as
a digit. `cjump_wide.py` now keeps every separator seen and tries them when an event changes cells beyond
a parse (kept only if that event is then predicted exactly).

- **M2: no halt to 5.33·10^34 steps** (exact step count; 4 minutes). Checked against direct C simulation at
  step 1.5·10^10 (through four relayouts): tape, head and state equal. 29 relayouts up to there;
  per-relayout data in `table_M2.txt` (from `log2_M2_to_5e34.jsonl`). The run stops making progress at
  5.33·10^34, where a new layout has a 5-digit R that the learner does not extend.
- **M1: unchanged at about 1.98·10^17** (step counts approximate: the cost fit has one free coefficient;
  at 1.5·10^10 the tape matched a direct run but the step count was 2,784,360 too high).

The relayout table in `table_M2.txt` is raw: the hub shift is not a function of the phase of the zero
stretch, and some rows are intra-epoch relearns at a neighbouring hub (shifts that are not multiples of 5).
Turning it into a clean (L mod 2^s, phase) -> (s', J') rule is still open.

## 7. New view (9 December): the right counter is a template with one-cell defects, and halting is a parity question

Thread "Find the clean reset table for #136". Scripts in `defects/` (C: `rend.c` tape at each new right end,
`wv.c` overflow-wave detector, `tr.c` turn-point trace from a snapshot; Python: `defects.py`, `parse.py`, `endx.py`,
`ex2.py`, `sym1.py`; snapshots `s0.txt` = hub event at step 4,985,678,776 just before an overflow, `s1.txt` mid-wave).
Only M2 (`1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`) so far.

**7.1 Defects.** Read the right side from hub+5 in the 4-cell template `111x`. Over all 29 logged relayouts
(`log2_M2_to_5e34.jsonl`, up to 5.33e34) every break of the template is one of three tokens: a single extra `0`
cell (378 times), the end piece `110` (95), or `10` (2, in the first two rows only). So the right counter is a binary
counter whose digit train carries single-cell phase defects; consecutive defects are always 4k+1 cells apart.
Each hub relayout turns the low L digits (5 cells each = one 4-cell digit + one extra cell) into new defects next
to the hub. Between relayouts, relative to the right end, every defect moves 4 cells toward the end per right
overflow (absolutely +6 per overflow; the end moves +2), with mutual gaps unchanged. When the last defect reaches the
end it is absorbed and the end gains a 7-cell piece `1111110` (2 pieces until 2.99e24, 3 from 1.43e25, 4 from 2.22e31).

**7.2 Where a halt could come from.** The halt is `B>1 0 0`. At an overflow the carry wave (the hub pattern
`A> 1 0 0 1` travelling right 2 cells per 8 steps) crosses the defects and then a solid run of 1s up to the end
pieces. Changing the length of that last solid run by one cell (snapshot `s0.txt`, `ex2.py`) changes the end it
leaves behind (`1^10 0 1^6` instead of `1^6 0 1^6 0 1^6`); following the end words alone (`endx.py`) the bad ends
lead to `HALT` at a later odd arrival. Changing cells left of the last defect changes nothing at the end: each
single `0` resynchronises the wave.

**7.3 Symbolic end rule** (symtm, all n and k; `sym1.py`, output `sym1.out`). With r extra cells:
`L A> 1001 (1111)^(n+1) 1^r (0 1^6)^(k+1) 0^inf` ->
r=0: `L C> 011 (1011)^(n+1) 1^8 (0 1^6)^k 0^inf`; r=1: `L C> 011 (1011)^(n+1) 11 (1101111)^(k+1) 11 0^inf`;
r=2: `L A> 000 (1110)^(n+1) 1^10 (0 1^6)^k 0^inf`; r=3: `L A> 000 (1110)^(n+1) 1111 (1101111)^(k+1) 11 0^inf`.
These can be stated in Lean with `symtm.prove` (not done yet).

**7.4 The invariant seen in the run.** `wv.c` catches the wave as `A> 1 0 0 1 1^m (0 1^6)^k 0^inf` (direct
simulation to 2e10 steps, 18 overflows). m mod 4 cycles 0,3,2,1 and k alternates 3,2, but the distance to blank tape
D = m + 7k is always odd: 49,49,51,51,53,53,55,55,57,57,59,59 (hub at -33), then 103,103,105,105,107,107 (hub at -75).
D grows by 2 every second overflow. In the 29 cjump relayouts, the solid run between the last defect and the
end pieces is ≡ 0 mod 4 every time (b = 40, 88, 92, ..., 60), i.e. the same parity.

**So the reset table that matters for halting is small.** The hub relayout (how far the hub shifts, which needs
L mod 2^s) decides *when* things happen but not *whether* the machine can halt: it only adds one-cell defects, which
cannot change the parity of D. A nonhalting proof along these lines needs (a) the end rule above in Lean for the
two parities that occur, (b) the carry-through-a-defect rule, (c) that a hub relayout only creates one-cell defects
and never shows `B>1 0 0` in the gearbox. (c) is the open part; (a) and (b) are finite symbolic rules.
Not yet checked: the matching picture for M1 (`1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`), whose halt is `0 C> 0`
and whose right end cycles through three end words (`rend.c` output).

## 8. M1 (`1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`): where its halt could come from (9 December)

Its halt is `0 C> 0` (C0 = 1LF, F0 halts), so every halt passes through C reading 0. `defects/c0.c` logs every C-reads-0
event: in 2·10^10 steps there are only 26 (`defects/c0_M1.txt`), and **every one is at the right end** (the head on the
first blank cell, pos = rightmost visited cell), always with a 1 to its left. From step 6,236 on, the end word cycles
with period 3 through `...1110111111|`, `...10111011010111|`, `...11111101110111|`, the end advancing 2, 2, 3 cells
(positions 28, 30, 32, 35, 37, 39, 42, ..., 60 at step 1.98·10^10). A halt needs an overflow to reach the end and
leave a 0 next to the blank instead.

Perturbation test (`defects/m1s.txt` = step 695,839,860, overflow wave at cell -26 heading right): changing one cell of the
tape the wave still has to cross (delete, or insert a 0 or a 1, at each of ~80 positions) gives a direct halt in 11
of ~240 cases and a different end in many others; inserting two cells (`11`) never halts. So, as in M2, the end
is safe only for one parity of what the wave crosses, and the run has kept that parity at every overflow so far. The
background here is the 2-cell word `10` with `11` markers, so the parity bookkeeping is in 2-cell units; the
matching defect accounting (which counter words carry odd length) is the next step.
