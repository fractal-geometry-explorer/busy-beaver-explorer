# 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 112769, a six-state holdout of group G05 (growth class fixed/sqrt: the tape grows to the left like
the square root of the step count, the right end hardly moves). **It never halts: Lean proves `never_halts`
(`lean/OneRun.lean`, kernel only, axioms `propext`, `Classical.choice`, `Quot.sound`).** The machine is a stack of
nested counters whose front level follows a Collatz-like map `y ↦ 4y/3`; every kind of phase is proved for all
values, and the phase starts stay in a closed family `Fam`. The run is also followed (exactly, by the shared cycle
accelerator) to 10^1000 steps without a halt.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 0LE |
| C | 1RA | 1LD |
| D | 0LB | 1LF |
| E | 1LD | 0RC |
| F | 1LB | --- |

## What it does

**The tape.** Write `W = 110` and `V = 100`. At the start of every sweep of the main regime the tape is

    0^∞ C> 0 1 0  W^p  1111  W^x 11100 V^y  W^z 11100 V^w  ...  11 0^∞          cfg p (lv x y (lv z w ...))

the head in state C on the blank cell at the left (growing) end, a **counter** `W^p`, a marker `1111`, and then a
row of **levels** `lv u v = W^u 11100 V^v`, each a run of `110`s, a separator `11100` and a run of `100`s. The
nearest level `(x, y)` is the **front**. For example, at step 58,429 the tape is
`cfg 2 (lv 0 72 (lv 12 26 (lv 10 3 (lv 2 1 (lv 2 0 (lv 2 0 11))))))`.

**One sweep** (`sweep`, 8p + 24x + 75 steps): the head runs right through the counter and the front, turns three
`100`s into four `110`s and comes back. So the separator of the front moves right by three words and the tape
grows by three cells at the left:

    (x, y + 3)  ->  (x + 4, y)

**A phase** (`phase`) is ⌊y/3⌋ sweeps. What happens then depends on `r = y mod 3`:

| r | end of the phase (`end0`, `end2`) | front after | next level | counter |
|---|---|---|---|---|
| 0 | the separator meets the next level | `(0, x)` | `(z, w) -> (z + 2, w − 2)` | `p + 2` |
| 2 | the same with two `100`s left over | `(0, x + 2)` | `(z, w) -> (z + 2, w − 2)` | `p + 2` |
| 1 | a different regime: nested secondary bouncers rebuild the left part | — | — | reset |

**The emergent behaviour: a Collatz-like counter.** On a front level that starts empty, a phase takes `y` to

    y ↦ 4y/3                 (y ≡ 0 mod 3)
    y ↦ 4(y − 2)/3 + 2       (y ≡ 2 mod 3)

and ticks the counter `p` and the next level. From step 58,429: `y = 72 → 96 → 128 → 170 → 226`, `p = 2 → 10`,
the next level `(12, 26) → (20, 18)` (`clean_chain`, reaching step 399,523 exactly). `226 ≡ 1`, and the phase ends
in the other regime: the counter `W^p` and the old front are converted into further levels by secondary bouncers
(a second head-bounce region with its own linear regime, visible between steps 685,000 and 1,330,000), and the run
returns to the clean form with `p = 0`: `734 → 978 → 1304 → 1738 ≡ 1`, and so on. Each level further right
ticks by 2 each time the level before it is reset; when its `100`s run out it is reset in turn and its
neighbour ticks, so the levels form a mixed-radix counter whose digits get longer every time they are reset
(each reset makes the level a little longer). The time to the next carry grows
geometrically (each phase multiplies `y` by about 4/3 and costs about `y²` steps), hence the square-root growth.

**The y ≡ 1 regime, decoded (4 December 2026).** Read the tape whenever the head is back at the left end in state
D (two steps before `cfg`). There are exactly two forms, besides the transients of a level reset:

    N(p, y):   (110)^p 1111 lv(0, y) L1 L2 ...                                         counter p ≥ 2, even
    E(k, y):   1111 lv(0, y) 1011 (110)^10 11 (100)^4k 1011 (110)^10 11 (100)^(y+12k+22) L1 L2 ...     k ≥ 0
    E(−1, y):  1111 lv(0, y) 1011 (110)^24 11 (100)^(y+4) L1 L2 ...

and one phase takes one form to the next by the **front map** (L1 = lv(a, b) ticks to lv(a + 2, b − 2) once or twice):

| from | condition | to | L1 ticks |
|---|---|---|---|
| N(p, y) | y ≡ 0 (mod 3) | N(p + 2, 4y/3) | 1 |
| N(p, y) | y ≡ 2 | N(p + 2, (4y − 2)/3) | 1 |
| N(p, y) | y ≡ 1 | **E(p/2 − 1, (4y − 18p − 52)/3)** | 2 |
| E(k, y) | y − k ≡ 0 | N(2, (8y + 64k + 156)/3) | 1 |
| E(k, y) | y − k ≡ 1 | N(2, (8y + 64k + 154)/3) | 1 |
| E(k, y) | y − k ≡ 2 | E(−1, (8y + 64k + 104)/3) | 2 |

The first two rows are `cleanA`/`cleanB`. In words, a y ≡ 1 phase ends with one `100` left; the head then turns
every `110` of the front into a `100` (one long pass), turns the counter `(110)^p` into a small front of p + 1 that
runs a short phase of its own, and a secondary bouncer and a long copying phase (two `100`s per round) rebuild the
left part: a new front of about 4y/3, followed by a short level of 4k = 2p − 4 words and a long level of the same
length as the front plus 12k + 22. The next phase then works through both long runs, so an E phase multiplies y by
8/3 instead of 4/3. Where the counter p mattered before, now only k = p/2 − 1 does, and k = −1 (the form called D in
the notes) is what an E phase with y − k ≡ 2 produces. The inner path depends on p mod 3 (the small front p + 1 can
itself be 0, 1 or 2 mod 3), but the end result is the single formula above.

**In Lean (kernel)**, the first part of the y ≡ 1 regime, for all values (`lean/Macro.lean`, from `reset1` and
`counter1` of `lean/Rules.lean`): `end1`, the phase end with one `100` left, turns the front's `110`s into `100`s
in 8p + 24x + 16z + 187 steps; `oneCounter` then turns the counter into a new front; together with `phase`:

    cleanC2:  cfg p (lv 0 (3(k+1)+1) (lv (z+2) (w+4) R))  →  cfg 0 (lv 0 (p+1) (twin (4k) (lv (z+4) (w+2) R)))
              twin X R = (110)^2 11110 (110)^3 11 (100)^(X+2) R

so the old counter becomes a front of p + 1 with an empty counter, in front of the converted old front. The rest of
the regime (the small front's phase, which splits by p mod 3, the secondary bouncer and the copying phase) is not yet
in Lean.

How the whole table was checked (`py/frontmap.py`, `py/check_frontmap.py`; computation):

- `check_frontmap.py exact`: every phase start of the exact accelerated run to 10^1000 steps is read off the tape
  (2,156 of them). All 1,983 transitions that are not level resets follow the table exactly (y, p or k, and L1):
  854 N → N, 441 N → E, 449 E → N, 239 E → E. The remaining 172 are level resets.
- `check_frontmap.py synth`: 1,107 phase starts built by hand (p = 2..40, k = −1..19, y = 300..326) and run exactly
  to the next phase start: all follow the table.
- `frontmap.hybrid`: the table while L1 has room, the exact accelerated machine for every level reset. It reproduces
  all 2,151 phase starts of the exact run after step 58,427, and then runs on: **60,000 phases** (1,139 resets run
  exactly) end with a front of **13,566 digits**, so more than 10^27,000 steps, **without a halt**. The levels then
  read L1 = lv(198, 352), L2 = lv(30, 12), then lv(10, 0), lv(6, 0) and the fixed right end: L1 grows like the
  square root of the number of phases, and deeper levels reset rarely.

**Level resets, decoded** (`frontmap.lstep`). Write each level after the front as a pair (a, b) for
`(110)^a 11 (100)^b` (so b counts every `100`; the README's lv(a, b) is (a, b + 1) here). A phase whose first level
L1 = (A, b) has b ≥ 2 follows the table above and ticks L1; for an N result b may end at 0 or 1, for an E result
(two ticks) at −2 ... 1, a "virtual" value: the tape then shows one of the transient forms that `classify` lists as
mode `?`. The next phase resets L1:

- the front map runs on a shifted count: N(p, y) uses X = 4y − s and E(k, y) uses X = 8y + 64k + 156 − s, with
  s = 2 when b is 0 or 1 and s = 0 when b is −2 or −1. Then X ≡ 0 gives N(p + 2, X/3) (N(2, X/3) from E),
  X ≡ 2 gives N(·, (X − 2)/3), and X ≡ 1 gives E(p/2 − 1, (X − 18p − 52)/3) (E(−1, (X − 52)/3) from E). With s = 0
  these are exactly the six rows of the table; s = 2 moves the residue window, so for instance an N phase with
  y ≡ 1 and L1 out of room is a clean phase to N(p + 2, (4y − 4)/3) instead of the y ≡ 1 regime;
- L1 becomes (c, A + b + 1 − c): its `110`s have turned into `100`s, and it restarts from c = 6, 2, 8, 4 words
  `110` for b = 0, 1, −2, −1 when the result is N, c + 2 when it is E;
- L2 ticks.

If L2 has b ≤ 1 as well, the reset reaches L2 (a two-level cascade): L1 behaves as if b were one larger (it resets
one phase later, at b ≤ 0) and its new sum is A + b − c instead of A + b + 1 − c; L2 = (a, b2) becomes
(c2, a + b2 + 1 − c2) with c2 = 6 for b2 = 0 and 2 for b2 = 1; L3 ticks. Deeper cascades follow one general
carry rule, below.

Checks: all 503 first-level resets of the 60,000-phase run match; 1,404 constructed two-level cascades match; the
constructed starts of `check_frontmap.py lsynth` (3,240 level states, three phases each by the rules and exactly)
match; and `check_frontmap.py levels 60000` reruns the whole hybrid with the rules, runs the exact machine on every
one of the 955 phases at or near a reset as well, and finds them all equal (68 seconds; 41 phases, deeper cascades
and the small-y start, are left to the exact machine). The N rows with b = 0 or 1 are **Lean theorems**
(`lean/Reset.lean`): `resetB0`, `resetB1` (y ≡ 2), `resetD0`, `resetD1` (y ≡ 1, the clean phase to (4y − 4)/3),
`resetA0`, `resetA1` (y ≡ 0, up to the start of the y ≡ 1 regime, the same `cfgOne` as `cleanC`), from six phase
ends `r2b0` ... `r0b1` generated by `py/gen_rules.py`.

With the rules the hybrid needs the exact machine only for deep cascades, and it is fast: **800,000 phases in six
minutes** (`check_frontmap.py ldeep 800000`), front y with **180,297 digits** (more than 10^360,000 steps), **no
halt**; 55 phases were run exactly (the small-y start and the three-level cascades, one about every 100,000
phases). L1 then has about 1,800 words and resets about every 900 phases; L2 has about 80 and resets about every
40 resets of L1. The levels behind them are still the handful seen at 60,000 phases. With the carry rule below (`check_frontmap.py
lfdeep 800000`, seven minutes) the same run needs the exact machine only for the 13 phases of the small-y start.

**The carry counter** (`py/carry.py`). Each reset of L1 sends one carry into L2, and the levels L2, L3, ... handle
it as a counter D of their own. A carry into a level (a, b):

- b ≥ 2: it ticks to (a + 2, b − 2) and the carry stops (the level *absorbs* it);
- b = 0: the level resets to (6, a − 5) if the next level absorbs the carry and to (2, a − 2) if not, and the carry
  goes on to the next level;
- b = 1 and the next level absorbs: the level resets to (2, a) and the carry goes on;
- b = 1 and the next level does not absorb (a *borrow*): the level drops to (a, 0) and stops resetting; the next
  level (c, d) becomes (0, c + d) if the level after it does not absorb either, else (0, c + 2) if d = 1, else
  `11 11 11 11 (100)^(c−1)`, which is the level (4, c − 3) spelled differently; the carry goes on after it.

So "absorbs" is: b ≥ 2, or b = 1 and the next level does not absorb. L1 sees D only through one bit, whether L2
resets: if it does, L1 resets one phase later (b + 1 in place of b) and its new sum is A + b in place of A + b + 1;
with that, `carry.lstep_full` decides every phase except the 13 of the small-y start and those in which the carry
reaches the right end of the tape. Two facts make this a reduction:

- **D does not depend on the front.** The phases that carry into D see y only through its residue and the mode,
  and D's result never depends on them: 40 states of D met in the run, each put behind 36 fronts (N and E, four
  values of p or k, three residues, three L1 values) and run exactly, give one result each (`check_frontmap.py ddet`,
  a few minutes). So the machine is the front map plus L1, driven by y, and a carry counter
  D that ticks once per L1 reset whatever the front does.
- **The right end of the tape has four shapes.** Read the last four levels and the tail. Whatever sequence of
  carries and borrows arrives from the left, the rule decides every input until one reaches the end of the tape;
  that input is run exactly (with the level before it set to 6, 7, ..., 13, 21, 22 or 60, all with one result) and
  leaves the end in one of the same four shapes: `(0,6),(2,2),(2,2)` + `110110110 10111111`,
  `(4,0),(0,4),(2,1),(2,1)` + `110 0`, `(2,4),(2,2),(2,2)` + `110110110 10111111` and `(0,6),(4,0),(2,1),(2,1)` +
  `110 000`, 22 states in all and 10 exact end events (`check_frontmap.py gadget`, under a second).

Checks: the rule against the exact machine on 2,364 built three- and four-level cascades, on every carry that resets
L2 in a run of D alone (1,000,000 carries, 2,108 resets of L2 run exactly, 15 s, `check_frontmap.py dcount`), and
in the hybrid (`check_frontmap.py lfull 60000`: 983 resets checked exactly, all equal; the same check over 400,000
phases ran 2,587 resets exactly, all equal, and left only the 13 phases of the small-y start to the machine). D alone was run for
200,000,000 carries without a halt; the end of the tape was reached 11 times.

**What a non-halting proof needed** (now done: see `never_halts` below). Every phase is one of: a normal phase (the front map), an L1 reset (the
shifted front map, L1's new value, one carry into D), a carry inside D (the rule above), or one of the 10 end
events. L1's b at a reset is always in the range the rules cover (−2 ... 1 after an E phase, 0 or 1 after an N
phase, since a normal phase takes 2 or 4 from b only while b + shift ≥ 2). None of these rules halts in any of the
checks above. So the machine runs forever if each of these finitely many rules holds for all values of its
parameters. That is a list of symbolic theorems like `lean/Reset.lean`: the four
remaining front-map rows, the L1 reset for E phases and with L2 resetting, the carry cases (tick, two resets,
borrow with three outcomes) behind an arbitrary front, and the 10 end events with the level before them as a
parameter. Nothing in it depends on the Collatz-like residues: they only choose which rule applies, and every
choice is covered.

**No reset halts for any residue of y.** A level reset sees the front only through its residues. Every distinct
state just before a reset in the first 12,000 hybrid phases (238 of them: mode, p or k, L1 and the levels behind
it) was rerun exactly with y replaced by each of 1000, ..., 1026 (all residues mod 27) until the run was back in a
phase with room: 14,187 exact runs, **no halt** and no run that failed to come back (`check_frontmap.py resets`).
So in every reset context met so far, no residue of the front leads to the halting transition; with the carry
counter above, the reset contexts are all of the same few kinds.

**H2 (tower counts by remainders): does not apply.** Nothing here is a tower: the levels stay small (hundreds of
words) and the only large number is the front y, which grows by 4/3 or 8/3 per phase and is cheap to keep exactly (a
phase costs about y² machine steps but one big-integer operation). Every phase divides y by 3 and branches on y mod 3,
so a residue-only run (`check_frontmap.py h2`, with `bbtools.towerres.levels`) needs one more 3-adic digit per phase:
200 phases needed y mod 3^256 while y itself has 95 3-adic digits. This is condition (2) of the H2 note failing, and
the machine is in exact-computation (H1) territory: whether it halts is decided by the level resets, which see y only
through y mod 3 at the phase where they happen.

**Where it could halt.** Only F reading 1 halts; F comes from D reading 1 (`1LF`), so the machine halts exactly
when D reads a 1 whose left neighbour is a 1, i.e. when C reads 1 at `1 1 C>1`, or E reads 0 at `1 1 E>0`. The
sweep and the clean phase ends never do this (they are proved for all values). Whether the `y ≡ 1` regime, or the
reset of a level far to the right, can ever produce it is the open part.

## Status and evidence

**Lean, kernel** (`lean/Rules.lean`, generated by `py/gen_rules.py` with `bbtools.symtm`): `sweep0`, `sweep1`,
`sweep2` (one sweep for every `p`, `x`, `y`), `reset2`, `reset0` (the clean phase ends for every `p`, `x`, `z`,
`w`). **`lean/Macro.lean`**: the encoding `cfg`, `lv`; `sweep` (all `x`), `phase` (k sweeps, by induction, step
count `pst`), `end2`, `end0`, and the clean phase map `cleanA` (y = 3(k+1)) and `cleanB` (y = 3(k+1) + 2).

**Lean, kernel** (`lean/Start.lean`, `decide +kernel`, about 20 s): `start`, blank tape reaches `cfg 2 (lv 0 72 (lv 12 26 R3))` after
58,429 steps (list simulator of `TM/Fin.lean`, compared after dropping trailing blanks, `app_trim`). Then
`clean_chain` (kernel) runs four clean phases to step 399,523. `lean/Axioms.lean` prints the axioms. Also
`blank_runs_native` (10^7 steps, `lean/Blank.lean`).

**Computed (trusted)**: `py/run_accel.py 1000`: the shared cycle accelerator (`bbtools.cycles` on 3-cell blocks,
every jump an instance of a cycle rule proved symbolically by `bbtools.symtm`) runs **10^1000 steps without a
halt** in about seven minutes (5,609 cycle rules, 3,726 jumps; 10^300 takes two minutes). The tape then has about 20 run-length blocks: the
levels described above, with counts of hundreds of digits.

**Heuristic**: the rules keep their shape across 10^1000 steps; the residues of `y` mod 3 look irregular, as in a
Collatz-like map.

**Lean, kernel** (`lean/Reset.lean`): the phase when L1 has run out (`resetA0` ... `resetD1`, from `r2b0` ...
`r0b1` of `lean/Rules.lean`): for y ≡ 2 and y ≡ 1 a full phase to N(p + 2, (4y − 2)/3) and N(p + 2, (4y − 4)/3)
with L1 restarted and L2 ticked; for y ≡ 0 the phase up to the start of the y ≡ 1 regime.

**Lean, kernel** (`lean/Carry.lean`, pieces in `lean/CarryRules.lean` generated by `py/gen_carry.py`): **the carry
counter, for any number of levels** (`carry_run`). A carry enters the level list in state A; every level `(c + 6, 0)`
or `(c + 6, 1)` is crossed and left in a "Z form" (`rp0`, `rp1`); the first level with room ticks (`tG`, `tO` for a
level with no `110`, `tQ` for `11 11 11 11 (100)^m`), and the head turns back in state C. On the way back the head
brings one of three signals from the right, `C` (that level absorbed the carry), `Bv n` = `B> 1 0 (100)^n` or
`Bz n` = `B> 0 0 (100)^n` (it did not, and its `100`s are its unfinished image), and six left-step lemmas finish the
level to the right and leave the current one as a signal:

| signal from the right | level here `(c + 6, 0)` | level here `(c + 6, 1)` |
|---|---|---|
| `C` | `Bz (c + 6)` | `Bv (c + 7)` |
| `Bv n` | `Bv (c + 5)`, finishes `(2, n − 1)` | `C`, finishes `(c + 6, 0)` and `(0, n + 1)` |
| `Bz n` | `Bv (c + 5)`, finishes `(6, n − 5)` | `C`, finishes `(c + 6, 0)` and `11 11 11 11 (100)^(n − 1)` |

These are the cases of the carry rule of `py/carry.py` (C means "absorbs"; the right column is the borrow), and an
induction over the crossed levels puts them together for every list and every tape on either side.
`py/lean_carry_model.py` is a Python copy of this Lean model: on a run of D alone it gives the same levels as the
carry rule for all 999,981 of 1,000,000 carries that end in a tick (the other 19 reach the end of the tape). The
first level L1 is crossed by a phase end exactly like the levels behind it (its Z form is the same), so every phase
end is: the front's pass to L1, this carry into L1 and the levels behind it, and the front finishing L1 according to
the signal.

**Lean, kernel** (`lean/Deep.lean`, with `lean/TailEnd.lean` and `lean/TailRules.lean` generated by
`py/gen_tail.py` from `data/tails.json`, which `py/tail_closure.py` computes): **the end of the tape is closed under
carries** (`deep`). Call a level *big* if a + b − (b mod 2) ≥ 8, and count the word `11 11 11 11 (100)^m` as one big
group if m ≥ 6. Ticks and all six left steps keep big levels big when the signal is strong (`Bv n`, `Bz n` with
n ≥ 7, which every crossed big level gives). After the big levels the tape ends in one of 32 fixed words (the first
26 seen in a run of the carry model, closed under all 66 runs below). For each of the 32 words and each crossed big
level `(c + 8, 0)` or `(c + 8, 1)` next to it, the run back to that level's left end is proved for every c
(`tail_step`; one word needs c = 0 and c = 1 run separately). Together: a carry entering any list of big levels in
front of one of the 32 words, in state A, comes back with a strong signal, big finished levels and again one of the
32 words. All theorems use only the standard axioms.

**Lean, kernel** (`lean/Front.lean`, runs in `lean/FrontRules.lean` generated by `py/gen_front.py`): **a whole clean
phase with every carry it can cause** (`nPhase`, `nEnd`). Say the tape behind the front is *deep* (`DeepT`) if it is
big levels followed by one of the 32 tape ends (and, if there is no big level at all, one of three tape ends that the
carry runs into directly, `bare27`, `bare28`, `bare30`). At a phase end with r = 0, 1 or 2 `100`s left, the head
passes the counter and the front and enters L1 in state A (`pass`); the carry runs into L1 and everything behind it
(`deep`); the head comes back with a signal and the front finishes (`finish`, nine runs): the counter gains 2 or the
y ≡ 1 regime starts (`cfgOne`), and a level that did not absorb the carry is finished as (2, n) or (6, n + 1). So
for all p and k, a phase from `cfg p (lv 0 (3(k + 1) + r) T)` with T deep ends in `cfg (p + 2) (lv 0 y' T')` or
`cfgOne p X T'` with T' deep. This covers ticks of L1, resets of L1 and cascades of any depth. The clean
configurations that blank tape reaches at steps 58,429 and 399,523 are deep (`start_deep`, `chain_deep`).

**Computed (checked, not proved)**: the level-reset rules for one and two levels (`frontmap.lstep`), and the hybrid
run on them to 800,000 phases.

**Open**: a proof needs the `y ≡ 1` regime, the E phases and the deeper cascades as closed rules, and then an
invariant that the resulting level machine never makes `1 1 C>1` or `1 1 E>0`.

**Lean, kernel: the whole proof** (`lean/One.lean`, `lean/OneRun.lean`; the 29 fixed runs in `lean/OneRules1.lean` ... `OneRules9.lean`,
5.5 MB, generated by `py/gen_one.py` with `bbtools.symtm`, about 80 s to compile).

- *The y ≡ 1 regime.* `oneCounter` turns the counter into a new front `q = p + 1` ahead of the twin level
  `W^2 11110 W^3 11 V^(X+2)`. A second bouncer `S2/S1` runs on it (`bnc`, by induction), and `yStage` reaches the
  copy stage `Cp n w R = 0^∞ C> 010 W^n VV W^w VV R` with `w = 2q + 4`.
- *The copy stage.* `cpx` takes the head through `Cp` into `R` in state A, a carry. `deepF` runs that carry through
  the first level `(a, b)` (tracked explicitly, so the front never meets a bare end word), the big levels behind it
  and the 32 end words, and returns a signal: `C` gives `Cp (n+2)`, `Bv`/`Bz` give `Cq`, which leaves a block front
  `cfg 0 (lv 0 (n+2) blocks)` with blocks `Bk v m R = 1011 W^v 11 V^m R` (`B10 (w−10)` then `B(v0+4)(M−3)`, or the
  pairs for `w = 10, 14`, or `B(v0+18)` for `w = 6`).
- *Absorption and the E phases.* `absorb1`, `absorbZ`, `absorbF` (from `ab`, `pz`, `pf`) fold the blocks into the
  front level; `eEnd` is a phase with `p = 0` that ends in N(2, ·) or in a new start of the regime.
- *The closed family.* `Fam` = N(p, y) with p even, 5p + 40 ≤ y; `cfgOne p X T` with p even, 6p + 44 ≤ X; or
  `Cp n w a b Ls i` with `w ∈ {6, 10, 14}` or `w ≥ 18`, big levels `Ls`, end word `i < 32` (one of
  27, 28, 30, 31 when `Ls = []`), `a ≥ 20`, `a + b − (b mod 2) ≥ 22`, `n + b ≥ 16`; the levels behind are always
  `DeepT`. `famStep`: each member reaches a member after k > 0 steps. `never_halts` follows from `start`,
  `start_deep` (N(2, 72) is in `Fam`) and `famStep`.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/lean/check.sh   # about 3 minutes
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_rules.py      # rewrites lean/Rules.lean
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_carry.py      # rewrites lean/CarryRules.lean
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/tail_closure.py   # the 32 tape ends, data/tails.json (1 s)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_tail.py       # rewrites lean/TailRules.lean, lean/TailEnd.lean (1 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_front.py      # rewrites lean/FrontRules.lean (20 s)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_one.py        # rewrites lean/OneRules*.lean (y ≡ 1 regime runs)
(cd holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py && python3 lean_carry_model.py)  # Lean carry = carry rule (6 s)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/run_accel.py 1000  # no halt in 10^1000 steps (7 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py exact   # front map vs exact run (3 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py synth   # 1,107 built starts (1 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py deep 60000   # hybrid, 25 min
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py levels 60000 # level rules vs exact, 70 s
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py ldeep 800000 # level rules, 6 min
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py lsynth       # 3,240 built level states (15 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py gadget       # the four end-of-tape shapes (1 s)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py dcount 1000000 # carry rule vs exact (15 s)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py lfull 60000  # all rules vs exact (70 s)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_stepper.py      # writes the explainer's step-through panel (pages/.../stepper.js)
node holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_stepper.js        # that panel: lemma jumps vs plain run, Fam, predicted next moments (2 s)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_stepper.py     # the same, and its carry counter vs py/carry.py on 20,000 carries (2 s)
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Rules.lean` | sweep and phase-end rules, the first two stages of the y ≡ 1 regime (`reset1`, `counter1`) and the six phase ends with L1 out of room (`r2b0` ... `r0b1`), generated by `py/gen_rules.py` |
| `lean/Macro.lean` | the encoding, `sweep`, `phase`, `end0`, `end2`, `cleanA`, `cleanB`; the start of the y ≡ 1 regime: `end1`, `oneCounter`, `cleanC2` |
| `lean/Reset.lean` | phases in which the first level has run out: `resetA0` ... `resetD1` |
| `lean/CarryRules.lean`, `lean/Carry.lean` | the carry through the levels behind the front for any number of levels: the eleven pieces (generated by `py/gen_carry.py`) and `carry_run` |
| `lean/TailRules.lean`, `lean/TailEnd.lean` | the 66 runs at the end of the tape and the 32 tape ends, `tail_step` (generated by `py/gen_tail.py`, 1.5 MB) |
| `lean/Sibling.lean` | the same table started in state B: that run enters `Fam` at step 77,699,191 (`sib_start`, `native_decide`), so the holdout `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` (this table renamed and mirrored) never halts (`H152969Sib.never_halts`) |
| `lean/SibKBase.lean`, `lean/SibK000.lean` ... `lean/SibK089.lean`, `lean/SibKernel.lean` | the same with the first 77,699,191 steps from state B by the kernel: 19 clean phases by `phase` (`phase_lc`), the rest by kernel runs of the list simulator in pieces of at most 40,000 steps (generated by `holdouts/recent-proofs/tools/sibling-fam/gen.py`; about 2.7 hours of kernel time; checked by `lean/check_big.sh`, run by hand, not by CI's `check.sh`); `H152969Sib.never_halts_kernel`, axioms `propext`, `Classical.choice`, `Quot.sound` |
| `lean/Deep.lean` | big levels and `deep`: a carry into big levels and one of the 32 tape ends gives the same kind of tape |
| `lean/FrontRules.lean`, `lean/Front.lean` | the front around the carry: 15 runs (generated by `py/gen_front.py`), `nEnd`, `nPhase`, `start_deep` |
| `lean/OneRules1.lean` ... `OneRules9.lean`, `lean/OneRules.lean`, `lean/One.lean` | the 29 runs of the y ≡ 1 regime, copy stage, blocks and absorption (generated by `py/gen_one.py`, 5.5 MB) and their statements in the tape encoding |
| `lean/OneRun.lean` | `yStage`, `deepF`, the block phases, the closed family `Fam`, `famStep` and **`never_halts`** |
| `lean/Start.lean` | from blank tape to the first clean phase (`decide +kernel`), and four clean phases |
| `lean/Axioms.lean` | axioms of the main theorems |
| `py/gen_rules.py` | writes `lean/Rules.lean` |
| `py/run_accel.py` | the accelerated run |
| `py/frontmap.py` | the decoded front map (N and E phases), the level-reset rules (`lstep`), the tape reader, and the hybrid runs (`hybrid`, `lhybrid`) |
| `py/gen_carry.py` | writes `lean/CarryRules.lean` |
| `py/tail_closure.py`, `data/tails.json` | the 32 tape ends and the 66 runs that close them |
| `py/gen_tail.py` | writes `lean/TailRules.lean` and `lean/TailEnd.lean` |
| `py/gen_front.py` | writes `lean/FrontRules.lean` |
| `py/gen_one.py` | writes `lean/OneRules.lean` |
| `py/lean_carry_model.py` | the Lean carry in Python, compared with `py/carry.py` on a 1,000,000-carry run of D (6 s) |
| `py/carry.py` | the carry counter: `carry`, `absorbs`, `lstep_full` (the phase rule with every cascade), the end of the tape (`gadget_closure`) |
| `py/check_frontmap.py` | checks of the front map and the level rules: `exact`, `synth`, `deep`, `resets`, `h2`, `levels`, `ldeep`, `lsynth`, `gadget`, `dcount`, `lfull`, `lfdeep`, `ddet` |
| `py/stepper_src.js`, `py/gen_stepper.py` | the explainer's step-through panel: the run from blank tape with the Lean sweep and copy lemmas as jumps, read back into `Fam` at every left-end visit, the next moment predicted from the Lean statements; the carry counter run alone by `Carry.lean` and the 66 tape-end runs. `gen_stepper.py` writes `pages/holdouts/<machine>/stepper.js` |
| `py/check_stepper.js`, `py/check_stepper.py` | tests of that panel in Node (and against `py/carry.py`) |

## Pages

The explainer has a step-through of the proof ("The proof, step by step"): the run from blank tape at every moment
the proof names, each with its case of `famStep`, the Lean theorems it uses and the next moment computed from them,
and the carry counter behind the front run on its own.

- [`pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/explainer.html`](../../pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/proof-status.html)

## Rocq version (merged upstream)

The proof was ported to busycoq's definitions as [busycoq pull request 130](https://github.com/ccz181078/busycoq/pull/130) (6 December 2026). On 9 December 2026 busycoq's maintainer merged a shared, simplified version of pull requests 130 and 138 into the BB6 branch: `verify/PR130_138_NestedBouncer.v` (1,464 lines, commit e4a955c, crediting the arithmetic invariant to this repository); `TM1.nonhalt` is this machine. Recompiled here with Coq 8.20.1 (55 s), closed under the global context.

## For later

1. (Done: busycoq BB6 e4a955c, see above.) Port `never_halts` to busycoq's definitions (Coq), as a second check.
2. Make the copy-stage and block lemmas shorter: `lean/OneRules.lean` is 5.5 MB (nine files) because every run is a separate
   symbolic proof.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`](../1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
