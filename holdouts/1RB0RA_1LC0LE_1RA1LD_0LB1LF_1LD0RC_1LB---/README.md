# 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---

bbchallenge id 112769, a six-state holdout of group G05 (growth class fixed/sqrt: the tape grows to the left like
the square root of the step count, the right end hardly moves). **Open.** The machine is a stack of nested counters
whose front level follows a Collatz-like map `y ↦ 4y/3`; the clean part of that map is proved in Lean for all
values, and the run is followed (exactly, by the shared cycle accelerator) to 10^1000 steps without a halt.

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

**No reset halts for any residue of y.** A level reset sees the front only through its residues. Every distinct
state just before a reset in the first 12,000 hybrid phases (238 of them: mode, p or k, L1 and the levels behind
it) was rerun exactly with y replaced by each of 1000, ..., 1026 (all residues mod 27) until the run was back in a
phase with room: 14,187 exact runs, **no halt** and no run that failed to come back (`check_frontmap.py resets`).
So in every reset context met so far, no residue of the front leads to the halting transition: a halt would need a
reset context that has not occurred yet (a deeper level running out in a new combination).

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

**Lean, `native_decide`** (`lean/Start.lean`): `start`, blank tape reaches `cfg 2 (lv 0 72 (lv 12 26 R3))` after
58,429 steps (list simulator of `TM/Fin.lean`, compared after dropping trailing blanks, `app_trim`). Then
`clean_chain` (kernel) runs four clean phases to step 399,523. `lean/Axioms.lean` prints the axioms. Also
`blank_runs_native` (10^7 steps, `lean/Blank.lean`).

**Computed (trusted)**: `py/run_accel.py 1000`: the shared cycle accelerator (`bbtools.cycles` on 3-cell blocks,
every jump an instance of a cycle rule proved symbolically by `bbtools.symtm`) runs **10^1000 steps without a
halt** in about seven minutes (5,609 cycle rules, 3,726 jumps; 10^300 takes two minutes). The tape then has about 20 run-length blocks: the
levels described above, with counts of hundreds of digits.

**Heuristic**: the rules keep their shape across 10^1000 steps; the residues of `y` mod 3 look irregular, as in a
Collatz-like map.

**Open**: a proof needs the `y ≡ 1` regime and the reset of every level as closed rules, and then an invariant
that the resulting level machine never makes `1 1 C>1` or `1 1 E>0`.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/lean/check.sh   # under a minute
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_rules.py      # rewrites lean/Rules.lean
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/run_accel.py 1000  # no halt in 10^1000 steps (7 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py exact   # front map vs exact run (3 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py synth   # 1,107 built starts (1 min)
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/check_frontmap.py deep 60000   # hybrid, 25 min
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Rules.lean` | sweep and phase-end rules, and the first two stages of the y ≡ 1 regime (`reset1`, `counter1`), generated by `py/gen_rules.py` |
| `lean/Macro.lean` | the encoding, `sweep`, `phase`, `end0`, `end2`, `cleanA`, `cleanB`; the start of the y ≡ 1 regime: `end1`, `oneCounter`, `cleanC2` |
| `lean/Start.lean` | from blank tape to the first clean phase, and four clean phases |
| `lean/Axioms.lean` | axioms of the main theorems |
| `py/gen_rules.py` | writes `lean/Rules.lean` |
| `py/run_accel.py` | the accelerated run |
| `py/frontmap.py` | the decoded front map (N and E phases), the tape reader, and the hybrid run |
| `py/check_frontmap.py` | checks of the front map: `exact`, `synth`, `deep`, `resets`, `h2` |

## Pages

- [`pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/explainer.html`](../../pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/proof-status.html)

## For later

1. Finish the four new rows of the front map in Lean. `cleanC2` covers the start; still to do are the phase of the
   small front p + 1 against `twin` (three cases by p mod 3), the secondary bouncer (p/2 rounds, an induction like
   `phase`), the copying phase (two `100`s per round, about y/2 rounds) and the end, then the same for E phases.
2. Decode the level resets (L1 runs out with b = 1..4, in N or E mode); the transient forms are listed by
   `frontmap.classify` as mode `?`. With those the level machine is closed.
3. A closed-set proof: since no reset context halts for any residue of y (above), try to show that the set of
   level configurations (y abstracted to "large, any residue") is closed under the phase and reset rules.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`](../1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
