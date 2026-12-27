# What cryptids PR 123 teaches (27 December 2026)

[cryptids PR 123](https://github.com/google-deepmind/cryptids/pull/123) (Javier De Jesus, opened 27 December, open,
head `11393a4e`) proves that two holdouts never halt:

* `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` from blank tape (`is_not_halt`, 2,341 lines of Lean in
  `BusyBeaver/BB6/NonHalt/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.lean`);
* `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`, which is the same table with the states renamed and started in state
  B (`is_not_halt_from_B`, plus a 57-line bridge file).

The watch thread built both here: standard axioms only, leanchecker OK, and the tables match ours (logs in
`/mnt/project-files/upstream-watch/cryptids-prs/123/`). It is also queuing the site update that marks the two as
decided, so this note does not change their status.

## How the proof goes

*Words and digits.* The tape left of the head is a list of blocks of 1s, nearest first. With `S p = 0 1 p`, the two
digits are `X0 p = S (S p)` and `X1 p = 1111 p`. A *tick* takes the head once over a word `V` and leaves `V'`. If `V`
ticks to `V'`, then `X0 V` ticks to `X1 V` and `X1 V` ticks to `X0 V'`, so the digits form a binary counter. This
matches our "blocks of 4m+1 ones, binary clock" reading.

*Hits.* The ticks of the overflow words `(2k+1)` and `(2k+1, 2, 4d+1)` are *hits*. A hit uses the three cells `111`
right of the head, and any other cells there could lead to a halt (our `F> 0 0 0` context). So the whole proof is
about one claim: every hit lands in front of `111`.

*Fuel instead of reachability.* The proof never shows that a word reaches its next hit. It uses
`Goes m κ m' κ'`: for every `n ≤ m`, if the machine makes `n - (m - m')` steps from `κ' R`, then it makes `n` steps
from `κ R`. With fuel 0 this holds trivially, so one induction on the fuel `m` gives "the machine makes `m` steps" for
every `m`. Each rule only has to say "this costs at least one step and leaves a configuration of the same kind".
Showing that a counter actually gets to its overflow, the part our drafts kept getting stuck on, is never needed.

*Frames.* A frame is a base word `V` with one short block and a block of `4b+1`, `4b+2` or `4b+3` cells (`Fb`, `Gb`,
`Hb`). It runs through `2^(b-1)` or `2^b` ticks of `V`. There are only four cases, split by how many hits fall
inside: none (F0), one in `Fb` (F1), one in `Gb` (G1), two in `Fb` (F2). A frame ends in the next frame, or a new base
is born.

*Time bounds (`Sp`, `Bd`).* A *class word* is `S (dig k v U)` with `U` one of two roots and `v` not too large.
`Sp l s m X` says that `X` ticks until it is an overflow word of a known form, and that the number of ticks `x` lies in
an explicit window. For a one-block form `(2a+1)` the window is `2^a + 2 ≤ 2x` and `x + 2^l ≤ 4·2^a`, where `l` is the
level of the groups `1111`/`1110` right of the head. So the hit always comes before those groups run out, and it
lands in front of `111`. Each new base is again a class word (or its tick) with digits `X0`, `X1` or none nearest the
head, so `Sp` holds again with less fuel (`xm`, `cl_frame`). The start is concrete: 527 steps from blank tape, or 62
steps from state B.

## What we can reuse

1. **The fuel induction `Goes`** (lines 268 to 310, about 40 lines with `trans`, `comp`, `dec`, `zero`). It is
   independent of the machine. Any of our Lean drafts that proves "every tick that starts also finishes" and then
   stalls on "the counter reaches its overflow" can switch to it. Upstream busycoq has nothing like it, so it is worth
   a short Coq version if one of our upstream PRs needs it.
2. **Splitting by the number of hits in a frame.** Four cases cover everything because the time bounds keep a third
   hit out of every frame. That is the general pattern to look for. If two dangerous events can be shown to be at
   least a fixed number of ticks apart, a small case split replaces a closed form for the whole orbit.
3. **Windows, not exact times.** `Bd` gives an interval for the time of the next hit, not its value. The interval is
   closed under the frame rules, so no orbit has to be computed.

## Comparison with our own work on the first machine

`holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/` had the halting context `F> 0 0 0` and its converse
(`lean/Rules.lean`, `lean/HaltPred.lean`), the 21-step rule at the right end, shift rules, a tick (`lean/Tick.lean`)
and device/trip rules. `DRAFT_RULES.md` (21 December) found 73 kinds of change in 129 visits to the tape ends and
called the run open-ended. That is the reason we never wrote a rule table. PR 123 explains why: the changes at the
ends depend on which frame case applies and on the digits, and there are only four frame cases. The near misses
`F> 0 0 1` we logged at steps 257, 11,457, 16,839,809 and 2,371,684,619 are hits whose window came close to its
edge. Our draft had the same pieces up to the tick. It lacked the fuel trick, the frame split and the time windows.
Nothing in our draft goes beyond PR 123, so the draft is superseded once the PR merges.

## Which other open machines the method could decide

Of the 64 machines labelled "Shift-overflow counter" in `FAMILIES.md`, most halt through a structural event (a
restructure, a stack drain, a separator pattern), not a timing coincidence. The method fits when the halt needs a
counter's overflow to meet a second clock at the wrong moment. Three entries look like that:

| machine | why it fits | what is missing |
|---|---|---|
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | Base-4 counter whose digits carry timers. A halt needs several timers to run out in the same short window. Lean already proves the 33-rule chunk model and that the model halts only if it gets stuck. Run-out moments of neighbouring digits were never closer than 7.75 periods up to 10^3000 steps. The same tape shape halts with other timers (`lean/Perturbed.lean`), so a proof has to use the actual timer values, and that is exactly what a `Bd`-style window does. Its twin `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` is decided upstream (busycoq PR 148). | A window invariant for neighbouring timers that is closed under a carry, the analogue of `Sp`. This is the best next target. |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` and its renamed table `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | Closest relative by family ("blocks of 3m+2 ones, binary clock"). The record periods double, and a disturbance walks one block per record, like a frame. Lean already has the call rules for every block size and the twin reduction. | Here the halt needs a second call on the head in one round, and the ratio that decides it behaves like a sum of many small independent parts (between 0.31 and 0.35 in the nine largest rebuilds, see the machine's README), not like a quantity boxed in by bounds. A time window like `Bd` may not exist, so treat this as an experiment. |
| `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | Two binary counters on one tick, and a halt needs a restructure when the long counter overflows. Lean proves both ticks. | Whether the restructure can produce `1 0 B>1` depends on the phase of the short counter when the long one overflows. That is a timing question, but the restructure itself has not been decoded. |

The "clock and word map" machines (`1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`, `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`,
`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`, `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`,
`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`) halt only at a phase end. Their phase-end rewriting is not known in
closed form, so the frame split has nothing to split yet. The fuel trick still applies to their proved ticks.

None of these is decided by this note. The study only says where the method is worth trying first.
