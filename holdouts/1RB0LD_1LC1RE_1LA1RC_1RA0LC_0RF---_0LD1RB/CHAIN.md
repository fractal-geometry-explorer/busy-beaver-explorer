# Chaining a halting certificate for 1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB

State on 23 December 2026 (thread "Chain a full halting certificate", brainstorm-50-dec23 item 3). The machine is
not decided. This note says what a kernel-checked halting proof is made of, which parts exist, and what the open
part (near-end liveness, item 2) has to deliver so that the parts join.

## The four parts

Everything is about `transX`, DeepMind's table started in state C (`lean/SyncDM.lean`: it halts from blank tape iff
the holdout does). Lean orientation: the far end of the tape is on the **left**, the near end (where the head
starts) on the **right**; this is the mirror image of the `statec/fe` engine.

| part | statement | state |
|---|---|---|
| 0 | holdout halts iff `transX` halts | proved, `SyncDM.halts_iff` |
| 1 | blank tape reaches the true-orbit checkpoint (about 2.87 million DeepMind commands) | not in Lean; the first 6,000 commands compile in DeepMind's framework in 36 s (project files `statec/eng/gen_lean.py`), so the whole prefix is about 5 CPU hours of `decide +kernel` in chunks, plus a bridge from their semantics to `TM.steps` |
| 2 | the far end, handed the head again and again, halts | last 150 hand-backs proved (`lean/FarTail.lean`); the rest is computed (`statec/`, `py/gen_far_tail.py`) |
| 3 | the near end hands the head back every time (near-end liveness) | open, item 2 |
| 4 | parts 2 and 3 join into "the machine halts" | proved for any machine, `TM.Cut.halts_of_far` |

## How the two ends join (part 4, `tools/lean/TM/Cut.lean`)

The far end is a state machine on its own states `Φ`. From an in-configuration `inC φ T` (the head has just come
through the cut; `T` is the whole near side, unknown) it halts, or it comes back to the cut in `outC φ' T` with `T`
untouched. Both are proved **for every tape `T`**. The near end is not followed. It is asked for one thing:

```
near : ∀ b φ φ' T, next φ = .next φ' → P (b+1) φ T → ∃ T', Reach (outC φ' T) (inC φ' T') ∧ P b φ' T'
```

`P b φ T` is the near end's own invariant ("good for `b` more hand-backs"); the chain never looks inside it.
`halts_of_far`: if the far end halts within `b` hand-backs and `P b φ T` holds, the machine halts from `inC φ T`.
Neither side's proof mentions the other side's tape, so the "far end depends only on the number of crossings"
induction that `statec/README.md` lists as unproved is not needed as a separate theorem: it is this statement.

## The far end as a checked simulator (part 2, `tools/lean/TM/Open.lean`)

`Open.lean` is a run-length simulator for a tape whose sides end in unknown tape: ordinary steps and crossings of
runs (rotation allowed, one-copy rule checked by bounded simulation), each proved for every tape beyond the known
runs; a move that would read the unknown tape fails. `excursion` runs until the head is about to read the unknown
near side; `handback` then puts the head back by a table of **ports**; `farNext` is the two together, and
`halts_of_farNext` is `halts_of_far` for it. The run itself is one kernel evaluation (`decide +kernel`), no log:
the only inputs are crossing hints, which can make a run stuck but not wrong.

The cut used here is the **second far digit**. 1,000 copies of it belong to the far end, the rest of that digit and
everything nearer the head is the near tape. Over the last 10,408 far units before the halt (from
`statec/halt_pre.ck`) the far end makes 83,282 excursions (3,824,578 steps and 208,183 crossings in this
simulator) and halts in the configuration the exact engine ends in (`statec/halt_final.ck`: state E reading 1,
the same 29 cells to the far side). It uses 4 ports and 21 crossing hints, and at the halt 998 of its 1,000 copies are still whole.

### The four ports: what item 2 has to prove

A port is (state `q` the head leaves in, cells `u` behind it, the cut block's word `v`) and (state `q2` and cell
`u2` it is handed back on). With `X` any tape that starts with copies of `v` (the far end) and `T` the near tape:

```
⟨app u X, T, q⟩   reaches   ⟨X, app u2 T', q2⟩        (left tape, right tape with the head on its first cell, state)
```

| leaves in | cells behind (nearest first) | block word `v` (nearest first) | handed back in | on cell |
|---|---|---|---|---|
| C | 1 1 0 | 111110111 | A | 1 |
| F | 0 1 | 101111111 | A | 1 |
| B | (none) | 111101111 | D | 1 |
| E | 1 | 101111111 | A | 1 |

In each row the hand-back is the one crossing of a block of `v` towards the far end (`lean/CrossX.lean`,
`statec/clos.py`), taken at a copy boundary. So the near theorem is: for each row, and every near tape satisfying
its invariant with budget `b + 1`, the near end (the rest of the cut digit and everything nearer) brings the head
back across the cut digit, with an invariant of budget `b`. `TM.Open.farNext_port` gives exactly this case split
from `next φ = .next φ'`. Two things the near proof should plan for:

- **The cut digit's count.** The far end's future depends on exact counts only inside the far end. With the cut
  at the second digit, that digit's count is near-side information, and it becomes far-side information at the
  next far event (when the outermost digit runs out). Over the whole 3.6·10^7 units the far digits that run out are
  the first four, so either the cut sits above them (about the tenth digit, as `statec/drive.py` does, at
  4^9 excursions per far unit) or the near invariant must carry the exact count of the cut digit. The first is
  cleaner for the near proof; it needs the far end's digits to be advanced in closed form (below).
- **Budget.** `P` must count hand-backs, not far units. At the second digit that is 8 per far unit.

## Cost, measured

| what | number |
|---|---|
| kernel, `Open.farNext` as written | about 6 ms per move (300 hand-backs = 14,502 moves in 107 s; the last 150 in 62 s) |
| last 10,408 far units, same method | about 4 million moves, about 7 CPU hours |
| whole far end (3.6·10^7 units), same method | about 10^10 moves: out of reach |

So the far end cannot be replayed move by move. What it needs, in order:

1. **Rules with symbolic counts.** Between far events the far end is periodic: its excursions repeat with period 14
   hand-backs (six `C`/`F` pairs, one `B`/`E` pair) while the outermost digit loses one copy per 8. `Open.lean`'s
   moves are already proved for every count; what is missing is a count type `a + b·x` and the period lemma
   ("`k` periods at once"), as `TM/RSim.lean` has for closed tapes. Then a far unit costs nothing and only the four
   far events are replayed.
2. **A faster kernel run** for the events (word comparisons through `DecidableEq` dominate; hints indexed by state
   and words packed into numbers should give 10x or more).
3. **A cut above the digits that run out**, with DeepMind's digit rules (`qZ_open`) as the closed form for the
   calls that do not reach the far end. This is where part 2 would move into DeepMind's framework, which already
   proves those rules for this table.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB/lean/check.sh   # FarTail.lean: about 1 minute
python3 holdouts/1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB/py/gen_far_tail.py 150               # rewrites lean/FarTail.lean (26 s)
```
