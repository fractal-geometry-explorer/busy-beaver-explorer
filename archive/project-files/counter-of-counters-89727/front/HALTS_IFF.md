# Halts-iff picture for 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA

Status: conjecture with a three-step proof plan. Every step is backed by sampling plus the real run to 3·10⁹ steps.
No step is proved exhaustively yet. Written 9 Dec 2026 (thread "counter of counters", item 7 of brainstorm-20-dec08).

## Notation

- A group p.q is the word (01)^p (11)^q.
- Counter digits: a = 2.5, b = 2.1, c = 3.4, d = 4.3. Walls: 2.3 and 3.5. W = 2.2 (W runs double from one digit to the next).
- A group passes the carry iff q ≥ 2 and q mod 3 ≠ 1 (`group_macro.isPass`).
- The machine halts exactly when state D reads 11.
- Macro: `py/group_macro.py`. It has the proved pass core, end transition, local symbolic step, overflow and Eend.
- The CS frame is ⟨groups, 001 Y, B⟩. Y is the old tape to the right of the counter.
- The leftmost group is written first, as in `fmt(reversed(gs))`.

## The halting mechanism

1. Overflow means a carry runs through every group up to the leftmost 1.4.
2. The exact double-overflow rule (context-free, checked 300/300):
   - First overflow: Y₁ = conv(t_far) … conv(t_near) · 010010 · Y_old.
   - Second overflow: Y₂ = 00101 · Y₁.
   - Table: `halt/conv_table.txt`.
3. After a double overflow the machine runs an excursion. It rebuilds a small counter while it eats the tokens of Y.
4. If an overflow happens while the remaining old tape starts with 0001, the head meets 0000. The machine then halts within 2–3 passes.
   - Example on the plain TM (`halt/hscan.c`): the CS tape 1.4 4.3 3.6 3.5 2.3 W1 3.5 W2 halts after 975 steps.

## Conjecture

> For tapes whose body groups lie in the real alphabet (the groups seen in the real run), the machine halts iff at some
> overflow the group right after the leftmost 1.4 (the "slot") is not 2.5 or 2.6.

The alphabet condition is needed. A tape whose body uses 4.2 and 3.2, which never occur in the real run, halts with slot 2.6:

- The tape, farthest group first: 2.6 4.3 4.2 W1 4.3 W2 4.2 W5 2.6 W11 4.2 W20 2.3 W42 3.5 W258 3.2 W343, then the leftmost 1.4 and a blank Y.
- On the plain machine it halts after 23,271 steps (`halt/hscan2.c`).
- The old `hscan.c` silently cuts lines over 4096 characters, so its results on long tapes are not valid.
- The real alphabet up to 3·10⁹ steps is in `halt/realgroups_3e9.txt`. It contains no 4.2, 3.2 or 5.3.

Non-halting from the real start therefore reduces to this invariant: whenever the leftmost group is 1.4, the slot holds 2.5 or 2.6.

## Proof plan

1. **Excursion moves never halt, except through an overflow at a 0001 point.**
   - Evidence: token closure (NOTES 02:35/02:50).
   - `table/front_bfs.py` with EEND: 1,982,585 moves and no halt.
   - `table/front_bfs2.py`: all 462 bad overflows start with 0001.
2. **An excursion's counter can overflow only at its start, and the start depends only on the old left part.**
   - Evidence: real excursions lasted 4, 6, 9 and 65 passes. The next overflow came 5, 7, 114 and 11,675 passes later.
   - Danger exists only while the new counter is small. The closest approach was 2 non-pass groups, at pass 11914 (`halt/margin4_16000.txt`).
3. **The rebuilt left part again has 2.5/2.6 in the slot.** Evidence below.

## Evidence for steps 2 and 3

**Random overflow tapes** (`halt/leftscan.py`)
- Leftmost 1.4; every other group passes; random body; doubling W runs.
- Unrestricted slot: 20 of 210 tapes halt, and every halting tape has 2.3, 3.3, 3.6 or 4.3 in the slot.
- Slot restricted to 2.5/2.6 (`REAL`): 200/200 excursions finish without halting.

**The 4 real overflow left forms** (`leftscan.py EXACT`, seed 7)
- Forms: 1.4 2.6 4.3 / 1.4 2.5 2.3 4.3 / 1.4 2.6 3.5 3.6 / 1.4 2.5 2.3 3.5 3.3.
- 150/150 excursions finish.
- Left part at excursion end:

| Left part | Count |
|---|---|
| 1.3 6.8 2.3 … | 62 |
| 1.3 5.2 3.5 … / 1.3 5.2 2.1 3.2 | 68 |
| 1.4 2.5 2.3 … | 11 |
| 1.4 2.6 2.1 … | 7 |
| 1.3 5.1 6.2 3.2 | 1 |

**The 1.3 → 1.4 step** (`halt/onethree.py`, seeds 1–2, 80 random bodies per form; `halt/onethree_s1s2.txt`)

| From | Leftmost becomes 1.4 with |
|---|---|
| 1.3 6.8 2.3 | 1.4 2.6 2.1 (80/80) |
| 1.3 5.1 6.2 3.2 | 1.4 2.6 2.1 (80/80) |
| 1.3 5.2 3.5 | 1.4 2.5 2.3 (80/80) |
| 1.3 5.2 2.1 3.2 | 1.4 2.5 2.3 (80/80) |

The result does not depend on the body. So the cycle {1.4 2.5/2.6 …} → overflow → excursion → {1.3 forms, 1.4 2.5/2.6} → {1.4 2.5/2.6} closes on every sample.

**The left-part chain** (`halt/leftstab.py EXACT`, seed 11, 120 excursions; `halt/leftstab_s11.txt`)

The new counter's 3 farthest groups pass only through this chain. Every one of the 120 excursions follows it:

    1.1 -> (empty) -> 1.2 -> 1.3 4.1 -> 1.3 5.1 5.1 -> 1.3 5.1 6.2 -> 1.3 6.8 2.3 -> 1.4 2.6 2.1   (68 runs, old slot 2.5)
                                    \-> 1.3 5.2 2.1 -> 1.3 5.2 3.5 -> 1.4 2.5 2.3                (52 runs, old slot 2.6)

- The branch matches the old slot exactly: 68 tapes had 2.5 and 52 had 2.6. So **the slot alternates 2.5 ↔ 2.6 from one overflow to the next**.
- The body decides only *when* a carry reaches the left part. Some steps came early and some late, up to pass 396 of a 503-pass excursion. The body does not decide *which* step comes next.
- The groups that stop a carry (4.1, 5.1, 2.1, all q = 1) make the left part a tiny counter of its own. That is the "counter of counters".
- So steps 2 and 3 reduce to a finite local check: for each of the 9 chain states, a carry arriving from a passing group yields the next state. A symbolic body is needed only for the first few passes, through 1.3 4.1, where the new counter is small and an overflow is possible.

**The far-window closure** (`halt/farwin.py`; `halt/farwin_exend.txt`)

- The far end of the counter changes only through the proved pass core (Rs, MRs, E-turn, C-turn). So a window of the K farthest groups evolves exactly, as long as the near-end step does not reach it.
- The one unknown is the group just outside the window when an E-turn fires at the window's nearest group. It is over-approximated by any passing group of the core-closed alphabet (90 groups).
- Seeds: the 50 far-6 windows at excursion end.

| K | Window states | Stuck | Bad overflows |
|---|---|---|---|
| 3 | 31 | 0 | 0 |
| 4 | 116 | 0 | 0 |
| 5 | 616 | 0 | 0 |
| 6 | 5004 | 0 | 0 |

Every overflow has slot 2.5 or 2.6, so from the excursion end to the next overflow the invariant holds for any body. The mechanism:

1. 1.3 passes, so a full carry turns it into 1.4.
2. The same carry turns the 5.x/6.x group next to it into 2.5/2.6.
3. From then on, a carry that reaches the slot always overflows.

Seeding with any third group instead does give bad slots (2.7, 2.8; `halt/farwin_second.txt`). So the excursion-end windows have to come from an exact excursion-start check.

**Real run to 3·10⁹ steps** (`halt/realleft.py` on 22,620 B-right frames; `halt/realleft_3e9.txt`)
- The 4 farthest groups take only 21 forms.
- The slot is 2.6 in 10,928 frames and 2.5 in 9,602 frames. The only exception is W1 once, at step 113.

**Why the slot can change only at an overflow.** 2.5 and 2.6 both pass the carry. So a carry that reaches the slot always continues to the leftmost 1.4, which is an overflow.

**Runs through several overflows** (`halt/chainrun.py`, `halt/chainrun_s2.txt`; 22 tapes, 30,000 macro passes each)

- 37 overflows, with no halt.
- At every overflow, every body group lies in the real alphabet.
- At all 15 pairs of consecutive overflows, the slot alternated between 2.5 and 2.6.
- Some groups outside the real alphabet (3.2, 5.3, 7.2) do appear right after an excursion. They are gone by the next overflow.
- Why they disappear: when the excursion ends with leftmost 1.3, the 1.3 → 1.4 step is a full carry that rewrites every group. The core can never produce 4.2 or 5.3.

## Update, 9 Dec 09:30 UTC: the condition is on the deep body

- **Halting tapes from groups the run does use:** a tape can halt even with slot 2.6 when 3.3 or 3.6 sits deep in the body.
  - Example: 2.6 4.3 W1 2.3 2.3 3.3 W4 3.6 W6 … then 1.4.
  - 7 such tapes, each confirmed on the plain machine (`halt/nest_halts.txt`), halting after 39–42 thousand steps.
- **The real run never has these groups deep in the body:**
  - At far index ≥ 6 the run shows only 2.1, 2.2, 2.3, 2.5, 3.4, 3.5, 3.7 and 4.3 (`halt/realbody_3e9.txt`).
  - 3.3, 3.6, 2.4 and 2.6 occur only in the left part.
- **Every excursion start with a real deep body checked:** 4 left forms × all 125 three-group body prefixes over {2.2, 2.3, 2.5, 3.5, 4.3}, 4 random tails each (`halt/exenum.py DEEP`).
  - No nested overflow in 2,000 runs.
  - The far 4 groups settle by pass 15.
  - They do not depend on the tail, except the 4th group for one prefix.
  - 18 far windows result, and the far-window closure from them has 78 states with only 2.5/2.6 slots.
- **Revised conjecture:** while every passing deep group lies in {2.2, 2.3, 2.5, 3.5, 4.3}, the machine never halts. The remaining key gap is to prove that this deep-body invariant holds along the real run.

**Deep-body invariant, partial** (`halt/deepclose.py`, `halt/nearwin.py`)

- The deep alphabet D = {2.1, 2.2, 2.3, 2.5, 3.4, 3.5, 3.7, 4.3} is closed under the pass core acting inside the body.
- At the near end, a closure of the 3 or 4 nearest groups plus Y, seeded from settled states, never pushes a group outside D into the body. It has 66 states for 3 groups and 124 for 4.
- Seeding from every D window with any Y does push 3.3, 2.4 and 3.6 into the body (for example, nearest 2.1 with Y = 01_). So the invariant is coupled to Y.
- It needs the exact set of near states that an excursion leaves behind. Right after an excursion ends, the near end still holds odd groups (`halt/exend.py`).
- Settled seeds (`halt/settle.py`): all 1,000 sampled excursions settle into D near states within 9 passes after their end. From those 42/95 seeds, the near closure has 99 states for 3 groups and 256 for 4, and pushes only D into the body.

**Far part, status 9 Dec 18:30 UTC** (`halt/farD.py`, `halt/farseed.py`)

- The far-window closure under the exact Lean pass, with any D neighbour, is clean for the far 3 groups (13 states, slots 2.5/2.6 only).
- But far index 3 to 5 is a zone of slow groups (3.3, 3.6, 2.4, 5.x, 6.x) that often stays until the next 1.3 → 1.4 carry.
- A window of 6 seeded after the zone clears still pushes 2.4, 2.6 and 2.8 past index 6 in the over-approximation, which the run never shows.
- The far part needs a sharper state, with exact far indices up to the first blocker, before it can go into Lean.

## Status 9 Dec 21:10 UTC

The normal-running half is now proved in Lean (L9, L10). Between two overflows nothing can go wrong, and every overflow from a tape of the invariant form has a good slot. What is left for non-halting:

1. Each excursion returns to the invariant form without halting. This is sampled (`exstart`, `settleR`, `oddfate`), and it is the token-level part of the old explorer.
2. The D part never becomes empty.
3. The first 1,133 steps, which a finite simulation covers.

## Lemma list (status)

| # | Lemma | Status |
|---|---|---|
| L1 | The pass core writes only groups 2.q (Rs), P.q (MRs, where P−1 is the p of the turning group 2.1/5.1/…) and (p+1).3 (C-turn). It never writes 4.2, 3.2 or 5.3. | **Lean**: `Rs_fst`, `MRs_fst`, `turnC_fst`, `core_never_42` in `lean/Slot.lean` |
| L2 | A full carry, where every group passes, rewrites the whole tape into 2.q groups plus one leftmost 1.q. | **Lean**: `full_carry` |
| L3 | A carry that reaches a slot of 2.5/2.6 under a leftmost 1.4 is an overflow. The pass is undefined exactly there. | **Lean**: `overflow_none` (every group passes except a leftmost 1.q with q ≡ 1 mod 3, so `pass f = none`) |
| L4 | From each excursion-end far window, the far end evolves by the core alone and reaches an overflow only with slot 2.5/2.6. | finite check, sampled seeds (`farwin.py`) |
| L5 | An excursion that ends with leftmost 1.3 is followed by a full carry (1.3 → 1.4) before the next overflow. So by L2 nothing it wrote survives. The new slot is the last group of Rs of the second group: 5.q gives 2.5 (q ≢ 0) or 2.6, and 6.q with q ≢ 0 gives 2.6. | **Lean**: `one_three_step`; that the 1.3 → 1.4 carry comes before the next overflow follows because 1.3 passes |
| L6 | Groups outside the real alphabet left by an excursion that ends with leftmost 1.4 (4.2, 5.3, 2.8, …) are rewritten before the next overflow. | sampling: `halt/end14_s51.txt` (76 such excursions, 152 next overflows, all bodies clean) and `halt/oddfate_s61.txt` (69 odd groups: 41 first passed by an ordinary carry, 25 are turning groups, 2 reached by the end step, 1 never touched, 0 first touched by an overflow). It reduces to a property of the excursion-end far window: either the leftmost is 1.3, or a non-passing group sits between the slot and every odd group. |
| L7 | An overflow with slot 2.5/2.6 and a clean body starts an excursion that does not halt and ends in a chain state. | sampling (`exstart.py`, `leftstab.py`) |
| L9 | In normal running the near end never pushes a group outside D into the body. The tape is a window of R (21 states), then D groups, then any far part, and each pass that stops before the far part preserves this. | **Lean**: `near_inv` in `lean/NearEnd.lean`. Entry into R after an excursion is sampled: within 11 passes in all 1,000 cases (`halt/settleR.py`). |
| L10 | Between overflows, the tape 'window of R, nonempty D part, far part of RF (14 shapes)' is kept by every pass, and an overflow from it has slot 2.5/2.6. The real run has this form at 22,600 of 22,619 moments (all after step 1,133). | **Lean**: `step_inv`, `far_overflow` in `lean/FarEnd.lean` |
| L8 | An overflow with a bad slot halts. | sampling (`leftscan.py`, plain-TM confirmation) |

The Lean file is compiled with the repository's `check.sh` (Pass.lean and its imports): ALL CHECKED, no `sorry`.

## What is missing for a proof

- **Body alphabet closure.** Show that 4.2, 3.2, 5.3 and similar groups never appear in the counter body. This is a group-level invariant of the pass core plus the end step.
- **Excursion start, real bodies only** (`halt/exstart.py`, 300 tapes): no halts. The near-end step stops touching the far 6 groups within 16 passes of the overflow. The far-window closure on all 109 seeds has 5161 states and no bad overflow. The seeds are still sampled, not enumerated.

- The excursion-end far windows must be enumerated exactly (a symbolic excursion start from the 4 overflow left forms). The case where the near-end step reaches the far window of a short counter must be covered too.

- Step 2 and the 1.3 → 1.4 step need a **symbolic body**: any word of a, d, walls and W runs, as an automaton instead of random samples. The remaining work is to show that the start of the excursion and the 1.3 → 1.4 carry read only boundedly many far tokens.
- Step 1 needs the token-level closure of `front/explore7.py` to finish without violations.
- Then the Lean statements: slot invariant ⇒ no halt, and a slot violation ⇒ halt within the bound.

## Halting odds (heuristic)

The real run keeps the slot in {2.5, 2.6} deterministically. If the invariant is closed, the machine does not halt. Under this picture the odds of halting rest only on the invariant failing for some body that is not yet sampled. The current evidence gives no sign of that.

## Excursion step, 9 Dec 22:00 UTC
Synthetic Inv tapes with arbitrary DP bodies do not always return to Inv after an overflow (18 of 40 did within
3000 passes; the rest carry 3.3/3.6/2.4/5.x/6.x residue into the far part, the residue behind the halting tapes).
So "every excursion returns to Inv" is false for the finite invariant alone and needs the exact reachable body
family (run lengths). That is the open arithmetic core; the finite-state part (L1–L10 except the excursion) is done.
