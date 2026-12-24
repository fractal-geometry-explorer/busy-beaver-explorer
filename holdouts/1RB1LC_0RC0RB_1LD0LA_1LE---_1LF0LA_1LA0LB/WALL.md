# What is left: the wall

`lean/Orbit.lean` proves that the machine halts from blank tape only if the orbit of the closed map `nextS` from
s4 (header `0110101`, n = 287) stops: some walk of the orbit fails to stop with a pair of digits to spare below the
top of the counter (`halts_only_if_orbit_stops`). This note is about that arithmetic statement: why the walks stop,
and what a proof that they always do would need. Nothing here is proved unless it says so.

## Why a walk stops

Read off the definition of the walk (`walkAux`, `lean/DeltaBound.lean`). Once a borrow is pending (after any pair
00 has been read, so in particular after any gap of three or more zeros), a walk treats the pairs as follows:

| pair (upper, lower) | mode O | mode Q |
|---|---|---|
| 00 | skipped, borrow kept | skipped, borrow kept |
| 01, a lone 1 in the lower place | term, stays in O, borrow again | term, stays in Q, borrow again |
| 10, a lone 1 in the upper place | **stop** | term, goes to O, borrow again |

So a walk that crosses a stretch of lone ones (ones separated by gaps of at least 3 zeros) stops at the second
lone one in an upper place, at the latest, whatever its mode and borrow on entry. A block of ones (a run of two or
more) does not stop it: inside a block pairs 11 are skipped, and the walk leaves the block in either mode.

Every rebuild shifts the old digits of the counter down by j, which is odd (j = 2i + 1), so all lone ones change
place (upper and lower) at every rebuild, together. A stretch that holds at least two lone ones of each parity of
position therefore always holds two in an upper place, at every rebuild.

## The shape of the counter

From the top down, the counter is: the sentinel (the 2^n' of the last rebuild), then a stretch of lone ones with gaps
of (7j − 1)/2 zeros (the sentinels of earlier rebuilds; a walk of j digits leaves a gap of (7j − 1)/2 zeros under the
new sentinel), then one or two blocks of ones (made when the borrow of a later δ runs up through a gap), and a dense low
part. `py/wall_stats.py` measures it along the orbit from s4:

    python3 py/wall_stats.py 6000      # about 20 s

In 6,000 rebuilds (the counter grows to 450,018 digits) the stretch of lone ones above the highest block or dense
part never held fewer than 7 lone ones at even positions and 6 at odd ones (from rebuild 20 on; it grows to over
a thousand of each). Only 10 walks read past the highest block or dense part, and each stopped a few lone ones
above it: rebuilds 94, 135, 200, 245, 602, 935, 2018, 2046, 2079 and 3085, with walks of 361, 311, 193, 2481, 1729,
5015, 251, 79, 7237 and 19303 digits. These are the long walks of the 3.5-times chains on the status page.

## A proof plan

1. **Stop lemma (proved in Lean on 24 December, `lean/Wall.lean`; see the last section).** If the pairs above the point where a walk enters contain a
   gap of at least three zeros and then two lone ones in upper places before any block, the walk stops with a pair
   to spare. Pure list reasoning on the definition above.
2. **Invariant (the open part).** At every state of the orbit from s4, the stretch of lone ones above the highest
   block or dense part holds at least two lone ones of each parity. The top gains one lone one per rebuild (the
   new sentinel; the old one stays as a lone one). Lone ones above the highest obstacle are lost only when a walk or
   the borrow of δ reaches past that obstacle; a walk takes at most the ones it reads up to its second upper-place
   one, and a borrow turns one lone one and the gap under it into a new highest block. So the invariant fails only
   if long walks or high borrows come faster than one rebuild per lost lone one, which needs a bound on how often a
   δ can reach the highest block.
3. With 1 and 2, every walk of the orbit stops below the top, the orbit never stops, and `not_halts_of_orbit`
   (`lean/Orbit.lean`) gives that the machine never halts.

Step 2 is where the difficulty sits. The highest block is reached only by long walks, which read a block made from a
gap of an earlier long walk (factor 3.5 per generation), while the counter grows 2.5 digits per digit read. The
data say the balance holds by a wide margin (hundreds of lone ones spare after the first thousand rebuilds), but
the rate of long walks depends on the dense low part, which is where the map behaves like a random walk.

## Step 2 is not a growth-rate comparison (23 December 2026)

An attempt to prove step 2 ended with the opposite finding: no comparison of sizes can give it, and no invariant of
the counter's shape is preserved. Nothing in this section is proved; it says where the difficulty is and how large
the margin is.

**What decides the two parities.** A rebuild with j = 2i + 1 puts the new sentinel 7i + 4 digits above the old one.
So the new sentinel has the same parity of position as the one before when i is even (j = 1 mod 4) and the other
parity when i is odd (j = 3 mod 4). Call the two parities of position, counted from the start of the run, the two
classes; at every rebuild one class sits in upper places and the other in lower places, and they swap. A walk that
reaches the untouched sentinels (lone ones with at least 10 zeros on each side, so the borrow is pending) passes
every lower-place one, and stops at the second upper-place one at the latest. To reach the top it needs the class
in the upper place to have at most two members, the top sentinel included. So step 2 is this statement: the
untouched sentinels never all fall into one class, up to two. Whether they do is decided by the sequence of
i mod 2, and i is decided in the dense low part of the counter, where each rebuild computes (N >> j) − δ on digits
left behind by earlier subtractions.

**The sequence i mod 2 looks like coin flips.** `py/wall_margin.py 320500` (about 7 min) counts the runs of
consecutive rebuilds with i even along the orbit from s4:

| run length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| how many | 89,874 | 42,250 | 19,767 | 9,363 | 4,383 | 2,089 | 998 | 480 | 217 | 122 | 40 | 21 | 8 | 6 | 3 |

Each extra rebuild costs a factor of about 0.47, with no cut-off: the longest run so far is 14 and a longer run
of 320,500 rebuilds would show longer ones. Nothing in the map forbids a run of any length. The header does not
help either: in the first 8,000 rebuilds all eight combinations of old header, i mod 2 and new header occur, each
in 10% to 16% of the rebuilds.

**Why sizes do not settle it.** The sizes that could be compared grow at the same rate. A walk of j digits adds
3.5 j digits on top, and the block that a later borrow makes out of its gap is read by one walk about 3.5 times as
long; so the long walks and the counter both grow by 3.5 per generation and their ratio stays where it is (about
9%). How far a long walk goes past its block is a count of lower-place sentinels in a row, which is the coin
sequence again, not a size.

**Why no invariant of the shape can work.** An invariant has to be kept by every rebuild from every state that
satisfies it. The one of step 2 (both classes have at least three untouched members) is lost from a state where
the newest sentinels all fell into one class and a long walk removes the older ones, and nothing about the shape
excludes such a state: whether it is reached depends on the exact digits of the low part. The family also contains
states that halt (N = 5889, n = 13, status page), and the run from blank tape itself had one walk that read to the
top (the rebuild before s4). So a proof would have to follow the exact digits of an orbit whose low part mixes
like a Collatz-type map. That is the class of question the repository parks (`holdouts/parked.json`, key `r15`).

**The margin.** Untouched sentinels by class along the same run (the queue of the fast run: sentinels that no walk
and no borrow has reached):

| rebuild after s4 | digits of the down-counter | class 0 | class 1 |
|---|---|---|---|
| 1,000 | 80,387 | 294 | 261 |
| 4,000 | 321,507 | 1,096 | 1,183 |
| 16,000 | 1,332,432 | 5,105 | 5,137 |
| 64,000 | 5,940,932 | 21,271 | 21,382 |
| 256,000 | 27,596,087 | 88,176 | 87,502 |
| 320,500 | 41,132,242 | 68,314 | 68,014 |

From rebuild 20 on, the smaller class never held fewer than 9.3% of the number of rebuilds done (the low point is
rebuild 246, classes of 26 and 23, just after the walk of 2,481 digits). The drop between the last two rows is the
walk of 2,968,733 digits. In a coin model, the orbit stops only if some 68,000 sentinels in a row fall into one
class, a chance of about 2^−68,000 (10^−20,000) from here on, and smaller at every later rebuild. This is the
chance that the orbit of `nextS` stops, which is weaker than a halt: a halt also needs δ = (N >> j) + 1.

**The two relatives.** `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` and `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`
have the same obstacle in a simpler form (their walks stop at the first lone one in an even position, and the
parity of a new sentinel is again j mod 4 of a walk over the debris of earlier subtractions); their READMEs record
it. A port of a wall proof needs the wall proof first.

## The stop lemma in Lean (24 December 2026)

`lean/Wall.lean` proves step 1 in a stronger form, kernel only. The stretch need not be lone ones: any run of digit
pairs without a pair 11 will do. If the digit pairs (lower, upper) of the counter are some pairs, a pair 00, a stretch
with no pair 11 holding at least two pairs 01 (a 1 in the upper place), and at least two more pairs, the walk stops in
the stretch and `nextS` gives the next state (`nextS_ne_none_of_stretch`). With `halts_only_if_orbit_stops`:

> `halts_only_if_some_top_open`: if the machine halts from blank tape, some state of the orbit from s4 has at most one
> upper-place 1 in every top stretch of that form.

So the wall is now a Lean statement about the counter's top digits alone. `py/top_stretch.py 4000` (2 min) counts
the upper-place ones in the stretch above the last pair 11 (without the top two pairs): fewer than two only at states
0 to 5 after s4 (which the kernel run of `lean/OrbitRun.lean` covers), at least 10 from state 30 on, 31 at state 100,
and growing. What is still missing is step 2, the coin-flip question of the previous section.
