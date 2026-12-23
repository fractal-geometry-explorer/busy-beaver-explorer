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

1. **Stop lemma (provable now, in Lean on `walkAux`).** If the pairs above the point where a walk enters contain a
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
