# After the collision: the end of the block (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

Exploratory scripts (7 December 2026); none of this is proved. Near width 6.45·10^10 the number that E-mode writes
fills the 40,722,649,898 zero words, and from then on each epoch's A-sends overflow: floor(aE/3^Z0) carries reach
the end as A-sends (1 at the first such epoch, 2 or 3 at the next, then doubling). The scripts study what the end
(the 3-word counter `pk 3 i`, a base-3 tail in words 1000/1001/1011, the row) does under bursts of carries, the
arriving pair `2 1` and visits.

Build `gcc -O2 -o epo epo.c` and `gcc -O2 -o carry carry.c` in this folder, then run the scripts from here.

* `epo.c`: one epoch at the end, exact (carries with the 1101 marks in front, optional arrival, N visits through
  zero words; the row abstracted). `real.py SEED TRIALS EPOCHS`, `real3.py`: realistic carry sequences
  floor(alpha·2^k), random start phase and arrivals: no halt in 78 runs of 8 to 14 epochs; the end settles in the
  3-word counter or in `1101 1011 0110 1101` followed by a base-3 counter. `clos.py`: closure of end fronts over one
  epoch; it finds halting fronts, all reached only through 3 carries with an arrival twice in a row, which the real
  carry counts do not give.
* `trans.py`, `tinf.py`: one carry at phase 7 (the full counter) runs a one-way transducer through the tail
  (E: 1001→1011 stop, 1000→1001 go C, 1011→1000 go C; C: 1000→1011 stop, 1001→1000 stop, 1011→1001 stay), checked on
  all 3,280 tails of up to 7 digits.
* `tripwalk.py`, `two.py`, `two2.py`, `depth.py`: visits reach the tail only in the counter's trips at phases 2 and 6
  (same effect): skip leading 1s; at `0 x` mark x; at `0 x*` write `1 x`; at a run of 2s carry through it both ways
  (`2 0 → 1 2` then the C-transducer, ..., `2^j x → 1 1 0 1^(j-3) x'` for j ≥ 3).
* `cm.py`: carries at phases 1, 2, 5, 8 also reach the tail; a carry at phase 7 over `0 x*` makes `2 y*`.
* `bfs.py`: free interleavings of carries and visits halt, so an invariant must use the schedule. `sched.py`,
  `nc.py`: from clean states (tail of <= 3 digits, one mark at most, right after a 0), a burst of carries then 400
  visits: 4,580 clean again, 2,008 keep a frozen `2 x*` pair with a second counter behind it.
* `scaled.py`: the whole epoch dynamics with the zero run cut short (uses `../py/epochproof.py`).

## The true row end (`rowend/`)

`epo.c` treats the row behind the end counter as endless. The real row is `(1001)^m` followed by one cell 1
(the word `1000`), and an epoch's visits (about 2/9 of its E-sends) are about as many as m, so whatever a burst
leaves in the tail reaches the row end within an epoch or two. Run these from `rowend/`.

* `send1.py`, `indep3.py`: for each of the 9 standard phases, both send types and every tail of plain digits with at
  most one mark (right after a leading `1^a 0`), every single send returns in state B, takes no zero word and
  turns the counter into the same next phase whatever the tail is (all 1,216 tails of up to 5 digits).
* `rle.c` (`gcc -O2 -o rle rle.c`; `./rle SEED EPOCHS N0 RHO FRONT`): exact sends on a run-length tape (runs of
  1001 / 0111 / 0110 / 1101 skipped by `F:1001→0111` right, `C:0111→1001` left, `E:0110→1101` right,
  `B:1101→0110` left) with the true blank end; epoch k has floor(alpha·2^k) carries and N0·2^k E-sends, and the row
  starts with RHO·2·N0/9 words. In 16 runs (seeds 2 to 9, RHO 0.5 and 1, 13 epochs, both end shapes) nothing halts
  and the tape settles to: end counter, `1^R`, `2`, four words over `0111 / 0011 / 0001`, then zero words `0110`.
  R stops growing; the four words cycle under the visits and the zero words grow (2 per 81 visits).
  With `FLAT=3000` (random 1..3000 carries and a fixed N0 sends every epoch, far harsher than the real schedule):
  5,000 epochs, 8.1·10^10 steps, no halt, with further nested counters forming in the tail.
* `burst3.py`: c carries into the full counter with a tail of 1s, then E-sends: for every 7th c up to 3,000 the
  tail is clean again within 62 sends except for at most one walking defect `2 0`, which moves one word per visit.
* `far2.py`, `arrive2.py`: the far shape under visits, and one walking defect arriving at it: it settles back to the
  same shape (in 81 of 729 cases with one of the four words fewer).
* The far shape uses the window's t-digit words (`0011 / 0001 / 0111`) and the block's zero word, like the odometer
  section of the main README, but it has no slot I, so it is not a literal copy of the window.

## The far end's shapes (`farend/`, 9 December 2026)

The far counter (`../lean/Far.lean`, `../lean/FarArr.lean`) is not the only thing that lives at the far end. `farc.c`
runs it exactly (trips, and an arrival of the walking defect every MINTRIPS..MAXTRIPS trips) and `census.py` sorts
what it finds just before each arrival. 40 runs x 1,000 arrivals and 100 runs x 300 arrivals, 30,000 to 90,000 trips
apart (the real gap is astronomically larger), give no bad return and only four shapes:

| shape | words | share | what a trip does |
|---|---|---|---|
| plain | `1011 t^k 0110^Z ...` | 70% | block +2, overflows are E-sends into what follows |
| hole | `1011 t^k 0110 t 0110^Z` | < 0.1% | the extra digit behind the zero word counts the overflows (`hole`) |
| up-counter | `1011 t^k 1011 U 0110^Z` | < 0.1% | U (Block-coded) gains 6 per overflow and is never cleared |
| x4 gadget | `1011 t 0110 1101 1011 0110^Z [E2]` | 30% | each overflow is four E-sends into what follows (`x4`) |

(t = a block digit `0011 / 0001 / 0111`; E2 = a second end counter with its row, which forms behind the gadget when a
travelling `2 1` of the Block number there reaches the blank.) Transitions at arrivals: plain → plain (k may change);
plain → hole (rare, the blocks `1 1 1 x`); hole → up-counter; up-counter → up-counter or gadget; the gadget shape
always comes back (k = 1, digit 0; proved, `garr4x<i>`), so it is absorbing.

* **Zero words are never short** for arrivals at the plain shape: even with only 3,000 trips between arrivals the
  plain shape had at least 85 zero words at each arrival, and `garr<i>` needs at most 4. So the margin question is
  settled for the plain shape; the hole and gadget shapes need no zero words at all (`harr<i>`, `garr4x<i>`).
* **The up-counter shape can halt.** An E-send into `1011 U` adds 6 to U if its lowest Block digit is 0 (back in C),
  halts if it is 1, and adds 10 (turning `1011` into `1000`) if it is 2 (`upcounter.py`; Lean: `s3halt<k>`, a trip
  into `1011 2^k 1011 0010` halts). The shape is born with U = 12 and gains 6 per overflow, so U ≡ 0 (mod 3) is kept
  by trips, and all 9,720 arrivals tried at this shape with U ≡ 0 (mod 3) (k = 1..4, all blocks, U < 3^5) keep both
  trips in C. So the machine does not halt there in any run so far, but this is the first place after the collision
  where a halting configuration is one digit away.
* **The up-counter is a new collision in waiting.** U is never cleaned, so it grows by one Block digit every time the
  number of overflows triples. If the shape were kept for long enough, U would fill the zero words behind it and
  overflow into whatever lies beyond: the same event as the collision itself, one level further out. In the census
  an arrival leaves the shape for the gadget about half the time, so this needs very many arrivals in a row that
  keep it; nothing rules that out.

Lean: `../lean/FarGad.lean` (generated by `../py/far_gadgets.py`): arrivals at the plain shape with any tape behind the
c ≤ 4 zero words (`garr0` … `garr120`, that tape only gets w ≤ 5 E-sends), at the shape with a hole (`harr0` …
`harr116`, w ≤ 11), at the gadget shape (`garr4x0..2`), `x4`, `hole`, `hole_trip`, `x4_trip`, and `s3halt1..4`.

### The up-counter shape, closer (9 December 2026, later)

* `upsym.py`: arrivals at `1011 ds 1011 U` for **every** U ≡ 0 (mod 3) (k = 1..4), U's digits read one at a time
  as the head needs them: no halt in 121,955 finished cases; the 83,538 branches still open at 9 digits are runs
  of 2s, which a carry crosses uniformly (the outcome only lengthens the run). Every outcome that keeps an inner
  `1011` has U's lowest digit 0 after it, so **arrivals keep U ≡ 0 (mod 3)**, as trips do. The other outcomes are
  variants of the x4 gadget (`t^k 1101 1011`, `t^k 0000 1101 1011`, `1000 1101 1011`).
* The far-end-only model (`farc.c`) assumes every trip comes back in C. From some up-counter outcomes (for
  example `1000 0101 1011` after an arrival at `1011 2 1011 U`) a trip comes back in **B** instead, so the far end
  alone is not closed. `rle_far.c` runs the whole end of the tape (3-word counter, row, planted far end) with
  carries, arrivals of the pair and E-sends per epoch as in `rowend/rle.c`: from 300 random up-counter starts
  (k = 1..4, U ≡ 0 (mod 3) with up to 7 digits, 400 zero words), 10 epochs each, no halt; the far end ends as an
  x4 gadget (with k = 0, 1 or 2) in most runs and as an up-counter in a few.
* So the shape automaton needs B-returning trips at the far end as a fifth kind of event; in these runs the level
  above absorbs them.
