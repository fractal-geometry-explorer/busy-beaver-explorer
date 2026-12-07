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
