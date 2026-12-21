## The zone front (9 December 2026)

Lead item 15 of 9 December asked for a potential on the boundary between the irregular zone and the periodic block,
instead of a renormalization. Result: no potential that looks at a bounded stretch of bits at the boundary can work, and
the boundary behaves like a chaotic travelling wave whose speed (0.84 bits a lap, against 2 bits a lap of word growth)
is a statistical property of the zone. Nothing here is proved in Lean; the statements about the window abstraction are
exact finite computations, the rest are measurements. Programs: `c/window.c`, `c/frontrun.c`, `c/damage.c`.

**The front.** Write the block aligned with the end of the word (the word ends `... 0110 0110`, 4-periodic from the
end). The front F is the largest index, over all laps so far, of a bit that differs from that block. A halt needs the
pass to leave the block out of step, so it needs the front within a few bits of the end.

**In the frame of the block, a pass flips the bits it crosses in copy mode.** Let v be the word XORed with the aligned
block. In step with the block the pass runs the cycle X P X X (P on the bits at distance 3 mod 4 from the end), and
every bit crossed in X or P is inverted, as the block itself is inverted each lap. So the new deviation word is
v' = v XOR c, where c marks the bits crossed in Y or Q. The zone grows exactly where a copy-mode state gets past the
front; on clean block a stray state is back in step within 9 bits (checked for all 4 states and 4 phases), and on the real orbit the front never moves more than 6.

**What the front does on the real orbit** (`c/frontrun.c`, 10^6 laps from `001`, 13 minutes):

- The front moves by 0, 2, 4 or 6 bits a lap, never more: 0 in 822,516 laps, 2 in 17,787, 4 in 77,547, 6 in 82,131,
  a mean of 0.839 a lap. F/n settles at 0.419 to 0.426 from lap 30,000 on (0.4193 at lap 10^6).
- The largest catch-up, the maximum over all windows of laps of (front advance minus 2 per lap), is 94 bits (over
  59 laps, found by lap 262,144) in 10^6 laps, while the gap between the front and the end grows by 1.16 bits a lap
  (1,161,438 bits at lap 10^6).
- Catch-up excursions (heights of the walk sum(a - 2) above its running minimum) have a tail that falls by about half
  every 6 to 8 bits: 28,074 of height 2, 1,094 of height 18, 87 of height 34, 9 of height 50, one each of 70 to 94.

**No window potential exists.** The window abstraction keeps only the K bits that end at the front and its phase mod
4, treats the block after the front as clean, and lets an adversary choose the state that enters the window's first bit
each lap. Every lap of the real model is a lap of this abstraction, so a potential on window states with "advance +
change of potential <= 2" would prove the front never catches the end. `window exact K` computes the largest mean
advance per lap over all input sequences by value iteration on all 4·2^K window states: it is 6 bits a lap for every
K from 1 to 16 (6.01 after 256 laps for K = 16). So the adversary can drive the front at the maximum speed for ever,
and no potential of this kind exists for windows of up to 16 bits. A greedy adversary with three laps of lookahead
still gets 5.8 bits a lap at K = 64.

**The front is a travelling wave that forgets its input.** With K = 256 and the window first heated by 20,000 laps,
the input stops mattering: constant input X gives 0.830 bits a lap, uniform random input 0.831, constant P 0.833,
constant Q 0.829 (10^6 laps each), and the greedy adversary only 0.78. The real orbit (input X at the left end of the
whole word) runs at 0.84. So the ratio 0.42 is the speed of a self-sustaining wave set by the last few hundred bits of
the zone, not by anything deeper. The automaton is synchronizing (the shortest synchronizing words have 6 bits; 14 of
the 256 words of 8 bits synchronize all four states), which is why a hot window shields the front from the input.

**But the zone is chaotic.** Flip one bit at depth J behind the front at lap 20,000 or 50,000 and run both words on
(`c/damage.c`): the bits differ only to the right of the flip, but the difference reaches the front within 8 laps for
J = 100, 128 laps for J = 1,000, and 1,024 laps for J = 10,000, so it moves right at about 10 bits a lap, five times
faster than the word grows. After that the two fronts differ by hundreds of bits (34,099 against 32,991 after 20,000
laps for J = 1,000) while both keep the speed 0.84. So the front depends on the whole zone, and the 0.84 is an average
over a chaotic process.

**What this means for a proof.** A sound bound on the front has to control the stream of states that the zone sends
to the front, and the zone propagates perturbations to the front faster than the front moves. Every abstraction that
keeps a bounded stretch at the boundary hands that stream to an adversary that wins (exactly for K <= 16). What
remains is a statement of the same kind as the Collatz-like orbit questions: the wave's speed, 0.84, is far below 2,
and the largest catch-up seen in 10^6 laps is 94 bits against a margin of over a million, so the machine almost surely
does not halt, but nothing finite-state forces it. The board class S (structural) should probably read as an orbit
question with a large margin, like the counter machines whose halting needs a rare arithmetic coincidence.

Checks: `gcc -O2 -o window c/window.c && ./window exact 12 512` (5 s), `./window input 256 1000000 1 0 0 0`,
`./window greedy 64 3 5000 20000`; `gcc -O3 -o frontrun c/frontrun.c && ./frontrun 100000` (8 s);
`gcc -O2 -o damage c/damage.c && ./damage 20000 20000 1000`.
