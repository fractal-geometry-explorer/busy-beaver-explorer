# Two-sided price for 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE (thread "Prove the binary-doubler lead with a Long49 price", 15 Dec)

Scripts here run from a copy of py/roundmodel (model.py, kw.txt).

## Halting reduces to the end
- P(110 w) halts only on 0110 (fragment [0110]) or on the end transient 011 (symend). P on a bare end 01, 001, 0111,
  on [0] o and on [01] D does not halt.
- A port entering a pure-digit block stops within its first 3 digits (P(0..), P(1 1..), P(1 0 ..) all stop; it only
  continues through D, o, "1 o"). pin.py: 1.96M port calls in 1,500 rounds, none on a fragment or end word.
- Interior [0110] is local; the k-gram saturation (sat.py) only fails at the end. So: halt only if the right-end
  block B (pure digits before 01) gets too short.

## B is rewritten every round
rend.py: B's ~30 digits change completely from one round to the next (rounds 300-330), so the flux of V calls into B
is huge (about 2^|B| per round); ports nibble B's low end, carries extend its top.

## Conservation (qb.py, qb_1400.txt)
Between rounds (from round 100 on) the word has no fragment except the end word (01 in 1,292 of 1,294 rounds).
Let H = #D - #digits over the part left of B. Then |B| - H is in {3,4,5,6} at every round 100..1393
(counts 425, 566, 287, 16), and H grows: window minima 2, 18, 31, 53, 71, 76, 80, 99, 108 (per 150 rounds).
pr.py: a Long49 price (D halves, digit 2a+c) stays between about 100 and 400 over 400 rounds.

## Target
Prove (F1) |B| >= H + 3 (or a weighted form: a price that one round keeps in a band) and (F2) H >= 0. Then |B| >= 3
and the end transient never meets a port. F1 is the "room" condition of Long49 (a <= 4*2^(h+1)) read as a lower
bound; F2 needs the growth of the frozen prefix (D's accumulate on the left).

## The Long49 price is "value": every call adds exactly 7 (15 Dec, later)
Price p (right to left): end 01 -> 3, digit b -> 2a + 4 + 7b, D -> a/2, o -> a. One V call at weight w
(w = 2^(#digits - #D to its left)) adds exactly 7w, whatever it meets: V(0X)=1X adds 7w; V(1X)=0V(X) adds -7w+2*7w;
V(DX)=DV(V(X)) adds 2*7(w/2); V(oX)=oV(X); V(01|end)=0 01 adds w(2*3+4-3)=7w. So all gear laws are price-neutral
up to +7w per call, and only port laws change p otherwise (e.g. P(1 1 X) = o D V^2 X: before 4a+33, after a/2+7).
These are Long49.v's constants (u0 = 3, digit 4 + bump 7).

pw.py / pw.txt (rounds 100..1393, fragment-free rounds): log2(p/7) is in [3.916, 6.591]; it is Phi = |B| - H
plus a fraction (Phi=3: 3.92..4.14, 4: 4.11..5.04, 5: 5.05..6.02, 6: 6.03..6.59).
Feedback (next minus current log2(p/7), by current level): 3.75-4: mean +0.52, min -0.047; 4-4.25: +0.31, min -0.22;
4.25-4.5: 0.00, min -0.43; 4.75-5: -0.30; 5.5: -0.90; 6.5: -1.86. Low price -> the round raises it.
Target lemma: p >= 7*2^3.8 (about 97) is kept by every round. Needs: ports reaching B are paid for by V flux.
Port mechanics: a port walks right digit by digit; at a 0 it stalls as [0] o and needs 2 more V calls
(V([0] o X) = [01] D X, V([01] D X) = 0 P(V(X))); through "1 o" it passes; at 1 1 / 1 D / 1 0 it stops.

## Flux into B, and which ports reach it (flux.py, rounds 200-259)
- No exact fragment prices make the V laws on [0], [01], [0110] all neutral (V([0] 1 X) = [0110] X forces
  [0] -> a/4 - 39/4, V([0] 0 X) = 1 [0] X forces [0] -> a/4 - 3), so fragments hold pending calls; only
  fragment-free (between-round) words are priced.
- The V flux F into B per round satisfies log2 F ~ |B| (within about -1.6..+2.7): B is overflowed about once per
  round, which is how it grows by 1 (V(01|end) = 0 01).
- Ports reach B in about 40% of rounds (1 to 6 of them, each eating up to 3 digits from B's low end); in the other
  rounds log2(p/7) rises by about 0.9 (one overflow). Typical cycle: 4.1 -> 5.07 (-> 5.6) -> ports eat -> 4.1..4.3.
  Ports also reach B in low rounds (r 210, 211 start at 4.14 and 3.99 with 4 ports each), but there the same
  round's flux nearly pays for them (net -0.16, -0.03).
Next: tie "a port reaches B" to "B just overflowed / top digits", i.e. find which middle structure sends a port
to B, and show the port count per round is at most the overflow gain when p is low.

## Where the ports that reach B come from (origin.py, rounds 150-399)
221 ports reached B's first digit: 106 restarted by V([01] D X) = 0 P(V(X)) (a stalled port just left of B),
98 passing a doubler (P(D X)), 15 passing o, 2 passing "1 o". So every port at B crossed the stretch between
the last middle stopper and B (only D, o, "1 o" there), and most were restarts of a port stalled at that stopper,
each restart paid for by 2 calls absorbed. The open step is a second counter: the stalled ports at the middle's
last stopper and how often they restart per round, against the flux into B (about 2^|B| per round).
Status 15 Dec 01:45: no closure argument yet; this is the remaining research step.
