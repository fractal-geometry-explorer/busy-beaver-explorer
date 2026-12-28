# `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` as a counter that is complemented on every lap

Thread "Write rule tables for four unproved machines", 24 December 2026. This note reads the whole tape of the
blank-tape run in the words of the certified sweep transducers (`TRANSDUCERS.md`, `lean/Transducers.lean`) and
follows the run far past the old step record. **Nothing here decides the machine.** Each part says what it rests on.

## 1. The frame (rests on: Lean sweep rules; the reading itself is a definition)

The machine bounces between the two ends of the tape. A rightward sweep runs mostly in the two certified rewrites
`D> 01 -> 11 D>` and `D> 11 -> 10 D>`, a leftward sweep is F running home over an unchanged tape. A halt needs D
to read `0 0`, that is, an aligned pair `00` under the D sweep.

At each right-end turn (state B on the blank cell right of the tape, tape ending `... 0 1`), number the cells from
the right: cell 0 is `1`, cell 1 is `0`, cell `2j` holds the bit `v_j` and cell `2j+1` holds a constant `1`.
The tape is then the bit string `V = ... v_3 v_2 v_1` (written with the right end last). Pair letters used below
(bit, constant): `1` = cells `11`, `0` = `01`, and inside a sweep `x` = `10`, `y` = `00`.

## 2. The lap map (rests on: exact comparison with the raw run, 23,762 laps, 0 mismatches)

One lap (right turn to right turn) acts on the bit string as

    V' = not Inc(V)

where `Inc` scans from the right end: skip 1s up to the first 0, at position j; toggle `v_{j+1}`; if that bit was 1
(now 0) stop; if it was 0 (now 1) go on and look for the next 0 beyond it. All bits are then complemented. So
information only moves from the right end leftwards, and the right end is a carry chain, not an irregular region.

In the coordinates `s = v` on even laps and `s = not v` on odd laps the laps alternate between two operations:

- op A: scan from the right; `1` skip; `0,1 -> 0,0` stop; `0,0 -> 0,1` continue;
- op B: `0` skip; `1,0 -> 1,1` stop; `1,1 -> 1,0` continue.

Check: `py/lapmap.py` compares the map with every pair of consecutive right-end visits between visit 2,000 and
25,768 (the first 3.0e9 steps) on a 43-bit window; all 23,762 laps whose carry stays inside the window agree,
deepest carry 40 bits.

**Proved in Lean** (`lean/Lap.lean`, kernel only, for every bit string and every tape outside the window):
`d_sweep` (D turns each pair (v, 1) into (1, not v)), `right_turn`, `b_sweep` (the way back is `inc`, then F
runs home, `f_sweep`) and `lap`: from D entering a window of pairs that ends the tape to F leaving it on the
left, the bits read from the right end go from `W = not V` to `inc W`, as long as the carry stops in the window.

## 3. Two boundary regimes (rests on: exact simulation of the first cycle; later cycles see section 5)

Reading letters from the right end towards the left, with T a slowly changing word of about 160 to 220 letters at
the right end (the counter proper):

- **Regime 1.** Even laps `T (011)^n 010 (01)^K 0`, odd laps `T (100)^n 10 (1x)^K 1`. Every two laps n grows by 1
  and K stays fixed: this is the known "one 6-cell block every two round trips" in front of the fixed block
  (K = 77 in the first cycle, when the middle also carries one defect, `(011)^22 0 (011)^n`).
- **Ripple.** When a carry of op A leaves T into the pristine middle `(100)^n` it does not stop: it runs through
  the whole middle to the left boundary.
- **Regime 2.** After a ripple: even laps `T ... (001)^n (10)^K`, odd laps `... (110)^n 010 (x1)^K`. Every two laps
  n falls by 1 and K grows by 3, until the middle is used up; then regime 1 starts again with the larger K.
  A ripple that arrives while regime 2 is still running freezes what is left of the middle as one long run inside T,
  behind a defect, and restarts regime 1.

Measured from blank tape with the exact accelerated simulator `c/lapmacro.cpp` (the tape is a list of runs of
12-cell blocks, a macro step on a window of two blocks is memoized, a repeated step is applied to a whole run):

| event | lap | step |
|---|---|---|
| first ripple (end of regime 1) | 917,502 | about 3.7886e12 |
| middle used up (end of regime 2), K = 1,376,071 | about 1,834,900 | about 1.894e13 |

No halt up to step 18,938,778,072,691 (lap 1,834,901); this is an exact simulation. The simulator reproduces the
lap times of the plain run and takes 6 seconds for the first 917,000 laps.

## 4. A model for the long stretches (rests on: the lap map; checked against the exact simulator)

Between events only T changes, by the lap map, and n and K follow the laws above. `c/lapmodel.cpp` applies the
alternating ops A and B to T followed by a pristine middle, memoized on the carry state and the remaining prefix in
the manner of hashlife, with 256-bit lap counters; it reports the lap at which a carry leaves T (a ripple).
It gives lap 916,495 after right-end visit 1,000 for the first ripple, which is the simulator's 917,502.

`py/lap_epochs.py` and `py/lap_epochs2.py` chain the two: find the next event with the model, jump to about
21 laps before it with the regime law, build the real tape there, and replay the event with the exact simulator
for 90 to 400 laps, looking for a halt and checking that the tape after the event parses and obeys the regime law
on consecutive laps. For the replay the long run counts are cut down to 6000 + (count mod 12); the event happens
at the right end and at the boundaries, so the replay does not depend on the length of a pristine run, but this
is an argument, not a checked proof.

## 5. Event log (rests on: model for the stretches, exact replay at each event, shrunk runs; **not** Lean)

| cycle | regime 1 ends with a ripple after (laps) | middle n at the ripple | regime 2 | K afterwards |
|---|---|---|---|---|
| 1 | 917,502 | 458,689 | used up | 1,376,071 |
| 2 | 248,006,549,430,397 | 124,003,274,715,197 | used up | 372,009,825,521,696 |
| 3 | 69,312,898,496,931,415 | 34,656,449,248,465,828 | used up | 104,341,357,570,919,217 |
| 4 | 2,681,327,970,017,145 | 1,340,663,985,008,700 | used up | 108,363,349,525,945,354 |
| 5 | 10,894,922,018,457,177 | 5,447,461,009,228,717 | ripple after 2,643,630,142,482,354 laps, a run `(011)^4.126e15` frozen in T | 112,328,794,739,669,016 |
| 5, continued | 36,625,037,981,675,941,760 | 18,312,518,990,837,970,986 | (regime 1 restarts at once) | same |
| 5, continued | 297,295,092,644,712,729,884 | 166,960,065,313,194,335,988 | | same |

No halt at any replayed event. The total is about 3.3e20 laps; a lap costs about 4 times the tape length in steps,
so this is of the order of 1e41 steps. The search for the next event stopped: the model reached about 1.8e21 further
laps with 12 million memo entries and no event, and ran out of memory. The lengths are irregular (2.5e14, 6.9e16,
2.7e15, 1.1e16, ...): they are the time for a carry to cross T, which behaves like a counter with about 50 to 70
effective bits whose content is reshuffled at every event.

## 6. What this does and does not say about halting

- A halt is `D> 0 0`, in letters a `y` met by the D sweep outside its usual place. In regimes 1 and 2 this does
  not occur; it can only happen at an event (ripple, exhaustion) or inside T.
- It is not excluded by the shape alone: of 3,000 random tapes of the regime-1 shape with random T, 309 halted
  within 2e6 steps (plain simulation of synthetic tapes; the script is not kept). So a proof of non-halting needs an invariant of T,
  and a halt, if there is one, would come from a particular content of T at an event.
- Not done: Lean for regime 2 and for the changes of regime (section 7); an invariant of T (which words can occur after an event); a theory of the
  two interleaved parses (op A and op B) that would let the model skip a whole carry crossing.

## 7. What Lean proves about the whole tape, and the second sweep mode (added 24 December 2026, evening)

`lean/Rules.lean` (written by `py/gen_rules.py`), `lean/Regime.lean` and `lean/Mode.lean`, all kernel only.

- **Regime 1** (`regime1`). With the left part `AL k n` = blank, `10`, `(1110)^(k+1)`, `11110111`, `(010111)^n`, `0`
  and any window of pairs after it: two laps later the left part is `AL k (n+1)` and the window bits have been
  complemented and incremented twice. For all k and n, as long as neither carry leaves the window. So the fixed
  block stays and the middle grows by one block per two laps: the regime-1 law of section 3 is a theorem.
- **The two kinds of left turn** (`turnEven`, `turnOdd`). After an even left turn whose window starts with a 1 the
  block takes that bit and D comes back in step with the pairs. After an odd left turn D comes back one cell
  early and reads pairs (1, bit): a **second mode**.
- **The second mode** (`m_sweep`, `resync`). It complements each bit in place, without moving the frame, and ends
  at the first 0 that follows a 0 (or comes first): there D falls into step in 21 steps and the rest of the sweep
  is the complementing sweep of section 2. The stretch it went through is left in the other frame; this is what
  the fixed block and the "x" letters of section 3 are.
- **A halting criterion** (`odd_halts`). If the second mode reaches the right end of the tape, D reads two blank
  cells and the machine halts. So: at an odd left turn with the block `(0111)^(k+1) 0` and a window of pairs up to
  the right end, the machine halts when the window bits do not start with 0 and contain no two 0s in a row.
  A brute-force run of all 8,190 windows of up to 12 bits agrees and shows the converse on those windows (all the
  others do not halt in that sweep). This is the first exact description of how this machine can halt. On the
  blank-tape run the odd windows of regime 1 start with 0; in regime 2 the tape right of the block is not one
  window (part of it is in the other frame), so the criterion does not apply as it stands.
- **Two laps for any window that starts with 0** (`two_laps`): odd lap, F back over four cells, even lap; the
  block is unchanged and the window is `1 0 1 0` followed by the old bits, complemented and incremented twice.

## 8. Regime 2 and the way into it (added 24 December 2026, night)

`lean/Regime2.lean` and seven more rules in `lean/Rules.lean`, kernel only.

- **Regime 2 is a cycle of four laps** (`regime2`). Let `PL j n` be the left part blank, `101110111`,
  `(0111)^j`, `01101110`, `(101111101111)^n`, `1011`, with a window of pairs (bit, 1) after it up to the right end.
  Four laps later the left part is `PL (j + 6) n` for one copy less of the middle, and the window has gone through
  four laps of section 2 (complement, then increment, four times). For all j and n and every window in which no
  carry leaves the window. So in regime 2 the block gains six copies of `0111` and the middle loses twelve cells
  every four laps: the regime-2 law of section 3 is a theorem. In all four laps D crosses the middle in the plain
  pair mode; only the six cells behind the block are irregular, and the four left turns (`turnR2a` ... `turnR2d`)
  put them back in order.
- **From regime 1 into regime 2** (`enterR2a`, `enterR2b`, `enterR2c`). In regime 1, when the way back reaches
  the type-A left end two cells early (`AL k (n+1)`, then `1 0`, then B), three left turns
  lead onto the tape that `turnR2a` ends on: the four-lap cycle has begun. The third rule needs the window to come
  back starting `1 1 1`.
- **Other carries stay in regime 1** (symbolic runs for all k and n, six laps each, not in Lean): a carry that is
  spent exactly at the boundary (type A or B), or pending at a type-B left end, leaves the block fixed and the
  middle growing by one unit per two laps, with the middle unit in another phase (`111101`/`101011`,
  `111010`/`101111` or `101110`/`111011`).

Not proved: the end of regime 2 (the middle used up; the next laps touch the window, so the outcome depends on
the window bits), and a carry that leaves the window during regime 2 (the ripple). Lean now covers every lap of
both regimes in which no carry leaves the window, and one way from regime 1 into regime 2 (not yet matched
against the events of section 5).

## 9. One lap is a 3-state transducer, and why a carry crossing cannot be skipped this way (added 26 December 2026)

Read from the right end, the lap `V' = not Inc(V)` of section 2 is an invertible transducer with three states
(`py/lap_automaton.py` compares it with the lap map on all 131,070 windows of 1 to 16 bits):

    f: flip the bit, then g after a 0, f after a 1        (start)
    g: keep the bit, then f after a 0, k after a 1
    k: flip the bit, stay in k                            (no carry: complement only)

The carry stays in the window exactly when the transducer ends in k. In the language of self-similar groups,
f = σ(g, f), g = (f, k), k = σ(k, k). The two laps of a cycle are f², and f² keeps the rightmost bit.

The time to the next event (a carry leaving T) can be computed by recursion on the bits of T. The orbit of the first
bit under the current element has length 1 or 2, and the element acting on the remaining bits is the product of the
sections along that orbit. An event at a later bit becomes a comparison of sections of pairs of elements. This gives
the exact event time: it matched brute force on 300 random windows of up to 18 bits. But the elements grow. At 30
bits the recursion already carries 169 pairs of elements whose words have length about 230 (minimal automata of
thousands of states), and the cost grows exponentially. So the group of this transducer is not contracting in any
useful way, and this route does not skip a carry crossing. The memoized model of section 4 stays the best tool. The
crossing times of section 5 (10^14 to 10^20 laps for a T of about 200 bits) fit this: the carry behaves like a counter
with no closed form.

## Reproduce

    W=/tmp/lap; mkdir -p $W; D=holdouts/1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF
    gcc -O2 -o $W/extremes $D/c/extremes.c
    g++ -O2 -std=c++17 -o $W/lapmacro $D/c/lapmacro.cpp; g++ -O2 -std=c++17 -o $W/lapmodel $D/c/lapmodel.cpp
    $W/extremes 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF 3.0e9 R 0 30000 x > $W/m2R.txt     # 30 s
    LAP_WORK=$W python3 $D/py/lapmap.py                                    # tot 23762 bad 0 maxdepth 40
    LMAX=1834905 LFROM=1834900 LCNT=2 $W/lapmacro 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF 12 1e18 | tail -3
    # event chain: save an "L lap" line of the run above as $W/start2.txt (second line), then
    python3 $D/py/lap_automaton.py 16                                      # the lap as a 3-state transducer
    LAP_WORK=$W python3 $D/py/lap_epochs.py 4; LAP_WORK=$W python3 $D/py/lap_epochs2.py init 3

## 10. The long run, proved (added 27 December 2026)

`lean/LongRun.lean` is a program for the blank-tape run with a proof that every step count and every tape is that of the machine (`check_spec`), and
`lean/LongBound.lean` evaluates it: **no halt in the first 10⁴¹ steps** (compiled code). It does what sections 4 and 5 did by model, without their two
assumptions: the regime laws are checked symbolically each time they are used, and the changes of regime are run on the real tape instead of a
shortened one. The laps and lengths of the first four cycles in the table of section 5 come out the same.

How it goes: two, four or eight laps on the left part are compared, a family of tapes with run lengths a + b·i + c·j is read off and checked for all i and j; the
number of laps before the carry leaves the window comes from `WindowLaps.lean`, which is the idea of `c/lapmodel.cpp` (remember, for every prefix of the
window, how long its carry stays inside), here with a proof. When a jump is not possible the lap is run through, and the window is made longer to take in what
the event left behind.
