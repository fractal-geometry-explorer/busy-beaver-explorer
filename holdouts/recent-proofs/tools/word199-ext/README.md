# Extending Word199 (busycoq PRs 132-135) to the open clock-and-word machines

8 December 2026. Follows the notes on busycoq PRs 132 to 137 (sections 1 and 6 of `upstream-prs-132-137-dec08.md` in the project notes). Scripts are in this folder
(raw phase words and run outputs in the project's shared folder `word199-ext/`); all of them drive the exact accelerated simulator `clock.py` of
`holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/` (trusted, cross-checked against `tmrun`).

## Short answer

- The Word199 invariant shape (regular language AND tail value < C * base^clock) cannot be reused as it is, and
  neither can its reversed form (value >= c * base^clock): in our machines the clock is the *position of a pass*
  over the word, not a quantity that dominates it. The reversed inequality fails exactly at every phase end, by
  definition of a phase end. (Test 3 below shows that the position cannot be read off the word either, so the clock
  cannot simply be dropped.)
- What does carry over is Havrilla's *era = one left-to-right pass of a transducer with one counter*. On three of
  our machines a whole **phase** is such a pass (test 1): at tick k the word changes only in a short window that
  moves right at a steady rate and reaches the end of the word when the phase ends. So the phase-level template
  suggested in section 6 of the upstream note is confirmed by measurement for
  `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`, `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` and
  `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`.
- The hard part is the phase end. It is not a digit-by-digit recoding (test 2). The failed last tick runs a
  second, partial pass before the block dissolves, so the phase map is (pass) then (partial pass) then (prepend
  about L cells). Whether that composition keeps a regular language closed is the open question. If it acts like an
  affine map on the number written in the word, it may be Collatz-like and have no regular invariant.
- Adding a numeric bound to ARMC or the closed-set tools is **not recommended**. The obstruction is the coupling
  between tick number and pass position, which a linear bound does not express, and generic ARMC already failed
  0/496 and 0/76 (notes of 5 and 7 December). The automation that fits is regular model checking on the
  *phase map* once it has been extracted as a transducer (section 4).
- No machine was decided in this thread. The best candidate for a full phase-level proof is
  `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` (cleanest pass, phase ends of one shape, shift always L+5 from step
  1.2e7 on).

## 1. Why Word199 works, structurally

Era = one tick of PR 132's clock: the 2^k trips of a tick are folded into one pass of the head through the list,
with repeated trips turned into a binary addition into the unread part (`evalW1`). The clock never resets, because
what our page called a phase end is just one more tile of the era map; the next "phase" starts with a large block (10, then 52, upstream note section 6).
The numeric bound `gp_u < 48*64*4^mv` is there to keep every era inside the domain of the 54 tiles: it says the
additions never carry past the region that the tiles describe.

So the template has two ingredients: (a) a pass structure (sequential transducer, one counter) and (b) a reason
the pass never meets an untiled situation. In Word199, (b) is a growth race won by the clock. Our machines lose
that race (the word caps the clock), so (b) has to come from somewhere else.

## 2. Tests

### Test 1: is a phase one pass? (`passtest.py MACHINE LOG10`)

For consecutive visits inside a phase (tick k to k+1), the cells of W that change form a window [lo, hi] (the
front gadget aside). Phases with |W| >= 200:

| machine | window start per tick | window width (median, max) | reading |
|---|---|---|---|
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 1 -> about |W| - 20, monotone from step 2e15 on, 5.8 to 9.2 cells per tick | 4, up to 160 | **one left-to-right pass per phase** |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 1 -> 0.85 |W|, 5.6 to 8.1 cells per tick | 4, up to 50 | one pass per phase |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 1 -> 0.6 to 0.98 |W|, 4 to 19 cells per tick | 4, up to 192 | one pass per phase (some phases end early, at 0.6 |W|) |
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | almost all phases are a single tick that prepends 4 cells (agreement 0.94 to 0.997) | | **counter with rare overflows**: big phases at 5.8e8 (L = 161) and 2.0e22 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | window near the end of the word, moving left | 8, up to 169 | short phases (1 to 17 ticks), most phase ends append 7 cells (agreement 0.98 to 0.995) |
| PR 132's `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` (for comparison) | near the end of the word | 1 to 3 | not a front-to-end pass; Havrilla's era is a different cut |

The per-tick changes on the first machine (`diffs.py`, phase from step 2.07e15) are of three kinds:
`01011 -> 11010` with the window moving 4 cells (a `1010` digit swapping past a `1110` digit: the borrow of a
binary decrement moving up one place), single cell flips `1 -> 0` 4 to 16 cells further on (crossing wider tokens
`111110`, `11111110`), and 25 to 45 cell rewrites (a borrow through a run of `1010` digits). This is what
"P^8 decreases a binary counter" (the machine's page) looks like at tick level: tick k subtracts 2^(k-3), and the
subtraction point moves one digit per tick. The 4-cell digits are interleaved with longer tokens (runs of 5, 7, 9, up to 15
ones), which is why the window moves 6 to 9 cells per tick on average rather than 4.

### Test 2: what a phase end does (`passtest.py`, `phases.py`)

The next phase's start word is the last word of the phase shifted by L + c cells (L the last block):
c = 5 for every phase end of `1RB0RA_0LC0RE_...` from step 1.2e7 on; c = -3, +1 or +5 for the other two pass machines.
The aligned cells agree in 79 to 90 % of positions. In run-length form (word = odd runs of 1s separated by
single 0s) the shifted words are visibly different: the phase end is not a digit-wise recoding. The reason is
the failed tick. Tick K does one P-step and then the ticks 0..K-1 in turn, until the counter runs out somewhere
inside one of them. That is a second, partial pass over the word before the block dissolves.
The prefix of L + 5 new cells is almost the same at every phase end (`1010101010111110111010101011111110101110...`).

### Test 3: can the clock be dropped? (`marker.py`)

If the pass position could be read from W alone (for example, the first occurrence of some pattern), the block
could be forgotten and the tick would be a local rewrite on a marked word, which ARMC-style tools handle well.
Over 222 ticks (from step 1e12, `1RB0RA_0LC0RE_...`) no pattern of 3 to 10 cells has its first occurrence at a fixed offset
from the pass position in more than 9 ticks. **The position is not visible in the word.** The clock k really is
the transducer's counter, exactly as in Word199, and an invariant on (k, W) must relate k to a position in W.
That relation is not regular, which is a plausible reason the step-level ARMC and closed-set searches failed on these machines.

### Test 4: do phase-start words look regular? (n-grams over all phase starts)

| machine (phase starts with |W| >= 60) | distinct 8-grams | 12-grams | 16-grams: new ones per phase, last phases | 20-grams |
|---|---|---|---|---|
| `1RB0RA_0LC0RE_...` (18 phases, to 3e82) | 57, saturated | 181, nearly saturated | 31, 29, 8, 4 (slowing) | still growing |
| `1RB0RA_1RC0RC_...` (16 phases, to 4e56) | 31, saturated | 127, saturated | about 20, not slowing | growing |
| `1RB0RB_1LC0LE_...` (7 phases) | 31, saturated | 125, slowing (12, 2, 6 new) | growing | growing |

The window-12 language is closed early on, so a regular invariant of the phase-start words is not ruled out. Unbounded runs of
1s appear in `1RB0RA_1RC0RC_...` (longest run at every other phase start 81, 83, 85, 87, growing by 2): its token
alphabet is infinite, but `1^*` is regular. The share of long tokens (runs >= 5) stays about 10 % in
`1RB0RA_0LC0RE_...`, so a simple "few long tokens" potential is not bounded either.

## 3. The variations, and what each could decide

| variation | idea | verdict after the tests | machines it could decide |
|---|---|---|---|
| A. Word199 as is (era = tick) | clock dominates tail value | **does not fit**: clock resets at phase ends, word caps clock (upstream section 6) | none of ours; it already did PR 132 to 135 |
| B. Reversed inequality | counter value >= c * 2^k at tick starts | **fails by definition** at every phase end; it only restates that ticks inside a phase complete, which the Lean `tick` lemma already gives | none |
| C. Clock elimination by a marker | forget k, mark the pass point in W | **fails** (test 3): the position is not visible | none |
| D. Phase-level transducer (era = phase) | phase map = decrement pass, partial second pass, prepend L + c cells; invariant = regular language of phase-start words (maybe with a length bound, such as |W| <= c * L) | **plausible**: test 1 confirms the pass, test 4 does not rule out a regular invariant. Open: the shape of the second pass, and whether the composition is Collatz-like | `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` (best), `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`, `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` |
| E. Counter with rare overflows | era = the one-tick phase (prepend 4 cells); invariant: W = G^n T with T from a finite set between big phases, plus a description of a big phase | untested beyond test 1; the 0.99 agreement says almost every era is a pure prepend | `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`; maybe `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` (append 7) |
| F. Weighted potential | a potential (long-token count, weighted value) that bounds what the phase end can meet | no bounded candidate found (long tokens stay about 10 %) | none yet |
| G. ARMC or closed sets plus a linear counter bound | the automation side of step 3 of the template | **not recommended**: the missing relation is k = position, not a bound; generic ARMC failed 0/496 | none expected |
| H. Regular model checking on the phase map | extract the pass P^(2^k) as a transducer over tokens (run the machine on every token window, as `Q` already memoizes), compose with the phase end, iterate on automata until closed | the right automation for D; needs the phase end extracted first | as for D |

`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` (the sixth clock machine, mirror simulator) was not tested.

## 4. Next steps

1. For `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`: write the tick as a transducer on the
   run-length tokens (states = borrow; letters = runs 1, 3, 5, ...; the three change kinds of test 1). Then
   simulate the failed tick token by token to get the second pass, and check the composed phase map against the 27
   real phase ends up to step 3e82.
2. Read the phase map arithmetically (the word as a binary number, front = least significant digit). If it is
   N -> a * N + b(K) on the bits above the pass, look for a Collatz-type obstruction before investing in a proof.
3. For variation E: list the eras of `1RB---_1RC1RF_...` between its big phases and test whether the word is
   `G^n T` with T from a short list.

## Files

- `phases.py MACHINE LOG10`: the word at every phase start and at the last visit of every phase.
- `passtest.py MACHINE LOG10`: test 1 and test 2.
- `diffs.py MACHINE LOG10 lo hi F`: the changed window of every tick, front F cells excluded.
- `ticks.py MACHINE LOG10 lo hi [width]`: every visit, the word as run lengths.
- `marker.py MACHINE LOG10 lo F`: test 3.
Run them from any directory, e.g. `python3 holdouts/recent-proofs/tools/word199-ext/passtest.py 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE 20`.
`bitsvstok.py` and `topbottom.py` read a phase file written by `phases.py` (argument); `tailevent.py` reads it from `$PHASES`.

## 5. The phase end of `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` in detail (8 December, later)

### The clock only counts P-steps

Inside a phase the word runs through the P-orbit W, P(W), P^2(W), ... until the first P-step that does not come back
(the *abnormal* one), at a word W_M after M normal P-steps (`porbit.py`; M is computed exactly with the memoized
P^(2^k)). The clock is a binary counter of P-steps. When the abnormal P-step starts, the tape left of the word is a
*stack* `1000 p p ... p 0 0 F>1^(3+2j) 0 W_M`, where each pair p is `10` (1) or `00` (0). The pairs are the
binary digits of m = M - (2^K - 1), top level first, with the level in progress last (checked on the phase from step 1.197e7:
M = 12,533,110, 22 pairs = the bits of m apart from its last bit) (`endtrace.py`).

The abnormal P-step sends the head left. It recodes the stack pair by pair, and the result becomes the
front of the next word: the top of the stack ends up at the front of the word (traces in `endtrace.py`).

### Random stacks are safe, random words are not

- **Stack.** The real W_M of that phase with 400 random stacks (random pairs, random level 0 to 4): never a halt,
  always a new phase with block 1^1 (`endmut.py`).
- **Window languages.** Window-k languages learned from the real words (cells, k = 12, 16, 24; run-length tokens,
  k = 4) are not closed under the P-step and the phase end. They admit junk words that halt (`closure.py`).
- **Structure of the real words.** A real word is a front of a few tokens, then a body of odd runs of 1s separated by
  single 0s, then a tail `...1110 0010 101101 (001)^n`. Runs of even length occur only in the last 6 tokens of the
  body.
- **Random bodies, real fronts and tails, exact dynamics** (`exactnoisy.py`, from the visit `E> 0 1 0 W`, run by
  `clock.Hybrid`): no halt in about 1,000 runs of 5 phases with bodies of 20 to 100 tokens. With bodies of only 5 to 10 tokens,
  3 halts in 300 runs. Example: `E> 0 1 0 W` with
  W = `10101010101111101011101011101010111011101101010110101001001` halts after **2,035,373** steps (confirmed by a
  plain step-by-step simulation, `plaincheck.py`), at a phase end with the head between the recoded stack and W_M.
  So the body is not free: an invariant has to constrain it, at least for short words.

### What goes wrong before those halts: phase ends that keep a block

In the perturbed runs some phase ends do not restart from the block 1^1. Over 800 runs (`residue.py`), every such phase
had an M ending in t binary ones (M mod 256 = 1, 3, 7, ..., 255), and the next phase started with a block of 2t + 2
cells (t = 1 to 8 gave L = 4, 6, ..., 18; 3 cases gave L = 20 or 22 for M mod 256 = 255, so more than 8 ones). The
condition is necessary, not sufficient: for M mod 64 = 63, 10 phases ended normally and 6 kept a block. The W_M fronts in these
cases were `1001010111...` or `1011111...`. Each traced halt came after such a phase end.
In the real run, every phase from step 1,445 on restarts with 1^1. From step 1.2e7 on, M mod 8 is always 6, 3 or 1.

### Where the low bits of M come from

Real run (`topbottom.py`): the top bits of M stay fixed for many phases (`1011111100111110` for four phases from
step 1.2e7, `1111110011111000` for eight phases from 2.1e15, `1111100001001111` from 1.3e57). The low bits of the
*next* phase's M change one phase after the top bits do (M mod 8 = 6 until 2.1e15, 3 from 2.7e18, 1 from
2.1e67). That fits the stack picture: the top of the stack (the top bits of M) becomes the front of the next word,
which is the low end of the next counter. The top bits of M come from the end of the word, the oldest and slowest
part, where the `(001)^n` run changes from phase to phase (n = 18, 15, 15, 12, ..., 3, 6, 12, 44, 57, 41, 54, 38).

### What this means for the template

For this machine the "numeric part" of a Word199-type invariant is a **congruence**, not an inequality. Phase-start
words should lie in a structured regular language (front, odd-run body, tail), *and* the low bits of each M must
avoid the block-keeping residues. Those low bits are set by the top bits of the previous M, which come from the tail. So a
proof needs the dynamics of the tail: a second, slow process at the far end of the word that changes only when
the pass reaches it. Whether the tail stays in a finite set of shapes (which would make the whole invariant finite
state) is the open question. It is the next thing to measure: list the tail and the top 20 bits of M at every
phase of the real run to 1e300, and check whether they cycle through a few patterns.

Scripts added: `porbit.py`, `endtrace.py`, `endmut.py`, `closure.py`, `bodymut.py`, `noisy.py`,
`exactnoisy.py`, `plaincheck.py`, `tracephases.py`, `mres.py`, `residue.py`, `topbottom.py`, `bitsvstok.py`;
run outputs in the shared folder.

### The tail is a countdown (9 December)

At the phase starts of the real run (to 3e82), the last body tokens and the tail keep one shape for several phases,
while the final run `(001)^n` loses one `001` per phase:

| phase starts | shape of the end of the word | n |
|---|---|---|
| 1.98e5 to 3.86e11 | `...1.1.3.1.1.3.3.3.3.3.3.1.3.1` then `0010101101` | 2, 1, 0, (0) |
| 4.03e12 | the same body end, the tail without `0010101101` | 3 |
| 2.07e15 to 1.75e31 | `...1.3.1.1.3.3.3.3.2.1.1.2.1.1` | 4, 3, 2, 1, 0 |
| 8.69e39, 7.49e49 | shape shifted by one token | 0, 2 |
| 1.26e57 to 2.99e82 | `...1.1.3.3.3.2.1.1.2.1.1.1.3.1` then `0100101` | 13, 12, 11 |

When n reaches 0, a *tail event* changes the shape and reloads n (3, 4, 2, 13). The top bits of M change at
the same phases (section 5). So the run is a three-level nested counter: the clock (ticks) inside a
phase, the phases inside a tail period, and the tail events. Between two tail events the top bits of M and so
the low bits of the next M are fixed. The open question narrows to the **tail-event map**: which shape and
which n follow a given shape. Only five events are visible to 3e82. More need the run continued past 1e100 (a
longrun job), or the event simulated directly from a tail shape with a generic body in front of it.

## Note from the clock-and-word phase-map thread (9 December)

For `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` the phase map is now in Lean: `lean/PhaseMap.lean` (generic part in `tools/lean/TM/ClockPhase.lean`) proves that the machine halts iff the orbit of the tick-start map halts, and that a failed tick leaves R (its returning P-steps) in binary on the left. At failed ticks only the low stack digits and about 8 word cells are read; re-drawn stacks never halt, and from K = 68 on every failed tick has the same word front. Details: /mnt/project-files/clockword-maps/README.md and merge-train patch clockword-phase-map.patch.

### Tail events depend on the body (9 December, later)

`tailevent.py` takes real phase-start words, keeps the front (6 tokens), the last 14 body tokens and the tail, replaces
the body by 20 to 40 random odd runs, and follows the exact dynamics for 3 phases (outputs in the shared folder).

- **Countdown phases (n > 0) do not depend on the body.** From the real starts with n = 13, 12, 11, every random body
  gives n - 1, n - 2, n - 3 with the same tail shape. From n = 2 and n = 1 the count likewise goes to 0.
- **Tail events (n = 0) do.** From the real start at 8.69e39 (shape `...3.3.3.3.2.1 |`, n = 0), six random bodies gave
  n = 2 and then reloads of 17, 17, 14, 38 and 28, and one run **halted**. From the start at 7.49e49 (n = 2) the
  reloads were 14, 14, 10, 13, 13, 13, while the real run reloads 13. From the start at 1.75e31 (n = 0) they were 14,
  22, 12, 14, 14 and 19.
- **A structurally normal word that halts.** `E> 0 1 0 W` with
  W = `1010101010111110111110111011101110111110111010111011111010111010101010101110111010111110101110101110101110101011101010111011101110111011010101101`
  (147 cells: a real front, a body of odd runs, and the real tail end of the 8.69e39 phase start) **halts after
  20,670,163 steps** (`clock.Hybrid` and the plain simulator `plaincheck.py` agree).

**Consequence.** No invariant of the form "front from a finite set, any body of odd runs, tail from a finite set of
shapes with any n" exists. That language contains a halting word of ordinary length. The body matters exactly at the
tail events, where the reloaded count, and whether the machine survives, depend on the arithmetic of the whole word.
So the structure is a three-level counter whose top level is fed by number-theoretic data (the bits of the word,
that is, of M). A finite-state proof would need an invariant that pins those bits down at every tail event. With the
evidence so far this looks Collatz-like rather than regular. For this machine the Word199 route stops here.
What would still be worth doing is to model the tail-event map arithmetically: the reloaded n as a function of the
top bits of M. If that function has a closed form, the halting question becomes a question about one integer sequence.
