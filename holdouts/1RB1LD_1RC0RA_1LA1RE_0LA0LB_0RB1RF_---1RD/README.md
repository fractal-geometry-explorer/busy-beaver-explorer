# 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD

bbchallenge id 28830. One of the six-state holdouts whose halting from blank tape is open. Lean reduces it exactly to a
machine with three counters; whether that halts is a Collatz-like question.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 0RA |
| C | 1LA | 1RE |
| D | 0LA | 0LB |
| E | 0RB | 1RF |
| F | --- | 1RD |

## What it does

Every time the head turns left into state D, the tape is one of three shapes (read left to right):

```
X(a,b,c) = 0^inf 1^a 0  (10)^b 1 D> 0 1^c 0^inf
Y(a,b,c) = 0^inf 1^a 00 (10)^b 1 D> 0 1^c 0^inf
Z(a,c)   = 0^inf 1^a 0 D> 0 1^c 0^inf
```

so the machine is a three-counter machine: a block of ones on the left, a block of `10`s in the middle, a block of
ones on the right, with the head at the boundary of the last two. Between two such moments the head makes one trip
over the `10` block (or over the right block, when that is down to one cell). The rules, proved in Lean for all
values (`lean/Rules.lean`):

```
X(a+4,b,c+2) -> X(a+1,b+2,c+1)     X(3,b,c+2) -> X(1,b+1,c+1)     X(2,b,c+2) -> X(2,b+2,c+1)
X(1,b,c+2)   -> Y(3,b,c+1)         X(0,0,c+2) -> Z(3,c+1)
X(a+5,b,1)   -> X(a,0,2b+9)        X(4,b,1) -> X(4,0,2b+7)        X(3,b,1) -> X(4,0,2b+5)
X(2,b,1)     -> X(0,0,2b+9)        X(1,b,1) -> X(1,0,2b+5)        (X(0,b+1,c) is the tape X(1,b,c))
Y(a,b+1,c+2) -> Y(a+3,b,c+1)       Y(a,0,c+2) -> Z(a+3,c+1)       Y(a,b,1) -> X(a,1,2b+3)
Z(a,c+6)     -> X(a+4,0,c+1)       Z(a,1) -> X(a,1,1)             Z(a,3) -> X(a,0,5)
Z(a,4)       -> X(a+2,0,3)         Z(a,5) -> X(a+2,0,5)           Z(a,2): halts 5 steps later
```

(for Y and Z, a >= 3). In words: in X the left block gives 3 ones and the middle block gains 2 `10`s for each one taken
from the right block; in Y it is the other way round (left +3, middle -1, right -1). From blank tape the machine is at
X(2,0,3) after 29 steps. Lean (`halts_iff`, `lean/Model.lean`): **the machine halts if and only if the orbit of
X(2,0,3) reaches Z(a,2)**, i.e. a Y run whose middle block empties exactly when the right block has 3 ones.

## The recursion in rule form

The same rules with their exact step counts, as the bbchallenge wiki writes Antihydra's (families X, Y, Z above):

    start          0^∞ A> 0^∞      --29-->       X(2,0,3)
    X, bulk        X(a+4,b,c+2)    --4b+13-->    X(a+1,b+2,c+1)
    X, a = 3       X(3,b,c+2)      --4b+13-->    X(1,b+1,c+1)
    X, a = 2       X(2,b,c+2)      --4b+25-->    X(2,b+2,c+1)
    X to Y         X(1,b,c+2)      --4b+13-->    Y(3,b,c+1)
    X to Z         X(0,0,c+2)      --9-->        Z(3,c+1)
    X, c = 1       X(a+5,b,1)      --8b+37-->    X(a,0,2b+9)
    end of round   X(2,b,1)        --8b+49-->    X(0,0,2b+9)
    X, c = 1       X(4,b,1) / X(3,b,1) / X(1,b,1)  --8b+47 / 8b+43 / 8b+33-->  X(4,0,2b+7) / X(4,0,2b+5) / X(1,0,2b+5)
    Y, bulk        Y(a,b+1,c+2)    --4b+13-->    Y(a+3,b,c+1)
    Y to Z         Y(a,0,c+2)      --9-->        Z(a+3,c+1)
    Y to X         Y(a,b,1)        --8b+25-->    X(a,1,2b+3)
    Z to X         Z(a,c+6)        --11-->       X(a+4,0,c+1)
    Z, small c     Z(a,1) / Z(a,3) / Z(a,4) / Z(a,5)  --17 / 29 / 21 / 27-->  X(a,1,1) / X(a,0,5) / X(a+2,0,3) / X(a+2,0,5)
    halt           Z(a,2)          --6-->        HALT          (F reads 0)

(a >= 3 for Y and Z.) The halt row counts the halting transition (`z_halt` is the 5 steps before it). Every count is
in the statement of the rule's theorem in `lean/Rules.lean`, the start is `blank_to_X`; `lean/Model.lean` uses them
as "at least one step" (`rule_some`, `rule_none`) for `halts_iff`. `py/exact.py` checks every row against direct
simulation: 25,919 tapes (38 halting) and the 5,262 tapes the rows predict in the first 10^7 steps from blank tape.
Example: X(1,2,6) -> Y(3,2,5) -> Y(6,1,4) -> Y(9,0,3) -> Z(12,2) -> halt in 21 + 17 + 13 + 9 + 6 = 66 steps, as
direct simulation gives.

## Rounds

A round starts at `X(0,0,N)` (the whole tape is ones, N odd). It opens with a doubling stage:
`X(A,0,C) -> X(1,..) -> Y(3,..) -> Y(..,0,..) -> Z -> X(2A+8, 0, C-A-6)` from A = 7, C = N-6, so A+8 = 15·2^i,
eating the right block until it is too short. The rest of the round is a short, Euclid-like stretch (sometimes with a
second doubling stage) that ends at `X(2,b,1) -> X(0,0,2b+9)`. N goes 17, 57, 185, 601, 2265, 5913, 16121, 35177, ...,
growing about 2.4 times a round, and a round costs about N^2 steps; that is the triage shape (left side like the
square root of the step count).

## Step counts on the counter map (Lean, 27 Dec 2026)

`lean/Cost.lean`: `nxtC` is `nxt` with the exact step count of each rule (`nxtC_sound`). `J` does three loops at once
with the summed counts: `X(a+4,b,c+1) → X(a+1,b+2,c)` (`xbulk`, `XB j b = 4jb + 4j² + 9j` for j rounds),
`X(2,b,c+1) → X(2,b+2,c)` (`xtwo`, `4jb + 4j² + 21j`) and `Y(a,b+1,c+1) → Y(a+3,b,c)` (`ybulk`, `4jb + 2j² + 11j`
down to b). `runC` follows `J` and adds the counts; `runs_of_reachesT` turns the total into a run from blank tape with
no halt (`X 2 0 2` is reached after 29 steps). `no_halt_native` (in `check.sh`): 10^5 steps of `J`, 10^130 steps.
**`no_halt_long`** (`lean/Long.lean`, `native_decide`, `lean/check_long.sh`, compiled code, about 10 minutes): 2·10^8
steps of `J` total more than 10^5900 machine steps, so the machine does not halt in its first 10^5900 steps (the
proved bound was 10^289). The totals have 423, 1,346 and 4,267 digits after 10^6, 10^7 and 10^8 steps of `J` (the
same in Python).

**No halt in 10^200,000 steps** (27 December 2026, `lean/Leaps.lean`, `lean/LeapRun.lean`). Most turns of a round are doublings, `(a, 0, c)` to
`(2a + 8, 0, c - a - 6)`, about as many as c has binary digits. `leap` makes a row of them at once (`dbl_many`), so a round costs a few operations on long numbers
instead of thousands. The run is followed until c is larger than 10^200,000; the tape then has c ones in a row, and a head needs at least that many steps to visit them
(`native_decide`, compiled code, 10 minutes, `lean/check_leaps.sh`).

## Does it halt?

Halting needs a Y run `Y(a,b,c)` with c - b = 3 exactly. In the doubling stage this is impossible by parity (there c
is always even and b is even; checked by hand from the formulas above, not in Lean). Elsewhere nothing rules it out,
but the coincidence has a chance of about 1/N. `py/orbit.py` iterates the map for 2,000 rounds (about 10^1511 steps,
N about 10^756) without halting; the closest approach after round 3 is |c-b-3| about 10^-5.5 N (2.5 million Y runs
checked). **Open**; heuristically it almost surely never halts.

## For later

The reduction is complete and proved; what is left is the arithmetic of the map. The doubling stage is understood
in closed form; the endgame of a round (what happens when the right block runs short of the doubling sequence) is
not. A closed form of the round map N -> N' (it depends on where N falls among the values 15·2^i and on residues mod
3 of the left block) would turn the question into a statement about one integer sequence.

## Status

Open, reduced to the three-counter map. Lean, kernel only: `lean/Rules.lean` (20 symbolic runs, generated by
`py/gen_rules.py`), `lean/Model.lean` (`nxt`, `rule_some`, `rule_none`, `blank_to_X`, `halts_iff`).
`lean/Blank.lean`: the halting configurations, no halt in 10,000 steps by the kernel, in 10,000,000 by
`native_decide`. C (`c/canon.c`) + `py/orbit.py validate`: every transition of the direct run up to 1.1·10^10 steps
is the map's, with the map's step count. `py/orbit.py run 2000`: no halt in 2,000 rounds (about 10^1511 steps).

## Few starting lengths lead to a halt (27 December 2026)

Start at X(0, 0, N), the tape `1 D> 0 1^N`, as each round of the real run does, but with any N ≥ 7.

**Lean (`few`, `lean/Few.lean`, kernel).** For all m and R: of the N with N + 1 < 2^m, fewer than **(17(m + 3R) + 1)^(R + 1)** halt within
R + 1 stages. A stage is a row of doublings and the turn after it (below). From every other N the machine makes at least R steps (`runs`).
For example, m = 12,000 is about the size of the counters after the 9,500 rounds of the long run below. Of the lengths below 2^12,000, fewer than one
in 10^1,400 halts within 401 stages; in that time the counters of the real run gain about 80 bits (computed).

**Turns.** One turn is a whole stay in X, with the Y and Z after it, up to the next X(a, b, c) with b ≤ 1 (`turn`, proved to be what the
machine does in `turn_go`; X(0, 0, N) is passed over to X(7, 0, N − 6)). There are 17 kinds. The doubling (a, 0, c) → (2a + 8, 0, c − a − 6), for
a = 3t + 1 and c ≥ a + 7, comes in rows. A turn can halt only at X(a, b, a + b + 3) (`turn_none`).

**Why few halt.** Compare two states with the same b, where one has the larger c and an a that is not larger. If both make the same kind of
turn, this stays so, one way or the other (`ord_turn`). In that order c − a is never the same for both, so they cannot both halt. All starts
are in this order, so two starts with the same history of turns cannot both halt, and there are at most as many halting lengths as
histories. Below the size 2^m a row of doublings is shorter than m (`run_lt`), which leaves fewer than 17m + 1 choices for a stage, and a stage makes
the size at most 8 times larger (`walk`). The counting is in `tools/lean/TM/History.lean`, shared with
1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB.

**Counts** (`py/few.py`). Halting N in [2^j, 2^(j+1)) for j = 2, …, 14, each followed until it is 2^30 times larger: 0, 1, 4, 3, 2, 3, 3, 4, 2,
4, 8, 19, 14. The last range has 16,384 lengths. The script also checks the turns against the counter map (a < 70, c < 140) and that no two halting
starts have the same history (N < 2^16, up to 10 stages).

This counts lengths. It does not say anything about the one N of each round of the real run, so the machine stays open.

## Long orbit run (16 November 2026)

`c/xyz.c` iterates the register map (`nxt` of `lean/Model.lean`, in the real counts of `py/orbit.py` `single`, bulk
runs done at once as in `jump`) from X(2,0,3) with GMP integers; its round values N equal those of `py/orbit.py` (the
first 12 printed, and N of round 600 exactly). **9,500 rounds** (the earlier run had 2,000), 2.8·10^8 jump steps,
under a minute on one core: no Z(a, 2), so no halt. N of round 9,500 has 11,902 bits (about 10^3,583; the machine has
run about 10^7,170 steps). Over rounds 3 to 9,500 the closest Y run to the halting case had |c − b − 3| only 18 bits
below N (round 907, the approach already reported). Stopped by choice, not by the machine. Computed (trusted).

    gcc -O2 -o xyz c/xyz.c -l:libgmp.so.10 && ./xyz 9500 500 xyz.ck

## Pages

- [`pages/holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/explainer.html`](../../pages/holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/explainer.html)
- [`pages/holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/proof-status.html`](../../pages/holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/lean/check.sh
holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/lean/check_long.sh    # 10^5900 steps, about 10 minutes
holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/lean/check_leaps.sh    # 10^200,000 steps, 10 minutes
PYTHONPATH=tools/py python3 holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/py/gen_rules.py      # regenerates lean/Rules.lean
gcc -O2 -o /tmp/canon holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/c/canon.c && /tmp/canon 11000000000 | python3 holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/py/orbit.py validate
python3 holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/py/orbit.py run 2000
python3 holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/py/exact.py          # the rule table and its step counts against direct simulation, ~3 s
python3 holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/py/few.py            # halting lengths against the bound of lean/Few.lean
```
