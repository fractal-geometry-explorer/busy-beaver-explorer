# The counter levels, and a level that halts (27 December 2026)

One table, three open machines: `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB`, `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` and `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC`
are the same table started in three states. All three runs become a sequence of *levels* of the same kind, so everything here is about all
three. The words are those of the first machine:

    level (b, T)  =  0^inf D> 0011111 100 (10111)^b T 0^inf            T is a short tail

**Result.** The next level after a counter level was the missing piece. It is now computed for counters of any size, and
one of its rare outcomes leads to a halt. If the digits of the counters behave like random digits, all three machines
halt, after some 10^8 to 10^9 levels. That is a model, not a proof.

## Leaving out the long blocks

A visit of the left end turns `D> 0011111 (00111)^a X` into the same with a+1 and a new X that does not depend on a. So
`c/levels.cpp` keeps the zone `(00111)^a` at two words, and starts a level at `X = (100)^c T`, with c large and of the right
residue mod 4. A level then takes about a millisecond at any size. Checked against plain simulation: 28 of 28
next tails (`levels check`).

In a counter level X reads `(100)^c J (100111)^k`, with J the binary digits of a number V (`100` is 0, `11100` is 1) and V + k
constant. So the counter ends with the block length in binary, and the program starts there, with any digits it likes
(60 of 60 comparisons agree). It can therefore look at counters far too long to run.

## What the counter leaves behind

The digits are taken from the right, about four visits a digit. Right of the remaining digits stands a word R. The lengths of R
have the same distribution for 24, 50, 100 and 200 random digits, with a tail that falls off geometrically: this is why an
earlier test found "no finite set of classes".

At the end of the level only these tails come out (P, Q, R, S as in the README):

| tail | what follows |
|---|---|
| P `10011110111100111`, Q `1001111011110111` | P, Q, R or S by b mod 4 |
| R `10011110111110111` | a nested level, then P, Q, R or S |
| S `100111101111001` | a counter level |
| `100111101111001100111`, `10011110111101111001`, `10011110111110011110111` | P, Q, R or S, directly or after a nested level |
| A(u) = `100111101111001 (111001)^u`, u even | tails of this list (tried for u < 40) |
| B(u) = `1001111011110 (111100)^u 1111000111`, u odd | a nested level; then tails of this list for u <= 15, **a halt for every u >= 17 tried** (17 to 39) |

The even u of B (0 to 8 and 12 onwards) also halt, but no counter with random digits has produced an even u. Some counters
with long runs of 1s do (u = 16, 22, 42).

## The halt

* Level b = 60 with tail B(17) halts after exactly 447,797 steps: `haltTape_halts`, `lean/HaltExample.lean` (`native_decide`).
  Plain simulation: every even b from 38 to 64 halts; b = 32, 34, 36 do not, the blocks are too short. With block lengths around 100 and
  around 1,000 all 64 residue combinations halt (`levels units 17 18`).
* A counter that gives B(17): the 38 digits `10001111111111111111111111011010111010` with c = 81. From
  `0011111 (00111)^30 (100)^81 J (100111)^4` plain simulation reaches the level (527, B(17)) at step 2,673,902, the nested
  level 534 at step 6,714,441, and halts after step 12,597,129 (`levels check`).

So the counter levels cannot be excluded from halting by any argument that allows arbitrary digits.
No counter of up to 14 digits leads to a halt (4 digits or more, every residue of c: 65,504 starts of the first kind; for the nested kind up to 11 digits).

## How likely

Counters with 40 random digits (`levels odds`; 133,791 of the first kind with c odd, the only c that give B):

| u | 1 | 3 | 5 | 7 | 9 | 11 |
|---|---:|---:|---:|---:|---:|---:|
| count | 2,798 | 450 | 93 | 25 | 1 | 2 |

Each step of 2 in u costs a factor of about 5, so u >= 17 has a chance of about 3 * 10^-8 per counter of the first kind.
This is an extrapolation from u <= 11 and may be off by a factor of 3 or so. The nested kind gave only u = 1 (1,996 times in
19,209 samples). A random walk over levels (`levels chain`, 58,559 levels) meets a counter of the first kind in 7.2% of the levels.
Together: about 2 * 10^-9 per level. The runs from blank tape have passed about a dozen levels, and the expected halt is
hundreds of millions of levels away, each a few times as long as the one before. No computation can reach it.

What this rests on: the digits of the counters are treated as random and independent. They are fixed by the run. No level type outside the
table has been seen, but the table is a list of observations, not a theorem.

## Check

```sh
D=holdouts/1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB
g++ -O2 -std=c++17 -o levels $D/c/levels.cpp
./levels check                  # ALL OK, 2 s
./levels units 0 24             # which B(u) halt, about 30 s
./levels odds 1 60              # tails after random counters, 1 minute
./levels chain 1 60             # how often each level comes, 1 minute
. /etc/profile.d/lean.sh && $D/lean/check.sh
```
