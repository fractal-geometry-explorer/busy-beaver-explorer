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
Together: about 2 * 10^-9 per level, each kind of level counted by itself. The expected halt is hundreds of millions of levels away, each a few times
as long as the one before. The section on following the levels exactly does ten million of them.

What this rests on: the digits of the counters are treated as random and independent. They are fixed by the run. No level type outside the
table has been seen, but the table is a list of observations, not a theorem.

## Following the levels exactly (27 December 2026)

The numbers above said that no computation can reach the halt. That was too pessimistic: a level does not have to be run, and
b does not have to be small. `c/hunt.cpp` goes from level to level with b as an exact number of any length.

* **b' = b + visits.** A level ends with b' = b + (the number of visits of the left end from `X = (100)^(b+1) T` on).
* **Levels that are not counters.** The next tail, and b' as a linear function of b, depend only on b mod 48. The program learns
  each case from four values of b and stops if they do not fit one line.
* **Counter levels.** Tail S, b odd: b becomes 2b+4, and V = (b-6)/4 is counted up in 5V - ones(V) visits, where ones(V) is the number of
  binary digits 1. Tail S, b even: the same b, V = b/4 - 3 in 5V - ones(V) - 1 visits, with one more digit 0 at the low end. Then
  the digits are read once, from the lowest one.
* **Reading a digit.** A visit crosses the digits without changing them and works on the word W right of them. It ends in one of
  three ways: W becomes R; W takes the next digit in front of it; or (R not starting with 00) W becomes `1` R or `111` R, and the next digit, 0 or 1,
  is used up. So the word W is a state, and reading V is a walk on states. The states have no bound: 10^9 digits meet about
  10^6 of them, but half of the digits are read in about 60.
* **After the last digit** only 0s are left, and the walk repeats with period 2, 3 or 4 (10, 12 or 14 visits). The next tail
  depends on the period, on W and on b mod 12.

The program keeps the step over 8 digits in a table and reads 2 to 5 billion digits a second on 4 cores. b grows by 2.4
binary digits a level, counting S and the level it leads to as one, and 29% of these levels are counters.

**The chance again.** 7.2 * 10^9 random digits, with a possible end of the counter after each: the tail B(u) with u >= 17 has a chance of
4 * 10^-8 after a counter of the first kind (the estimate above was 3 * 10^-8). That is 6 * 10^-9 per level, now counted
as in this section.

**The runs** (27 December 2026, 110 minutes each on 4 cores): no halt.

| machine | first b, tail R | levels | counters | binary digits of b | steps, more than |
|---|---|---:|---:|---:|---:|
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | 670 (step 4,433,865) | 10,241,611 | 2,919,400 | 24,470,208 | 10^14,700,000 |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | 904 (step 8,052,191) | 10,941,086 | 3,117,977 | 26,138,176 | 10^15,700,000 |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | 2361 (step 54,698,596) | 10,841,953 | 3,090,322 | 25,902,016 | 10^15,500,000 |

The number of steps is at least b^2, because each visit crosses the block. Together that is 32 million levels, with a chance of about 18 in 100 of
meeting a halt. The time grows like the square of the number of levels: an even chance for one machine needs about 1.2 * 10^8 levels, some 100 times the digits read here.
That is about 9 days on 4 cores. With all three machines it is about 4 * 10^7 levels each, a day apiece, so the hunt is within reach. A run can be stopped and
continued: 100,000 levels in two parts end with the same b and the same tail as in one go.

What this rests on: `hunt.cpp` is trusted, not proved. The rules for b mod 48 are learned from four values of b each. The number b is
followed a second time modulo 2^61 - 1.

## Check

```sh
D=holdouts/1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB
g++ -O2 -std=c++17 -o levels $D/c/levels.cpp
./levels check                  # ALL OK, 2 s
./levels units 0 24             # which B(u) halt, about 30 s
./levels odds 1 60              # tails after random counters, 1 minute
./levels chain 1 60             # how often each level comes, 1 minute
g++ -O3 -std=c++20 -march=native -pthread -o hunt $D/c/hunt.cpp -lgmpxx -lgmp   # needs AVX-512
./hunt check                    # ALL OK, 1 minute, 10 GB
./hunt 670 300000 600 state      # the first 300,000 levels of the first machine, 3 minutes
. /etc/profile.d/lean.sh && $D/lean/check.sh
```
