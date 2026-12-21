# Where higher-level rules could speed up simulations (survey, 1 Dec 2026)

Read-only survey of longrun jobs, holdout READMEs and notes. Nothing was run or pushed.

## Ranked candidates

1. **Late-cycler sweep (8 shards, holdouts-late-cycler-sweep-s0..s7).** At the last log line per machine, 79 of 497
   machines have a visited width under 1,000 cells after 1e11-1e12 steps (list: `log-width-machines.tsv`). Their
   tape grows by a few cells per doubling of steps (checked directly: 1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC--- gains
   5 cells per doubling, 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA 3). They are counters: a translated cycler grows
   linearly, so none can turn into one, and the 1e13 tier adds about 15 cells for them. The block simulator compresses
   only about 19 steps per macro step (median). At about 1,000 s per machine at 1e12, the 1e13 tier is about 7 days per
   shard. Cutting the 79 from the 1e13 tier saves about 16% of it. A carry rule would speed these machines up
   exponentially, but the sweep doesn't need it.
2. **1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD.** Round map n -> 4*floor((n-1)/3) + d, (d, T') from tail T and
   (n-1) mod 3, 26 tails seen. Iterated 2e6 rounds (Python). k rounds depend only on n mod 3^k, so the divide-and-conquer
   method of `bb6-vampire-family/c/orbit.c` / `vstream.c` (which found the O2 halt at pass 731,899,010,930) carries over
   in base 3: about 1e9 rounds in minutes, about 1e12 in days. Halt estimate 1e13-1e18 rounds, so this mostly gives a
   much deeper no-halt bound, with a small chance of a halt.
3. **1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA.** Walker-and-carry machine (x3 walks, about 5/4 carries). Deep
   carries are simulated cell by cell at quadratic cost and limit the run (the 16th, q = 853,485, was still running
   when the run stopped). The README's own item 1: closed forms for the common deep patterns. That would turn each deep
   event into O(1) big-number operations: orders of magnitude, and deep events are the only places it can halt.
4. **1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---.** X(n) -> X((3n+5)/2), Y((3n+6)/2), X((3n+4)/2) are known. The
   nested phase from Y(n) with n odd isn't. With it, the run becomes a map iteration, an exponential gain over the 1e18-step macro
   simulation.
5. **1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC (bacc job, 95 h).** The time goes into sweeps over an irregular stretch of
   1.5-3.4 million cells, where bacc is "only a few times faster than plain". A hierarchical (hashlife-style) cache of
   how a sweep crosses 64 -> 4096 -> ... cell chunks could help if a sweep changes the stretch little. Gain uncertain,
   maybe 10x in those phases.
6. **Vampire family, remaining orbits (no new rule needed, just runs of vstream.c).** O1 1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE
   (reported halt at Bell 747,242,483,684, about as long as O2: about 4 days on 4 cores), O3 1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---
   and O4 1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD / 1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA (about 2e12 passes, about 10-12 days).
   Each would reproduce an outside-reported halt. Note: the READMEs of 1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA and
   1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA still give the old "far beyond any simulation" verdicts.

Low value: 1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA and 1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD--- (n -> 8(n div 3)+d,
same base-3 method applies, but a halt needs 107-108 prescribed residues in a row, so it only extends a bound).

Already high-level, no further gain seen: 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD (<= 2x, SPEEDUPS.md), the collapse
pair lean runs (1e259 steps), the 0LB1LF chain engine (1e27), 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA level skip,
1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC--- (1.8e24 map steps).
