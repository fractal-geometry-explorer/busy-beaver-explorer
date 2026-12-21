# The "block sea" trio (G09): 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC--- (id 156554), 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD--- (92022), 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB--- (67840)

Notes of 12-13 Nov 2026. Code: `holdouts/<M>/py/{law.py, law_rules.py, twin_gen.py, neighbours.py, classes.py}`,
`holdouts/<M>/c/lsim.cpp`, `holdouts/<M>/lean/{Law.lean, Twin.lean}` (same files in the three folders; they pick state
names and orientation from the folder name). Decision: open for all three, as three separate questions.

## Result in one paragraph
The three machines share one transition table: 92022 is 156554 with the states renamed, 67840 is its mirror image
with the states renamed. They are NOT one halting question. `Twin.lean`'s `halts_iff` (work in progress, not merged)
states only this: 92022 (resp. 67840) halts from blank tape iff the reference table of 156554 halts from blank tape
*started in state E* (resp. mirrored, in state B) instead of A. It does not relate any of the three to another's
blank-tape run. The starts differ: the return state on blank tape with k ones behind the head, k = 1 (156554, after
1 step), 2 (92022, after 2 steps), 0 (67840), and the three runs never reach a common configuration (checked for the
first 200,000 steps, up to renaming and mirroring). So one could halt and another not; what they share is every
statement about the table, in particular the block law below. The exact
block-level law is a two-stack machine (blocks behind the head, gaps ahead) with 19 rules, each proved in Lean for
all sizes (48 theorems with the end-of-tape variants, plus 10 composite rules). It halts only in state F on a gap of
length 0. No closed invariant was found; the run is NOT an exact cycle or a one-count affine family. Run to 10^12
steps for each start with the list simulator: no halt.

## The law (reference orientation = 156554: blocks left of the head, gaps right)
Configuration: closed blocks L (block `1^b 0` = number b), open block o next to the head, state, gaps G (`0^g 1` = g).
Outward states C, D, F stand on the first cell of gap g; return state B has z zeros between it and the next 1.
    b_triple  B, o >= 3           o -= 3, close gap z+1, z = 1                       5 steps
    b_one     B, o = 1, b >= 1    reopen the block behind: o = b-1, close z+1, z = 1  7
    b_zero    B, o = 0, b >= 1    o = b-1, close gap z, z = 1                         2
    b_turn2   B, o = 2            turn: o = b+3 (b absorbed), state D on gap z        7
    b_turn1   B, o = 1, b = 0     turn: o = b'+3, state D on gap z                    9
    b_turn0   B, o = 0, b = 0     turn: o = b'+2, state C on gap z                    3
    c_turn0   C, g = 0            turn: z = next gap + 1                              1
    c_gap1/2/3 C, g = 1 / 2 / 3   o += 2 / close o+2, state F / close o+3             2 / 3 / 4
    c_turn4   C, g = 4            turn: o += 5, z = next gap                          4
    c_turn5   C, g >= 5 or blank  turn: close o+4, o = 0, z = g-5                     4
    f_step    F, g >= 1           o = 1, state C on g-1                               1
    halt      F, g = 0
    d_gap0/1/2 D, g = 0 / 1 / 2   o += 1, C / close o+1, F / close o+2, C             1 / 2 / 3
    d_turn3   D, g = 3            turn: o += 4, z = next gap                          3
    d_turn4   D, g >= 4 or blank  turn: close o+3, o = 0, z = g-4                     3
Blank tape behind = infinitely many empty blocks; blank ahead = an infinite gap.
Validation: `law.py check` compares tape, head and state with the plain machine after every rule (100,000 rules =
3.5e5 steps for each of the three machines; 300,000 rules earlier); `lsim.cpp` (run-length stacks, two bulk rules)
agrees with law.py on all block-end turns of the first 2.1e5 steps and reproduces the known cell counts at 1e9.

## Structure seen in the run (observed, not proved)
- Gap side is made of the words S = gap 1 (`01`), P = gaps 2 2 (`001001`), Q = gaps 4 2 (`00001001`), all of even
  length (this is the "parity"): at 96 % of block-end turns the whole gap list parses into these words from the far
  end (the rest have an unparsed prefix of 2-5 gaps at the head). During long rewriting episodes two regions with
  opposite alignment coexist (domain wall at the head).
- In S P, Q P* order: after every gap 1 at least two gaps 2, after every gap 4 an odd number (>= 1) of gaps 2.
- An outward run aligned in C passes S and P and "hops" Q (leaving blocks b+4, 6); aligned in F it passes P and Q and
  turns at S, fusing S P into Q. On the way back a block 6 is a wall: the head turns in it and goes out again in F.
  Composite rules for all of these are in Law.lean (pair_c, pair_f, long_f, short_f, long_c, wall, back_5, back_7,
  back_13, back_4_2).
- Quiet round trip: the interior is unchanged and sits 3 gaps nearer the block end; the block end eats one P per
  round trip; new words are made at the gap end. Every so often the whole tape is rewritten (all Q -> S etc.).
- In 1e12 steps (each start): every closed gap is 1, 2, 3 or 4; c_turn0 and c_turn4 are always followed by a gap 2;
  c_turn5 happens only at the blank end; d_turn3, d_turn4, d_gap0, d_gap2 never happen (D always meets a gap 1).
  If these four facts held forever the machine could not halt (then every closed gap is z or z+1 with z in {1,2,3},
  no gap 0 exists, and F only ever reads gaps taken from the list).

## Item (1): do neighbouring classes halt?  Yes, but only specific ones.
- Real block-end configurations with one run count changed (`neighbours.py`, 40 turns, 20,000 rules per trial):
  unchanged 0/40 halt; a run of gaps 2 made longer or shorter by 1 or 2 (parity flipped or not): 1 halt in ~10,650
  (the one case removes the single 2 between two 4s); a gap 4 doubled or tripled (`4 4`): 2,055 of 2,701 and
  2,178 of 2,701 halt, almost all others use rules the real run never uses; a gap 1 doubled: 0 of 819;
  gap 1 <-> gap 4 swapped: 0 of 480; all long runs cut to 6 or 7: 0 of 40.
  Inserting one gap at a random place: gap 1 or 3: 0 halts (247, 245 trials); gap 4: 6 of 223; gap 5: 9 of 255
  (118 more unusual); gap 0: 131 of 230.
- Exhaustive (`classes.py small 9`): all 59,046 tapes with gap lists over {1,2,4} of length <= 9 (two starts):
  5,444 halt within 4,000 rules, and every one of them contains a factor `4 4`, `1 4` or `1 2 4`.
- But avoiding those three factors is not enough for long tapes: 1 of 800 random such tapes (5-120 gaps) halts, and
  the property is not preserved (4 4, 1 2 4, gaps 0 and 6 appear later).
- Tapes made of the words S, P, Q with S never directly before Q, in both alignments and both starts: 0 halts and no
  unusual rule in 12,000 random runs (20,000 rules each); with S Q allowed, 321 of the 6,558 tapes of <= 7 words halt.
  Bit-level confirmation on all three machines: `0^inf 11 C> 01 01 00001001 01 00001001 0^inf` halts after 110 steps;
  `0^inf 111 D> 01 001 00001 00001 0^inf` after 124 (reference machine).
Conclusion: a domain "all counts >= c" is impossible only where a count separates two slips (a 4 needs >= 1 gap 2
after it, a 1 needs >= 2); the counts of long runs are free, parity included as far as the tests go. Candidate
invariant: words S, P, Q, no S directly before Q (plus the transient zone at the head and the block-side language).

## Item (2): exact cycle / affine family?  No.
- The number of maximal runs at block-end turns grows without bound in the range seen: 2,757 runs at 1e9 steps,
  8,539 at 1e10, 34,351 at 1e11, 99,237 at 1e12 (start k = 1; 69,570 and 102,726 for k = 0, 2). A tape of the run
  near step 3e9 has 1,675 slips (1,457 gaps 4, 218 gaps 1) with 117 distinct (kind, spacing) pairs and no repeating
  unit. So there is no bounded shape with one or a few free counts, and the cycle engine of 65826
  (`py/closure/accel.py`, shape recurrence at events) has nothing to latch onto; it was not run for that reason.
  Assumption recorded: this is a judgment from the growth of the run count, not a proof that no cycle exists at a
  higher level of description (e.g. over word lists with their own repeats).
- What would be the analogue: a regular language of word lists closed under one round trip. Not found.

## Closure searches that failed (list level)
n-gram closure of the two-stack machine (sets of n consecutive blocks and of n consecutive gaps plus the exact
neighbourhood of the head), n = 2, 3 (n = 4 exceeded 300,000 abstract states), with these refinements of the tokens:
absolute cell parity; the word phase of the gap stack (S/P/Q automaton read from the far end); cumulative position
mod 6 on both stacks. All reach the halting configuration in the abstraction. Reason as far as understood: the
abstraction recombines the block stack and the gap stack freely, and it mixes the two alignments (domains), so
`S Q` and `4 4` appear.

## Assumptions and trust
- Lean (kernel): every rule of the law for all sizes and all tapes beyond the cells read; the start configurations;
  the twin maps and `halts_iff` (each machine vs. the reference table from another start state, not vs. each other). Not in Lean: that the rules are applied in the order law.py applies them (obvious
  from the shapes, but no single simulation theorem), any invariant, any statement about the run beyond 1e7 steps.
- Trusted: law.py and lsim.cpp agree with the machine where compared (above); the 1e12 runs rely on lsim.cpp alone
  (exact step counts in 128-bit integers; bulk rules = pair_c repeated and back_5 repeated).
- Heuristic: everything under "Structure seen in the run", the class experiments (finite budgets: "does not halt"
  means "not within the budget").

## Runs
lsim, 1e12 steps each, about 8 minutes each on one core: k=1: 262,239 block-end turns, 2.61e6 cells, F entered
53,120,989,200 times (smallest gap met: 1); k=0: 264,962 turns, 2.60e6 cells; k=2: 264,285 turns, 2.61e6 cells.
