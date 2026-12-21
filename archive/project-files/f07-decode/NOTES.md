# F07 decode (item 37 of brainstorm-50-dec14), thread "Decode F07's chaotic bells", started 14 Dec 2026

Targets: targets.txt (16 F07 machines on route decode; 1RB1LA_1RC0LD... is the nested-counter machine, left to its own thread).

## Engine screens (14 Dec)
- chain2x (NW=32, 90 s, both orientations): scratch in /tmp/w/c2 (summary below once done).
- sweeplist (K=2,2b,3,3b,4b, 40 s): scratch /tmp/w/sw*.txt.

## T26 (98520 = 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC, and its two other starts) -- work in t26/
Token notation of acc2/acc4 `dumpseg`: token x.p = 1^(x+1) 0 (10)^p 0 (last token has no trailing 0).
Tape after every batch of proved sweeps = frozen segments, then the ACTIVE segment X.y, its COMPANION a.b, then a TAIL:
  P tail: one token 0.c       Q tail: h.c 0.0 0.k with h in {0,2} and c = 2k + const.
Frozen segments are never touched again (checked to 1.4e16 with acc2, and with rsim items to 1.1e291: prefix identical).
Active chain (chain.py, synthetic tapes, exact simulation):
  (y, companion): (8,0.3)Q (10,2.2)P (12,2.3)Q (14,4.3)P (14,0.5)Q (16,6.2)P (16,2.4)Q (18,6.3)P (18,2.5)Q (20,8.3)P
                  (20,4.5)Q (20,0.7)P (22,10.2)Q (22,6.4)P (22,2.6)Q (24,10.3)P (24,6.5)Q ...
  Each Q-state either continues (next in chain) or PUSHES: active freezes at the next shape, and a new active segment
  X' = 2c - 14 starts at (8,0.3).  Continue iff h=2, except companions with a=0 ((8,0.3),(14,0.5)) continue iff h=0.
  The companion behaves as a small counter (4 ones -> two 10s per Q step, refilled with y+2 when its ones run out).
No halt seen in any synthetic chain (c = 3000..4100) or in BFS of 9 levels from P0 seeds (bfs1.out).

## Status 14 Dec (T26 done, queued)
- Screens: chain2x (32 runs) and sweeplist (K=2..4b) found no halts and beat no records on the 16 machines.
  Best sweeplist: 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA--- K=3b 1.7e15. T26 breaks sweeplist.
- T26 trio decoded (macro map, Collatz walk, odds ~1e-35 at 1e200): repo commit queued as
  merge-train/incoming/f07-t26-macro-walk.patch (scripts in holdouts/1RB0RE_.../py, c/segs.c).
- Next: T42 (1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA): levels.py halving map holds to 2.8e9; right-end phases chaotic.

## T42 (1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA), 14 Dec -- scripts in t42/
- Halting pattern: the only halt is F0, reached as B moving right onto `0 0 1 0` (equivalently C reading 0 with `1 0`
  to its right, then D1 -> 0RF, F0). D reading 1 after A1 (1LD) always has the just-written 1 to its right, so only
  the C0 -> D path can halt. In 1e9 steps C reads 0 before a 1 17,430 times, always followed by `11`: the head of a
  converted unit `110 (10)^(3j)` (dang.c / dang2.c). A halt needs a unit that starts `10` instead.
- regaccel.py does not compress it (k=3/6, both orientations: 6-8 digit step counts in 60 s).
- bacc.py: exact accelerator using the proved crossA/crossC (Levels.lean) as macros on a run-length tape; validated
  against direct simulation to 3e6 steps but not faster than linear: past ~3e7 steps a third word form appears on the
  right (`1 0 1 0 1^2 0 1^2 0 1^9 0 (1 0)^7 ...`, a level caught mid-turn) that no proved rule covers.
- bacc2.py: generic run-crossing accelerator (periodic compression + single-copy crossing check), exact but the
  compression fragments the levels; also linear. Next step: add the mid-turn word form(s) to bacc.py as checked
  macros, then log full block lists at each phase change and fit the exact map with junk residues.

## T42 update 14 Dec (queued as merge-train/incoming/f07-t42-blockrun.patch)
- Uncovered word = pair of level-(j+1) blocks mid-turn: 1^(6j+3) 0 110 110 (10)^(3j+4). blockrun.py crosses it with a
  one-copy check; whole engine exact (== dsim at 1e10), sqrt(T) cost; 1e12 in 23 min, no halt.
- 55 phase changes to 9.3e11 (data/phases.jsonl in the patch): c'_(j+1) = floor(c_j/2) - e, e in {0,1} (270/117).
  The bit e depends on the short blocks between levels (not only parity, not only the trailer); not decoded.
- Mutating one short block to even length in a 1.8e9 phase tape (9 tries) gave no halt in 3e8 steps.
- Much deeper existing run: PR 82 engine ported (OD2.v, REDUCED_EQUIVALENCE_SCREEN.md): 33.5M fast steps, ~1e262 cells.
  A halting model for T42 should start from that engine's digit state, not from blockrun.

## T42, 15 Dec: the one-block rounding bit (queued: merge-train/incoming/f07-t42-bit-not-local.patch)
- Phase sub-structure (phtrace.py on 1.146e9 -> 1.458e9): the head first rewrites levels top-down, then rebuilds
  bottom-up from the reservoir (levels 1 and 2 grow +1 per cycle while the reservoir drops 2; then the reservoir
  refills while level j+1 fills from old level j, one level at a time).
- e = floor(c_j/2) - c'_(j+1) in {0,1}: no rule from up to 3 local/neighbour features (>= 45 conflicts / 288).
  Also not h in {0,1,2} keyed by the adjacent short blocks. The bit comes from the refill/reservoir alignment.
- Coq not installed here (apt has no opam package without apt-get update); PR 82's P82.v encodes the same
  dynamics as nested `calls` (calls_D_pow, returnsP_*); deriving e from those lemmas is the remaining route.

## T42, 15 Dec (2): reading PR 82's call lemmas (P82.v lines 319-600)
- In PR 82's frame a level-j block 1^(6j+1) 00 is D_word(3j). Halving is `pairsR`: `[10] D(2+n)^(2k)` -> `PL(n)^k`
  (two blocks of one level become one PL word); `returnsP_J/L` turn PL(1+3n)^k back into D(6+3n)^k (the next level)
  but only given `calls (k*(1+2n))` from the tape to the right: each returned block costs 1+2n calls of the lower
  structure, and calls are generated recursively (`calls_blank`: k calls on blank tape make D(0)^(2k); `calls_D_pow`
  carries them across levels; `calls_collision`, `call_defect0/1`, `rule_defect2D` handle odd leftovers, which merge
  with the next level's first block).
- So the one-block bit is the outcome of this nested call budget, not a local residue. Tested simple carry chains
  (odd leftover carried up a level, with three seeds): none deterministic (carry.py).
- Coq 8.20.1 install started from notes/coq-install.md (needs apt-get update first); not needed for the reading above.
  Next step if anyone continues: run Q_dump.v-style dumps of OD2 at phase changes and record, per level, the calls
  budget at its return, which should give e exactly.

## T42, 15 Dec (3): the bit is a carry
carry.py (repo py/carry.py, 2e10 steps, 215 passes): pass starts -1 (carry in) or -2, ends -3 (carry out) or -4;
carry out = (c + carry_in) mod 2 (214/215). Carry flips between levels iff 3 or 5 short blocks between them
(1,2,4 -> unchanged: 37,28,52; 3,5 -> flipped: 50,3). Queued in merge-train patch f07-t42-bit-not-local (2 commits).
Open: phase-start vs pass-start counts off by 1 in 35/288 (pre-pass rewrites headers/junk), top carry, short-block evolution.

## T42, 15 Dec (4): PR 82's engine IS the symbolic phase model (od2-ocaml/)
- OD2.v extracted to OCaml (t42/od2-ocaml/README.md). Engine states at L-empty = our phases.jsonl tapes exactly
  (mirrored; our block 1^(2n+1)00 = D(n); level j = D(3j), header D(3j-1)). 19k fast steps cover all 55 logged phases.
- Natural unit = a ROUND (sweep + return), ~100-300 fast steps; our EDGE sometimes spans 2 rounds (e.g. 5786->6049),
  which explains part of the phase-start/pass-start mismatch.
- Round: MR sweep top->reservoir: MR_pairs ([10] D(3j)^x -> PL(3j-2)^(x//2)), defect rules at junk/leftovers
  (def2 [10]D(a)D(m) eats D(m); def0/def1 turn J/L). Return bottom->top: ML_PL/MJ_PL return PL^k as D(3j+3)^k
  (J) or D(3j+3)^(k-1)+header D(3j+2) (L), costing k(2j-1) calls; calls take 2 reservoir D0 -> 1 D3 (new level 1),
  then when the reservoir is dry, blank calls make D0^2 each (new reservoir). J meeting S(n) gives D(n+1) (carry).
- drv3 tags every macro step with its rule. Stats over 96 rounds (rounds2.py): pairs count x even -> arrival L
  (header), loss 0 or 1; x odd -> arrival J, loss 0 or -1. The remaining bit = merges of adjacent junk D(3j+3)/
  incremented header into the run (junk evolution). Raw steps (only place a halt can occur) happen only at the top
  end and at the bottom when the reservoir runs dry.

## T42, 15 Dec (5): where a halt could happen (od2-ocaml/drv6, drv7)
- Macro rules are proved (PR 813); a halt can only happen in raw o_tm steps. o_tm halts only via B reads 0 with
  0,1,0 to its left (B->C->D->F on 0), i.e. C reading 0 with 1 then 0 next (nearest first).
- To 33,554,432 fast steps (~10^262 cells): 2,979 raw near misses (C reads 0, next cell 1); the deciding third cell is
  always the first cell of an S0 word (2,974: "01 S0 ...", mostly the bottom refill "1001 S0 S2 S3^N") or of a
  "1101" run (5: "0 1 1101 1" = exactly the class where PR 82's partner HALTS at fast step 2,160,351, with the same
  top word D612; drv4p on PD.v). Our extra 1 puts a 1 in the critical cell. No other near-miss context occurs.
- Mutating the first 3 top words by +-1,+-2 at 7,612 episode starts (3,000 fast steps each, drv5): no halt.
- Caveat: OD2's composed-engine soundness for o_tm is not proved (checked vs direct simulation to 9.2M steps);
  VA/VB/VC are scan shortcuts.

## T42, 15 Dec (6): the round map is three local tables (repo engine/roundmap.py, queued as 4th commit)
- Gap = words between level j and j-1 (header h=D(3j-1)/h-1, small D0..D4, hb=D(3j-4), big words X0/X2 whose value
  moves +3 or resets to 5/6/8). Per round: eaten d_j <- (gap above j, x_{j+1}%2) [49 keys]; loss floor(x_j/2)-c'_{j+1}
  <- (x_j%2, x_{j+1}%2, gap above j) [94]; next gap below j+1 <- (gap below j, x_j%2, x_{j-1}%2) [91]. To 300k fast
  steps (457 rounds, levels 64, counts 1e22) no key has two outcomes; learned on 197 rounds, predicts all later seen
  keys (~11k cases each). Missing: ends (bottom: level 1/reservoir from calls; top: new levels), then iterate.
- Logs: ./rules 300000 full is 250 MB (keep in /tmp). Coq switch coq820 present on this machine; busycoq BB6 verify
  built in /tmp/bt/verify.

## T42, 15 Dec (7): bottom end (analysis/extra_calls.py, on ./rules 120000 full)
- New level 1 = floor(R/2) or one less; new reservoir R' = 2(C - c'_1) where C = calls in the return.
- Calls in the return segment of level j (from its first PL return to level j+1's) = k_j(2j-1) + extra, and
  extra = alpha + beta*j per key (gap above j, x_j%2, x_{j+1}%2), e.g. ('h 0',*,*) -> 2j, ('h',1,1) -> 2j+1,
  ('h 0 3 hb',0,1) -> 4j-2; exceptions are +1 at small j (2-4), likely the segment where the reservoir runs dry.
- Next: fit alpha/beta table, the dry-segment +1, then the top end (new levels, top words, carry into top level).
- Top end (15 Dec): above the highest level with >= 2 blocks sits a "top zone" of single headers/blocks of levels
  J+1, J+2 (offsets +2,+5,+6 from 3J), small words (0-10) and sometimes a D0^2. 410 distinct top zones in 457 rounds
  to 300k fast steps: this is where the chaos lives. Next idea: extend roundmap's level detection to levels with
  0 or 1 blocks (headers as markers) and see whether the same three tables cover the top zone.
