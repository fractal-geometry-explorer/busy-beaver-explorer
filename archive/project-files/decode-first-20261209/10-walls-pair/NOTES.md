# 10-walls-pair notes (M1 = 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD, M2 = 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF)
Worktree /home/user/wt/m11 (branch decode-first/m11). Reference decode of M = 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC is commit 88f7cfc1 (branch decode-first/m01).

## Key finding 1 (table relations, exact, ren.py)
- M2 = M exactly, renamed (M2 letter X = M letter X-1: M2 B=M A, C=B, D=C, E=D, F=E, A=F); M2 is M's table started in M's state F.
- M1 with C<->D swapped = 1RB1LD_1RD---_1RE0LD_1LC1LD_1RF0RE_1RA0RC = M with ONE transition changed: B0 1LC -> 1RD (M naming).
  B0 (M naming) is reached only via F@0 A@0 B@0 (three 0s read going right): in 1e8 steps used 318x (M1), 351x (M) -- the right end of the tape.
- So all three share M's ray model: flights E@1,E@0,F@1,C@0 right; D@0,C@1 left (M naming); wall table identical except where B0 fires.
## Simulator
- rs.cpp = M's raysim with env RTM (table in M naming), RSTART. ls.c = leftsnaps same. Sweep snapshots identical for 3e8 steps for M-from-F (M2) and M1'.
- 1e10 steps: M2: 52524 sweeps, hi 4375, 327 walls, no halt. M1: 53693 sweeps, hi 6305, 703 walls, no halt.
- Low levels differ between the three: M1 sweep 32768: walls '31:0 32877:0 9:0 16:1 8187:1 26:0 8189:0 16:1 37:1 4093:1 1:1 1:1 13:1 90:0 2082:1 ... 1011:1' = blocks S, S/4, S/4, S/8, S/16, S/32 (the halving ladder).
  M2 sweep 32768: '11:0 32809:0 9:0 4:1 8207:1 38:0 120:1 15:1 11114:0 ...'

## Progress 05:55
- Lean (kernel, ALL CHECKED both): lean/Rays.lean from py/rays.py (shared script; 28 thms: flights, 19 wall rules, right_end_*, enter_*, halt_000/halt_0000, real state names).
  M1 wall table = M's except 0000 met in E: back in 23 steps (M: 21). M2's = M's.
- lean/Sweeps*.lean from py/sweeps.py (shared, params per machine): M1 period 32, up to 4 long blocks: 26/32 classes (carries 3,6,11,19,22,27) -> Sweeps1-4.lean (2.7MB split <800KB each, check 30 s).
  M2 period 32, up to 2 blocks: 18/32 classes -> Sweeps.lean 584KB.
  Snapshots: raysim TM 1100000000 1 | head -16032 | sweeps.py 16001 32
- c/raysim.cpp (takes real TNF as argv[1]), c/leftsnaps.c, py/check_raysim.py: SAME at 1e9 for both (16826 / 16597 snapshots).
- Periods of the low-level clusters (per.py on 'depth' output, 3e10 steps): M1: cluster after block1 p8, blocks2-3 p16, block4 p32, block5 p128. M2: block1 p8, block2 p32, block3 none.
- M1 ladder at sweep 2^20: blocks S, S/4, S/4, S/8, S/16(+), S/32, then 0.0234S, 0.0098S ... (all lengths double per doubling of S far into the tape).
- 1e13 stats: M1 0 turns at 1100, 0 near misses (C-on-1 reflections have distance to next 00 only 2,4,6,8 or >9; never odd!). M2: 2 turns at 1100 (sweeps 62, 25747), 2 near misses (safe phase), odd distances occur.
- 1e13: M1 1,705,578 sweeps hi 64605 walls 8115; M2 1,678,672 sweeps hi 22180 walls 3354. No halt.

## 06:35
- M1 1e15 run was too slow (>35 min; more walls than M); killed. Reached sweep 2^23 at step 241,838,916,190,617 (lo -16,777,215 hi 311,346, 34,568 walls), stderr empty: NO turn on 1100, NO near miss, no halt to 2.4e14.
- raysim now stops on SIGTERM and prints END. M2 run: timeout 1300 s to 1e15 (in progress).
- Docs drafts: /tmp/w/docs (m1_readme.md, m2_readme.md, status_update.py, readme_update.py) copied here.

## Delivered (07:05)
- M2 1e15: 18 min, 16,739,224 sweeps, lo -33,478,448 hi 134,420, 39,130 walls, interiorA0 0, pre1100 2 (sweeps 62, 25747), near3 2 (safe).
- Commit 6b778396 on decode-first/m11; patch /mnt/project-files/merge-train/incoming/decode-first-10-walls-pair.patch (3.6 MB, mostly Sweeps*.lean); line appended to merge-train README.
- Odds: M1 neither/probably-halts-unreachable log10 -0.5 (~0.007 halts/doubling); M2 neither/probably-halts-unreachable log10 0 (~0.03/doubling, p_hunt 0.1 to 1e17).
- Open lead for M1: never a turn on 1100; distance from D-on-1 reflection to next 00 never odd (<=9). Invariant could give a non-halting proof.
