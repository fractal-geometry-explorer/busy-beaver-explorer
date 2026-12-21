# Notes: 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD (agent m06, 9 Dec 2026)

## Representation (found)
- At each F-at-left-end event the tape is F>0 followed by 3-cell units P=111, Q=110 only (verified to 2e7 steps).
  Write P=1,Q=0: word w = 0 (10)^n c (10)^m tail. In runs: 1^{3k+2} 0 = P^k Q.
- One sweep S: |S(w)| = |w|+1 (lo moves 3 cells left).
- Right pass (state C at first cell of a 2-cell pair): C>11 => 10 C> (4 steps), C>10 => 00 C> (2 steps), C>0 => 1LD turn.
  So it stops at the first even-k run (other than the leading k=0 run); block (10)^n is all k=1, odd.
- The wall c behaves like a COUNTER (LSB at the left, next to the block): low bits period 4,8,16 sweeps.
  Overflow (no even run in c) lets the right pass go through the old block: the "wall jump" at 6.9e7.

## KEY FINDING (m06): the wall is a binary counter in Manchester code
- Word after the block: c = 2-bit low part + pairs; digit 1 = "01" (QP), digit 0 = "10" (PQ = the background word).
  LSB at the left. Value +1 per 4 sweeps (low 2 bits in the prefix + sweep parity).
- The old block (10)^m = m zero digits of the counter. "Eating" the old block = counter bit length growing.
  m: 1461->1455 in 2e10 steps = 6 doublings of the counter value. Overflow needs ~4*2^m sweeps: unreachable.
- Before 6.9e7 the counter sat next to the tail; its overflow made the "wall jump": new counter at the left with
  capacity = the old growing block. => tower-like phases.  Scripts: /tmp/m06/{sweep.py,iter.py,ks.c} (to copy).

## Exact sweep rules (verified on 400 random instances, py rules4.py), units P=111 (1), Q=110 (0)
 S0: 0(10)^n 00  D          -> 0(10)^n 110 D               16n+21 steps
 S1: 0(10)^n 110 D          -> 0(10)^{n+1} 01 D            16n+41
 S2: 0(10)^n 01  D          -> 0(10)^n 111 D               16n+21
 S3: 0(10)^n 111 (01)^k 10 R -> 0(10)^{n+1} 00 (10)^k 01 R  16n+61+16k
 => counter step: 0(10)^n 00 enc(d) R -> 0(10)^{n+2} 00 enc(d+1) R in 64n+176+16k (k = trailing 1s), digit1=01=QP, digit0=10=PQ
 Block crossings: C over 111011 -> 100010 (10 steps); F (reading 1) left over 100010 -> 111110 (6 steps).
## Phases (top of counter not Manchester): phase1 sweeps 14..2956, tail-carry at 908; phase2 from 2957:
 (10)^1471 1100 (10)^7 11100[3]; analog m (replace 1471): m=0: tail-carry ev3069, rebuild ev11261 -> (10)^5630 111000 (10)^7 1100[12]
 m=1: 6139 / 22523 -> (10)^11261 110001 (10)^8 1100[12]; m=2: 12279 / 45047 -> (10)^22523 11001011 (10)^8 1100[12]
 rebuild sweep is quadratic (inner bouncer), e.g. 3.5e7 steps at sweep 2956.

## Done (patch delivered)
- lean/Counter.lean: s0..s3, counter_step (kernel, ALL CHECKED). c/counter.c: 70,584 sweeps (2958..73541, 2e10 steps) follow rules.
- Phase-3 analogs (N=0): S=111000: top events at sweeps 12285, 77821 (no rebuild by 2.4e10 steps), no halt.
- Extrapolation: next real top event sweep ~10^446.3 (~10^893.5 steps), rebuild ~10^894.6 steps.
- Odds: route proof, outlook unlikely, target regular. Open: rule of top events, halts_iff.
- Patch: /mnt/project-files/merge-train/incoming/decode-first-1RB---_0RC0LA_1LE0RF.patch
