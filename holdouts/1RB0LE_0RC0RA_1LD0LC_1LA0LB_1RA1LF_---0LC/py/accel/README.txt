Trusted (C++/Python) tools used for the levels above the first left-end event. Not part of any Lean proof.

  sim.py, run1.py, ev.py  direct simulation of one "carry into L" event (ev.event(L, m, n): L, all-ones counter of
                          m units, wall n; returns the next phase-R configuration)
  acc.cpp                 hierarchical memoized iteration of the event map on L (g++ -O2 -o acc acc.cpp);
                          `ODD=1 ./acc 8 < Lp24.txt` iterates odd-counter events on L1 until a special (S) event;
                          `JUMP=1 ./acc 8 < P2.txt` iterates the jump map J on a P region; MEMCAP=<bytes> bounds memory
  jmap.py                 jump(P, "100000010111", nb=2): one jump into P, direct simulation (the reference for acc JUMP)
  chain.py                J-iteration, then the S event, then the next P (python3 chain.py P3.txt 3)
  Lp24.txt                L1 = P (1^9 0 1 0)^24 Q, the left part after S1
  L1end.txt               L just before S2 (after 2,266,846,918 events)
  P2.txt, P2end.txt       P after S2 (406 cells), and after 170,793,835 jumps, just before S3 (446 cells)
  P3.txt                  P after S3 (460 cells)
  P4.txt                  P after S4 (500 cells), after 2,048,289,505 jumps on P3
  jhunt.cpp               the acc.cpp JUMP memo with longrun checkpoints ($LR_CKPT/state.txt): J until a special jump,
                          then the S event by direct simulation (twice, with different blocks, counters and walls) and
                          the next P; repeats level after level (LR_CKPT=. ./jhunt P4.txt 4)
  P5.txt                  P after S5 (526 cells), after 1,018,741,077 jumps on P4
  rdirect.cpp, rorbacc.cpp  the carry region R from Q with B^inf to its left, every jump replaced by its return
                          (lean/Jump.lean `jump`): direct, and with the memo (./rorbacc 25 600: 25 jumps, about 40 s)
  P6.txt                  P after S6 (546 cells), after 2,860,203,590 jumps on P5
  P7.txt                  P after S7 (566 cells), after 13,354,778,653 jumps on P6
  P8.txt                  P after S8 (601 cells), after 40,057,703,509 jumps on P7
  P9.txt                  P after S9 (616 cells), after 73,225,819,064 jumps on P8
  P10.txt                 P after S10 (630 cells), after 14,859,736,878 jumps on P9
  P11.txt                 P after S11 (652 cells), after 607,379,766,601 jumps on P10
