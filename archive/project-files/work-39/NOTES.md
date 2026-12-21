# Item 39 — 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD--- ratio invariant (notes)

Base: patch merge-train/incoming/sweeps-10681.patch (py/sweeps.py, lean/Sweeps.lean). Scripts here are run from
holdouts/<machine>/py (they import sweeps).

Coding in the simulator: frame = L->R turn (state E, window 10); queue = ahead side as gap runs.

Findings:
- Bounce (right sweep turns before end of input) is necessary for halting. None in the run to 9e11.
- Y(a,b) = 1 2^a 1^b 2: bounce one event later iff a even and b small vs a (b <~ a/2); odd a none (a<=29).
- E3 = 1^x 2^y 3 1^z 2 1 2, y odd: bounce in the next pass iff x >= 2z+3 (race: front -2/cycle, after-3 run -1/cycle).
  y even: only z in {1,3,7} for x up to 39.
- Near misses in the run: queue reduced to a single block "2 1^N 2" at phase ends (first gap 2 instead of 1).
- One cycle on general queues (onecyc.py): front run -2; next run +3 (if followed by 2) or +1 (if followed by 3)
  with the run after the 3 -1 and the last run +3; but with other parities the work point jumps right and part of
  the queue is absorbed into the stack (e.g. 1^20 2 1^30 2 1^40 2 1^5 2 -> queue 1^39 2 1^8 2).
- symsim.py: symbolic run lengths for sweeps.Sim (affine forms, splits on residues). One cycle, all lengths:
    1^a 2 1^b 2            -> 1^(a-2) 2 1^(b+3) 2
    1^a 2 1^b 3 1^c 2 1^d 2 -> 1^(a-2) 2 1^(b+1) 3 1^(c-1) 2 1^(d+3) 2
    1^a 2 1^b 2 1^c 2 1^d 2 -> work point jumps: stack gets 1^(b+2) 0 1^(a-2) 2 1, queue 1^(c-1) 2 1^(d+3) 2
    1^a 2^y 1^b 2: y odd -> 1^(a-2) 2 1^(b+3y'+3)... (y=2y'+1); y even -> jump.
  Rule of thumb: the work point is the last 1-run the sweep enters in state F0 (where it writes 00).
- symev.py: symbolic event map with phase jumps (trusted: phase uniformity is checked on two cycles, not proved;
  signs of mixed forms decided by sampling under the constraints). Results:
    X:  1^x 2, x=2x'   -> 1 2^x' 3 1^(3x'-3) 2 1 2 ;  x=2x'+1 -> 1 2^x' 1^(3x'+3) 2
    Y:  1 2^a 1^b 2:  a=2a'+1 -> 1^(3a'+b+6) 2 ; a,b even -> 1^(3a'+1) 2^b' 1^(3b'+3) 2 ; a even, b odd -> 1^(3a'+1) 2^(b'+1) 3 1^(3b') 2 1 2
    E3: 1^x 2^y 3 1^z 2 1 2: case tree splits z mod 2 again and again (unbounded 2-adic recursion inside one event),
        with race conditions such as -x + 81 z' + 33 > 0 on the deeper branches.
  So the event map is an unbounded recursion; an invariant has to handle it (not a finite case table).
- ratio.py: simple "every inner 1-run >= leading run" fails on non-bouncing trajectories (e.g. 1^1034 3 1^714 2 1^37 2
  from X(42) does not bounce). Race conditions are shape-specific.
- Shape 1^x 3 1^z 2 1^w 2: bounce only for z in {1,3,7,...} (= 2^k - 1, all trailing ones) with x above a threshold
  growing with k (z=3: x>=24..28; z=7: x>=36..40). Matches the 2-adic recursion seen in symev: bounce needs the
  recursion to run through all of z, i.e. z small or z = 2^k - 1 (+ small multiple of 2^k) against a huge x.
- Next idea: closed form of the E3 / 1^x 3 1^z ... recursion by depth t = trailing ones of z; no-bounce condition
  per depth is x < c_t * z' + d_t with c_t ~ 9^t / 2^t growth; then propagate to the next event's runs.
