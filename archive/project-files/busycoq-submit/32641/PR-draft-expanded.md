Title: Prove 1RB0RC\_1LA0LD\_1RB0RD\_1LE0RF\_0LB0RB\_1RC--- nonhalting

```text
This adds a nonhalting proof for the BB(6) holdout
1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC--- (bbchallenge id 32641), in one
self-contained file, verify/M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH.v
(426 lines).

Behaviour. After 16,730,681,219 steps from blank tape the machine is a bouncer
with a fixed far end. With the 13-cell block P = 1010001000100, let

    Cyc X k = 0^inf A> 0 P^k X 0^inf

where X is a fixed stretch of 222,182 cells. The run reaches Cyc X 7, and one
period takes Cyc X (n+1) to Cyc X (n+2): the head sweeps right over the P blocks
(leaving each P as P1 = 1000100101010, read right to left), makes an excursion of 1,517,479 steps
into X, sweeps back left (rewriting each P1 as P2 = 1000100010010), turns at the
left end, sweeps right again, makes a second excursion of 1,511,551 steps into X,
and sweeps back. A rotation identity (1 0 P2^n = P^n 1 0) shows that the blocks
are P again, and the two excursions leave X as it was with one more P in front.
So the tape grows by 13 cells per period and the far end never changes.

Proof. nonhalt follows by multistep_nonhalt and progress_nonhalt_simple from two
theorems.

- period : excs X = true -> forall n, Cyc X (S n) -->+ Cyc X (S (S n)).
  The sweeps are three shift rules (sweep1, sweep2, rotate), each proved for one
  block by execute and for P^n by induction on n. excs X is a finite check: it
  runs the machine for n1 = 1,517,479 steps on a window holding 1 B> X and 32
  blank cells, requires the head to end in state E facing left, then runs
  n2 = 1,511,551 steps from 0 1 1 B> (what the first run left), and requires the
  result to equal P X. A run inside a window is a run of the machine whatever
  lies outside it (wrun_ok).

- The run from blank tape. A block macro simulator (mrun) cuts the tape into
  32-cell blocks and moves the head across one block at a time. What a block does
  to the head (exit side, new contents, new state) is computed by direct
  simulation the first time a (state, side, block) triple is met and stored in a
  table (FMapPositive). Soundness (mrun_ok) needs only that every table entry
  agrees with direct simulation, which look_ok maintains. After
  N = 522,833,539 block crossings the simulator is at a configuration that check
  accepts: blank on the left, state A facing left, P^7 on the right, and then a
  stretch X that passes excs. check_ok turns this into c0 -->* Cyc X 7 with
  excs X = true.

final_ok : check final = true, by native_cast_no_check, is the only
computation, and it covers both the run from blank tape and excs. No tape data is
written in the file: only the machine and the numbers N, n1 and n2. X is read off
the end of the run rather than written out.

Checking. Coq 8.18.0. The native compiler was not available here, so
native_cast_no_check fell back to the VM: a clean build of the file, after the
busycoq core, took about 14 minutes, almost all of it final_ok. Native timing was
not measured. Print Assumptions nonhalt: Closed under the global context.
Changing N by one makes final_ok fail.

The same argument (gap-word rewriting, period block 2443) appears in an informal
proof posted on the bbchallenge Discord in November 2026; this file is an
independent machine-checked version of it.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

Note for you: the timing is from Coq 8.18 with the VM fallback; upstream uses Coq 8.20.1 with the native compiler, so a reviewer's build should be faster, but I couldn't measure it (opam is blocked in this environment). Before opening the PR, it's worth checking upstream's latest BB6 branch for this machine: the branch was built on the fork's copy of BB6 from 12 Nov, and the maintainer closes PRs for machines he has already proved. The commit is authored as "Claude", so amend the author if you want it under your name.
