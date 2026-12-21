# Draft busycoq PR descriptions (gathered 2026-11-16)

None of these have been opened upstream. Six branches exist on the fork https://github.com/fractal-geometry-explorer/busycoq, each one commit on BB6 33209bc. Four machines have a written PR draft: three in the [submissions doc](https://claude.ai/artifact/A1W56RZn4fgFRsYM2vwZFJ) ("busycoq submissions: branches and draft PR descriptions", written 14 Nov) and one in busycoq-submit/32641/PR-draft.md. The two halting machines had only their branch's commit message; drafts for them were written on 16 Nov from the branches' files and are marked as new. Drafts and commit messages are quoted verbatim (Co-Authored-By / Claude-Session trailers dropped). The submissions doc also has general notes (skipped machines, how to publish, amending the commit author) not repeated here.

| Machine | Kind | Draft |
|---|---|---|
| 1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC--- | nonhalt | expanded PR draft (16 Nov) + commit message |
| 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC | nonhalt | full PR draft (submissions doc) + commit message |
| 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA | nonhalt | full PR draft (submissions doc) + commit message |
| 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA | nonhalt | full PR draft (submissions doc) + commit message |
| 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE--- | halt | new PR draft (16 Nov) + commit message |
| 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE--- | halt | new PR draft (16 Nov) + commit message |

---

## 1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-nonhalt-1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH

Files: verify/M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH.v 

### PR draft (expanded 16 Nov 2026 from the branch's file and the earlier draft; the original short draft is still in busycoq-submit/32641/PR-draft.md)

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

### Commit message

```text
Prove 1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC--- nonhalting (bouncer with a fixed far end)

After 16,730,681,219 steps the tape is 0^inf A> 0 P^7 X 0^inf with
P = 1010001000100 and a fixed 222,182-cell stretch X; each period adds one P.
One self-contained file: a block macro simulator (32-cell blocks, transition
table filled in during the run) reaches the cycle, and the period is three
shift rules plus two finite excursions into X. No tape data in the file.
Checked in about 14 minutes with Coq 8.18 when native_compute falls back to
the VM; Print Assumptions: closed under the global context.
```

---

## 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-nonhalt-1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC

Files: verify/M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC.v verify/OpaqueBlocks.v 

### PR draft (verbatim from the [submissions doc](https://claude.ai/artifact/A1W56RZn4fgFRsYM2vwZFJ), section "Draft PR: 36670")

Title: Prove 1RB0LF\_1LC0LA\_1RA0RD\_---1RE\_1LA1RC\_0LB0RC nonhalting

```text
This adds a nonhalting proof for the BB(6) holdout
1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC (bbchallenge id 36670).

Behaviour. Each time state C steps onto a new cell at the left end, the tape is

    C> 010 (01)^a 000 (01)^b T

with a short tail T of runs of 01 separated by 000, 11 or 00001000. One round
trip takes 3 pairs from a, adds at least 3 to b and rewrites T. T runs through
one of four cycles, of 22, 15, 16 and 9 round trips. When a is used up, the left
end is rebuilt, b becomes the new a, and after at most 147 round trips T is in
one of the four cycles again, with the first run of the old tail as the new b.

Proof. verify/OpaqueBlocks.v (668 lines) is a small reflective checker for tapes
of the form cells w^k cells w^j cells, with k and j unknown. It runs the machine
on a list of tokens and never opens a block: a block is crossed by a shift rule
that is found and checked on the spot on a window of one copy of w, or moved one
cell aside by (c w)^n c = c (w c)^n. Its theorem nonhalt_of_cert says: if every
template of a list goes to a template of the list in one round trip (first block
one shorter, second block longer), and from an empty first block comes back to
a template within N round trips with k' + j' >= j, then a machine that reaches a
template with k + j >= N never halts. Nothing in the file is specific to this
machine.

verify/M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC.v (58 lines) holds the only
data: four seed tapes, one per cycle, with the period of each. The 62 templates
are computed from the seeds, and N = 147. The run from blank tape reaches the
first template with k = 38, j = 164 after 1,277,432 steps.

Checking. Coq 8.20.1. OpaqueBlocks.v compiles in about 1.5 s and the machine
file in about 23 s (two vm_compute calls: the certificate, 21 s, and the run from
blank tape). Print Assumptions nonhalt: Closed under the global context.

The machine 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA is the same table started
in another state and is proved with the same checker and seeds in a companion
PR.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

Note for you: this PR and the next one both add the identical `OpaqueBlocks.v`. If you would rather send one PR, the two machine files and the checker fit together in a single branch without change.

### Commit message

```text
Prove 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC nonhalting (opaque-block certificate)
```

---

## 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-nonhalt-1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA

Files: verify/M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.v verify/OpaqueBlocks.v 

### PR draft (verbatim from the [submissions doc](https://claude.ai/artifact/A1W56RZn4fgFRsYM2vwZFJ), section "Draft PR: 11019", as of 16 Nov 01:06 UTC)

Title: Prove 1RB0RD\_1RC0LF\_1LA0LB\_---1RE\_1LB1RA\_0LC0RA nonhalting

```text
This adds a nonhalting proof for the BB(6) holdout
1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA (bbchallenge id 11019).

Behaviour. Each time state A steps onto a new cell at the left end, the tape is

    A> 010 (01)^a 000 (01)^b T

with a short tail T of runs of 01 separated by 000, 11 or 00001000. One round
trip takes 3 pairs from a, adds at least 3 to b and rewrites T. T runs through
one of four cycles, of 22, 15, 16 and 9 round trips. When a is used up, the left
end is rebuilt, b becomes the new a, and after at most 147 round trips T is in
one of the four cycles again, with the first run of the old tail as the new b.

This machine is the transition table of 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC
started in another state (its states A, B, C are that machine's B, C, A). The
two runs from blank tape are different, but they fall into the same four cycles,
so the certificate is the same.

Proof. verify/OpaqueBlocks.v (668 lines) is a small reflective checker for tapes
of the form cells w^k cells w^j cells, with k and j unknown. It runs the machine
on a list of tokens and never opens a block: a block is crossed by a shift rule
that is found and checked on the spot on a window of one copy of w, or moved one
cell aside by (c w)^n c = c (w c)^n. Its theorem nonhalt_of_cert says: if every
template of a list goes to a template of the list in one round trip (first block
one shorter, second block longer), and from an empty first block comes back to
a template within N round trips with k' + j' >= j, then a machine that reaches a
template with k + j >= N never halts.

verify/M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.v (59 lines) holds the only
data: four seed tapes, one per cycle, with the period of each. The 62 templates
are computed from the seeds, and N = 147. The run from blank tape reaches
template 32 with k = 36, j = 113 after 688,518 steps.

Two more machines. Eqv_v2.v proves TM58.eqv and TM357.eqv: the machines
1LB1RE_1RC0LD_1LE0LB_0LC0RE_1RB0RF_---1RA and 1LB0LC_1RC0RE_1RA0LD_0LA0RB_---1RF_1LC1RB
halt iff this one does. With this proof, ~ halts TM58.tm c0 and
~ halts TM357.tm c0 follow in one line each (checked, closed under the global
context).

Checking. Coq 8.20.1. OpaqueBlocks.v compiles in about 1.5 s and the machine
file in about 23 s. Print Assumptions nonhalt: Closed under the global context.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

Note for you: the TM58 and TM357 lines are now checked (16 November 2026). Combining the two equivalence lemmas of busycoq's merged `Eqv_v2.v` with this proof gives both nonhalting theorems with no axioms, in about a second. The check file is `busycoq-submit/Eqv11019.v`; it is not on the branch, since it would have to repeat part of `Eqv_v2.v`.

### Commit message

```text
Prove 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA nonhalting (opaque-block certificate)
```

---

## 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-nonhalt-1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_HHH1LA

Files: verify/M_1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_HHH1LA.v 

### PR draft (verbatim from the [submissions doc](https://claude.ai/artifact/A1W56RZn4fgFRsYM2vwZFJ), section "Draft PR: 65826")

Title: Prove 1RB0RC\_0RC1RC\_0LD0RA\_1LE0LF\_0LA1LC\_---1LA nonhalting

```text
This adds a nonhalting proof for the BB(6) holdout
1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA (bbchallenge id 65826), in one
self-contained file, verify/M_1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_HHH1LA.v.

Statement. Let

    Cyc r = E> 0 (1011001)^59 1011 00000 1101100110110 (011)^16 001101100110 (011)^r

(blank on both sides, the head on the first cell written). Then

    reach : c0 -->* Cyc 16797709
    grow  : forall x, Cyc (65 + 2 x) -->+ Cyc (65 + 2 (x + 160521464))

and nonhalt follows by progress_nonhalt_simple. One period of this cycle is
about 116 million arrivals at the left end and 6.5e17 machine steps, so it can
only be checked symbolically.

Proof. Part 1 of the file (about 1,380 lines) is a verified symbolic executor.
A configuration is two lists of tokens, a token being a cell or a block w^n
with n = c + a x, x a free variable and the numbers in binary (N). One move is
a shift rule from a table, one machine step, or, when state E arrives at the
left end, a cycle rule applied many times at once. Its soundness theorem
run_sound says that a run of the executor is a run of the machine for every
value of the variables. The choices the executor makes are not trusted; every
case is covered by the proof. Nothing in Part 1 is specific to this machine.

Part 2 (about 235 lines) is the machine: 31 shift rules, each checked by
simulating the machine on its window; 12 cycle rules, each checked by a run of
the executor without cycle rules; and the two long runs, reach (5,037,044
moves) and grow (5,581,714 moves, with x free).

Checking. Coq 8.20.1, about 49 s in all: 23 s for the soundness proof, 12 s and
14 s for the two runs by vm_compute. Print Assumptions nonhalt: Closed under the
global context.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

Note for you: this one is long because the machine has no short description that I could find. The cycle passes through three kinds of phases and 24 long jumps, and the 12 cycle rules are the hardcoded data (about 190 lines). The executor could instead go into its own file if the maintainer prefers a shared library.

### Commit message

```text
Prove 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA nonhalting (verified symbolic executor)
```

---

## 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-halt-1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1REHHH

Files: verify/M_1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1REHHH.v verify/VisitLaw2.v 

### PR draft (new, written 16 Nov 2026 from the branch's files; not in the submissions doc)

Title: Prove 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE--- halts

```text
This adds a halting proof for the BB(6) holdout
1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE--- (bbchallenge id 32161).

Behaviour. After 6 steps the tape is 0^inf A> 1 0 0 s with s = 1 0^inf. From
then on the machine works in rounds: each round puts 1 0 in front of the stream
and sends one "visit" into it. A visit enters the stream from the left (in state
C, form V, or in state F, form W) and comes back in state A two cells further
left, with the stream rewritten by

    visit(0 x)    = 1 x
    visit(100 x)  = 000 visit(x)
    visit(110 x)  = 000 visit(x)          (form V)
    visit(1010 x) = 1010 visit(visit(x))  (form W, then form V)

and a visit that meets 1011 halts. This is the rewriting system of upstream PR 59
(and of the wiki's Beaver Math Olympiad problem 10, first table): the doubling
clause for 1010 makes the visits behave like a binary counter, so about 2^(r/2)
visits pass through the stream in round r. Round 161,211 meets 1011.

Proof. verify/VisitLaw2.v (1,708 lines) is the checker of PR 59, made independent
of the machine (the visit law is a section parameter) and extended to machines
whose visits come in two forms. The computation and its correctness proof are
PR 59's, with one addition: since only form V is asked to obey the rule for 110,
the checker rejects any word in which the cells behind a 1010 start with 11, so
that a visit of form W never meets 110 (and the soundness proof covers this).
Its theorem halts_of_check says: if a machine's visits obey the law, and
check n = true, then the machine halts from blank tape. check_ok : check 161210 =
true is the only computation (vm_cast_no_check). It tracks counts as 2^e - c, so
the 161,210 rounds are about 1.65e10 token reads, not 2^80605 visits.

verify/M_1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1REHHH.v (91 lines) holds no data. Its lemmas prove each
rule of the law for both forms by running the machine on symbolic tapes (forall
x l), plus the start (6 steps) and one round. In this machine a visit of form W to 110 does something else (1100 s -> 1010 v(s)), which is why the checker needs the guard above.

Checking. Coq 8.20.1. VisitLaw2.v compiles in about 14 min 40 s, almost all of it
check_ok; the machine file compiles in about 3 s. Print Assumptions halts:
Closed under the global context.

The machine 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE--- differs in one transition (E1) and is
proved with the same VisitLaw2.v in a companion PR.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

Note for you: this PR and the companion one both add the identical `VisitLaw2.v`, so they could go in as one PR. `VisitLaw2.v` copies most of PR 59's checker (credited in its header), and PR 59 is still open upstream; if it merges first, `VisitLaw2.v` could shrink to a change to that file. The step count to the halt (computed as about 6.3·10^24266 to 1.08·10^24267) comes from a separate C program and is not part of the proof, so I left it out of the text.

### Commit message

```text
Prove 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE--- halts (visit law with two forms of visit)
```

---

## 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-halt-1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1REHHH

Files: verify/M_1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1REHHH.v verify/VisitLaw2.v 

### PR draft (new, written 16 Nov 2026 from the branch's files; not in the submissions doc)

Title: Prove 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE--- halts

```text
This adds a halting proof for the BB(6) holdout
1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE--- (bbchallenge id 60498).

Behaviour. After 6 steps the tape is 0^inf A> 1 0 0 s with s = 1 0^inf. From
then on the machine works in rounds: each round puts 1 0 in front of the stream
and sends one "visit" into it. A visit enters the stream from the left (in state
C, form V, or in state F, form W) and comes back in state A two cells further
left, with the stream rewritten by

    visit(0 x)    = 1 x
    visit(100 x)  = 000 visit(x)
    visit(110 x)  = 000 visit(x)          (form V)
    visit(1010 x) = 1010 visit(visit(x))  (form W, then form V)

and a visit that meets 1011 halts. This is the rewriting system of upstream PR 59
(and of the wiki's Beaver Math Olympiad problem 10, first table): the doubling
clause for 1010 makes the visits behave like a binary counter, so about 2^(r/2)
visits pass through the stream in round r. Round 161,211 meets 1011.

Proof. verify/VisitLaw2.v (1,708 lines) is the checker of PR 59, made independent
of the machine (the visit law is a section parameter) and extended to machines
whose visits come in two forms. The computation and its correctness proof are
PR 59's, with one addition: since only form V is asked to obey the rule for 110,
the checker rejects any word in which the cells behind a 1010 start with 11, so
that a visit of form W never meets 110 (and the soundness proof covers this).
Its theorem halts_of_check says: if a machine's visits obey the law, and
check n = true, then the machine halts from blank tape. check_ok : check 161210 =
true is the only computation (vm_cast_no_check). It tracks counts as 2^e - c, so
the 161,210 rounds are about 1.65e10 token reads, not 2^80605 visits.

verify/M_1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1REHHH.v (91 lines) holds no data. Its lemmas prove each
rule of the law for both forms by running the machine on symbolic tapes (forall
x l), plus the start (6 steps) and one round. In this machine form W also obeys the rule for 110, so the guard is not needed here, but the checker is shared.

Checking. Coq 8.20.1. VisitLaw2.v compiles in about 14 min 40 s, almost all of it
check_ok; the machine file compiles in about 3 s. Print Assumptions halts:
Closed under the global context.

The machine 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE--- differs in one transition (E1) and is
proved with the same VisitLaw2.v in a companion PR.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

Note for you: this PR and the companion one both add the identical `VisitLaw2.v`, so they could go in as one PR. `VisitLaw2.v` copies most of PR 59's checker (credited in its header), and PR 59 is still open upstream; if it merges first, `VisitLaw2.v` could shrink to a change to that file. The step count to the halt (computed as about 5.9·10^24266 to 9.2·10^24266) comes from a separate C program and is not part of the proof, so I left it out of the text.

### Commit message

```text
Prove 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE--- halts (visit law with two forms of visit)
```

