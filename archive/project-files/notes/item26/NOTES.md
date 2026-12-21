# Item 26 (brainstorm-50-dec14): PR 48's call view on the T45 clock table — state 14 Dec 2026

Machine 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE (and its two renamings, same table).
Patch queued: /mnt/project-files/merge-train/incoming/t45-letters.patch (README section "Letters and calls",
lean/Letters.lean, py/letters/*, recent.d/2026-12-14-t45-letters.json).

Done
- B-call (enter B, return E one cell left). P-step = 2 B-calls + 10 steps (Lean pstep_of_bcalls).
- Letters D_j^x = 1 x 1^(2j-1) 0: phase 1 absorbs; phase 0 passes 2^(j-1) B-calls (Lean letter_true /
  letter_false for all j, via tick; J (i+1) = Dl (i+1) true).
- Every word at left-end visits to 4e127: letters (j<=7) + end <= 69 cells "1101010110101(001)^m".
- Exact capacity with overflow (cap.py N2): N(D_j^x R) = x + 2 floor(N(R)/m) + (2 if N(R) mod m == m-1 else 0),
  m=2^(j-1); N(end) by simulation. Matches plain-run B-call counts; visits per phase = bitlen(N2) exactly,
  22 phases from step 968 to 1e104. Overflow: letter whose last sub-call returns C returns E and becomes
  H_j = 1^(2j)01, which absorbs one more B, next returns C. Event table: events.py (see README).

Open (next steps)
- After the phase end (first C at the left), letters turn into objects (1010 + C -> returns E, becomes
  1101; 0101, 011101, 010101, 111101, 110101 ...) that answer B, E, A calls (tree.py). Need the full table of
  these objects for all j, then a phase engine on letter words, then a closed shape (PR 48 Good) + potentials.
- Halt only via C on 1 with 1 on the left, so it lives in the C/E/A protocol.
Scripts here: call.py hub.py tree.py parse.py cap.py ncheck.py pend2.py ptrace.py cross.py xlog.c redge.c snap.c

Update (later 14 Dec)
- C loggers: evc.c (call events per phase), sigc.c STEPS [WORD 1] (cleanup sequences per boundary; synthetic one
  phase from a word), sigan.py (tabulate). Compile into /tmp/w (mount noexec). 6.7e8 steps in 5 s.
- Cleanup values: c f a^s -> v=2s-2; c (fag)^r -> 2r-1; c (fag)^r fa -> 2r. Size-1 letter: v' = floor(v/2)+1,
  content 0101 if v odd else 1101 (u=v-2: u'=floor(u/2), digit u mod 2). Size-2: relation (depends on right side).
- End: head 1001010110101 / 1101010110101 + (001)^m, m drops 1 per phase, refills (m=4 at 2e15, 13 at 1.3e57).
- Random words (sizes 1..5, run's end) halt ~1/3 in first phase, at the left front (left of the word). E.g.
  3+ 3- ; sizes 1,2: 1/400 (2+ 2+ 2+ 2- 2+). Invariant must restrict words. synth.py, synth2.py, halt.py copied here (run from /tmp/w with ./sigc).
- Existing exact accelerated sim: py/clock.py Hybrid (gives vis130 to 4e127).
Next: find the halting mechanism at the front (what σ/stack conditions), then the shape of reachable words.

Driver side of the cleanup (drv.py: synthetic words, sizes 1-2, non-halting)
- Overflow at B-call number n+1 with n = N2(W); P = n//2 complete P-steps; tick j = bitlen(P+1)-1, d = P-(2^j-1).
  Tick j = sweep, P-step d=0, then ticks 0..j-1 nested (Clock.lean), so d's binary digits give the nesting levels;
  left part at P-step d = zero runs separated by 1s (lengths from the gaps between set bits of d, and j).
- v0 (value of the sequence at boundary 0) is a function of (j, d, n mod 2) apart from [AE] cases:
  n odd, d=0: v0 = 2^(j+1) (a-run of 2^j+1 A-calls). n odd d=4: 8 (j=3,4), 12 (j=5); d=7: 0 (j=3), 1 (j=4) ...
  n even: (fag)-shaped values. Full table: python3 drv.py SEED COUNT | sort | uniq -c.
- [AE]/[AC] answers at boundary 0 = A-calls reaching letters not yet overflowed/cleaned (standard letters answer
  A with E). Not always fatal. Halts: the front receives AC / BD answers. Hypothesis: halting = cleanup number
  too large for the cleaned (overflowed) region; reachable words keep the two consistent. Test next.
- [AE]-led sequences in sig669.txt at k=0 come from spurious 14-step "phases" (double NEW detection) - ignore.

Clean phases (hyp.py; sigc on real NEW words)
- Call a phase clean if every crossing pair at every letter boundary is BE, BC, EF, AF or EC.
- Real run: all 8 phases from 968 to 6.7e8, started from the exact NEW word (sigc 3e9 WORD 1), are clean.
  (The [AE] rows in sig669.txt come from tokenizing 2 steps early at 966/1443/4152/17349: artifacts.)
- Random words (sizes 1-3, 400): 153 clean phases, none halted; all 17 halts had AC (and AE) somewhere.
  Not every unclean phase halts (230 unclean, 17 halted).
=> Candidate Good: words whose phases are clean (A-calls never reach a letter that has not overflowed).
   Next: prove "clean phase => no halt" (front logic sees only expected answers), and find a word shape that
   is closed under the phase map and forces cleanliness.

Front lemma + end condition (README "Clean phases cannot halt", py/letters/front3.py)
- front3.py N: oracle word answering first n B-calls E then C, then any clean answers: every n < 20000 reaches
  the next phase start, no halt (states explored per n <= 49153).
- hyp2.py: in random words the first unclean answer is ALWAYS at the END boundary: END accepts c f a a a, answers
  E to a 4th A. Real right end: (1+)^k 2- END; 1+ letters halve v to 2, 2- maps v<=3 to A3, END accepts.
- Invariant to find: v0 (boundary-0 cleanup value, function of tick j, position d, parity; <= 2^(j+1)) halved to
  <= 3 before the last 2- letter, every phase; plus closure of the word shape (incl. end refill, front rebuild).

Overflow position in the run (nd.py on vis130 NEW words, all phases to 4.4e127)
- P = N2//2, tick j = bitlen(P+1)-1, d = P-(2^j-1). Low bits of d converge to ...0100 / ...10101010 (alternating)
  from 1e22 on; the lowest set bit is at position 1 or 2, so the nesting at the overflow is shallow and v0 small
  (v0 = 2^(j+1) only when d = 0). Likely loop: the cleanup writes u's binary digits into size-1 letters, which
  become the low digits of the next phase's counter. Invariant candidate: low digits of N2 alternate => v0 <= c
  => halved to <= 3 before the final 2- => clean => no halt (front lemma). Next: v0 as a formula in (low bits of d,
  parity), then the phase map on low digits.

v0 table (drv2.py -> drv2.txt: parity, d bits high..low, {v0: count}); synthetic clean words ending (1+)^6 2- END
- v0 is a function of (parity, d) (every key has one value). Examples (odd parity): d = 1 0^(j-1) -> 2^j;
  bits {9,3} (j=10) -> 136, {9,2} -> 132, {9,4} -> 144, {9,3,0} -> 17, {9,3,1} -> 20, {8,2} (j=9) -> 68.
- Left part at P-step d of tick j (from Clock.lean's tick recursion), with set bits i1>...>ik of d:
  [1 0 0 0] 0^(2ik+1) 1 0^(2(i(k-1)-ik)-1) 1 ... 0^(2(j-i1)-1) 1 L   (d=0: [1000] 0^(2j+1) 1 L).
  Hypothesis: the cleanup treats these zero runs like letters (same halving transducers), giving v0.

Cleanup engine (trans.py, fit.py, chain.py, fit_tables.txt) - 14 Dec later
- Right model R(k): k B-calls E then C; then E alternately F,C (from F); A -> F. Letter vs R(k) with cleanup v:
  output tau_{j,c}(v), c = k mod 2^(j-1), x irrelevant. Every tau_{j,c} = P*floor((v+a)/b)+q (P,b powers of 2).
- chain: v_{i+1} = tau(j_i, N2(suffix after i) mod 2^(j_i - 1), v_i) matches measured values exactly: 8 real
  phases (968..6.7e8) + 109 clean random words (sizes <= 4).
- Next: v0 = tau of the clock block (front) at class d? ; then bound composed map; then full phase engine (contents
  out of trans.py's final tape) to verify against Hybrid to 4e127.

Front value v0 (v0fit2.py): v0 = tau_{j-1, (n+1) mod 2^(j-2)}(A-form value 4) for all 65 drv2 rows with j <= 9
  (n = N2(W) B-calls before the C, j = tick level: 2^j <= n//2 + 1 < 2^(j+1)).
  So the cleanup is a loop: the left edge feeds "c f a a a" (A4) into the clock block (a letter of size j-1 at
  class n+1), the word's letters map it on, and the end must receive A4 again ("c f a a a") to stay clean.
  f4_table.txt: tau_{s,c}(A4) for s <= 7, all c (recursive block structure visible; formula not found yet).

Attempts that did not work (later 14 Dec)
- hyb.py: logging boundary crossings inside clock.Hybrid's cell-by-cell steps misses traffic that happens inside
  batched ticks (phase 31418: boundary 0 shows c f a^5 instead of the plain run's c f a^7; deeper boundaries lose
  their c). Needs crossings counted inside macros too, or a different route.
- Closed form of tau_{s,c}: overflowed letter contents are runs of odd 1-blocks separated by single 0s
  (e.g. s=5: c=0000 -> 0 1^7 0 1^3; c=1110 -> (01)^6). f4_table.txt shows self-similar blocks: for top bit 1,
  F_s(m/2+i) = G_s(i mod m/4) except c=m-1; F_s(0)=A 2^(s+1), F_s(m-1)=v 2^(s+1)-1. Not a function of value alone
  under s -> s+1. Simple compositions of smaller tau's fail on the test domain (comp.py).
Open: closed form of tau (needed for the front at size j-1 ~ 500), then the invariant.
