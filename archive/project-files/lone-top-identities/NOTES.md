# Lone-top counter: first-overflow identities (thread "Finish the lone-top counter proof", 14 Dec 2026)

Machine `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`. Model = busy-beaver-explorer
`holdouts/<machine>/py/round_check.py` (exact Round.v model), imported by `rc.py`. `ev.py` = derive with an event log.

## 1. One number for the counter
State (n, v), y = M(n) - v (deficit), S(n) = sum_{j=2..n} 4^j, **E = y + S(n)**. Then, independent of n:
- inc: E -> E - 1;  even marker: E -> 4E + 21;  odd marker (gap Z odd): E -> 4E + 29 and the next gap loses 4 zeros;
- tail (0^6 T 0^6, includes its 3 incs): E -> 64E + 233;
- overflow at length n happens exactly when E falls to S(n) (y = 0); afterwards (n-1, y = 4^n), E unchanged.
- the round ends in the first gap with zz >= 2E + 20 zeros.
In y terms: even marker y -> 4y + 5, odd y -> 4y + 13, tail y -> 64y - 103 (n += 3), overflow (n, 0) -> (n-1, 4^n).

## 2. Block written between two overflows
block = T + 2c - 4n + 1 (Round.v), T = cells since the last overflow (4n'-7+2J right after an overflow at n' with J
trailing incs; +2 per inc, +6 even marker, +11+2K odd, +29 tail).

## 3. Steady-state level law (checked rounds 40..60, levels 1 and 2)
Level with A-size n (A rounds overflow at n, B rounds at n-1). A round: after its i-th overflow, (n-1, u_i) with
u_i = 4^n - J_A(i). B round: J_B(i) incs after its i-th overflow, y_B(i) after the following marker.
- **P1** y_B(i) = J_A(i) + 2n - 4  (= 4^n - u_i + 2n - 4)     (data: 0 exceptions, n = 16, all 7 entries)
- **P2** u_i = 4 J_B(i) + 2n - 9
- Blocks: A writes 2*4^n + 6u_i + 10 (the "e" list: 1276 = 6*211+10), B writes 2*4^n - (6 J_B(i) - 10) (the "d" list).
- Reading each other's blocks gives J_B(i+1) = 4u_i + 9 - 2n and u_{i+1} = 4u_i + 3J_B(i+1); with P1 these give P2
  again, so P1/P2 propagate entry by entry, and
      **u_1 = 10n + 51,  u_{i+1} = 16 u_i + 27 - 6n,  J_B(i) = (u_i - 2n + 9)/4.**
  (n = 16: 211, 3307, 52843, ... ; J_B = 47, 821, 13205, ...)
- Side conditions inside a level: J >= 2n+5 etc. hold while u_i < 4^n - O(n); the list is full when the next u
  would pass 4^n: n = 16 gives 7 entries, n = 34 gives 15 entries, as observed.

## 4. The three identities, reduced
Let n' = A-size of level j, N = 2n'+1 the length after level j's q-chain and tail (= B-size of level j+1).
Writer/reader of the level-(j+1) lead gap: an A or B round at level j+1 writes it as the block from its last level-j
overflow to its first level-(j+1) overflow; the B round of level j (the only round in between that reaches it)
exhausts inside it and removes 2 y_end + Z2(n'-1) + 8; the next level-(j+1) round reads it after replaying the same
level-j climb (same J_last).
- Cell count: T_arr - exh = 8n' + 2(J_last - y_end); both (b) and (c) are equivalent to T_arr - exh = 2N + 6, i.e. to
  **(d) y_end = J_last + 2n' - 4**, which is P1 at the last entry of level j.
- (c) last B gap = 2 y0_B - 2 n_B + 1: the A reader reaches y = N, odd marker -> y0_A = 4N + 13 = 4n + 9.
- (b) B first overflow I' = 2N + 17: block_A - block_B = 6N + 33 (odd marker + overflow one level higher).
- (a) A first overflow x1 = 12n + 84: from (b), the B round's next block is 2*4^(N+1) - 6(2N+17) + 10, and the odd
  marker takes 4 zeros: x1 = 12(n-1) + 96 = 12n + 84.  Equivalently u_1 = 10n + 51 (P2 with J_B(1) = 2N+17).
So in steady state: (a) <= (b) <= (d) = P1 <= entry-by-entry induction from (b) at the same level.
**Open:** the filling phase (level j's list still growing, so successive rounds have different J_last), level birth,
short rounds, KS descent and end conditions, odd-marker conditions (NDv, K >= 2n+5).

## 5. Checks
- `symcheck.py` (sympy, X = 4^n free): A reading B's blocks gives u' = 16u + 27 - 6n, the same value P1 needs, so
  P1/P2 propagate entry by entry; u_1 = 10n + 51; and (c) <=> y_end = J_last + 2n' - 4 (with the q-chain's
  sum 2*4^k cancelling against Z2(n'-1)).
- `law.py 300` (every overflow run of rounds 1..300): the law holds exactly for every run at the steady sizes
  A 7/16/34, B 6/15/33/69 (148+67+18 A runs, 149+73+32+8 B runs). The 'A-prefix' runs (6 at n=16, 14 at n=34, 8 at
  n=70) are the filling passes: all entries obey the law, plus one extra overflow in the first q-gap 2*4^(n-1)-2,
  J = 4^(n-1) - 1 - (4u_m + 5), which writes the next entry 2*4^n + 6u_m + 10 (still on the law). The list stops
  growing when 4u_m + 5 >= 4^(n-1) - 1.

## 6. The filling phase (pre-fill), first look (`law2.py`, `lev.py`, `prov.py` provenance tags)
- When level j does its filling overflow, the climb above it is one digit shorter: level j+1 runs at A-size 2n_j+1
  instead of 2n_j+2 (level 2 at 33 while level 1 fills, rounds 16..32; level 3 at 69 while level 2 fills, rounds
  60..156). These "pre-fill" A runs do NOT obey the law: u_1 is huge (2.3e28, 3e29, 5e30, ... at n = 69, x16 per
  pass) and J ~ 4^n, so their lower margins are huge, but their values are not yet described.
- B runs of the pre-fill level already obey the law (B at 69: 8/8), because their first overflow only needs the
  replay of the level below, which holds even while that level is still filling.
- When level j becomes full, level j+1 restarts on the law within two passes (level 2: rounds 44 (irregular), 48
  (B: 83 = 2*33+17), 52 (A: 391 = 10*34+51) ...), but part of its pre-fill list is lost (level 3: o69^5 at 148,
  o69^3 at 156, o70^2 at 172).
- Remaining for SAFE: (i) closed form or bounds for pre-fill runs (u_1 sequence, entries) with the odd-marker
  conditions there; (ii) the switch from pre-fill to the law; (iii) level birth (x T x T climbs); (iv) KS descent
  / end conditions (kl >= 52, n >= 1); (v) a formal statement of the replay (writer and reader see the same
  lower-level climb), probably as an induction over rounds on the tagged packet structure (`prov.py`).

## 7. Pre-fill lead reads have a closed form (fit, exact on all data; `logs700.pkl` = event logs of rounds 1..700)
`logs.py` loads the logs; `prefill_reads(N, n)` lists the lead reads at arrival length N in rounds whose level-n
A run has a filling overflow; `fitlin.py` exact rational least-solve.
In the A rounds (odd marker in the lead), with X = 4^n, n = A-size of the filling level, m = its law entries:
    y_odd - N = (240 X - 12)/19 * u_m + B(n) + C * 3^m,
    B(n) = X (1747 - 384 n)/76 - (144 n + 967)/152,  C = constant per level (start values).
Exact for 7 reads at N = 68 (n = 34, rounds 60..156) and 15 reads at N = 140 (n = 70, rounds 220..668); the
n = 16 case (3 reads, rounds 16, 24, 32) has the same A and B(16). The 3^m term = the factor -3 of a lead read
without overflow (block = 8 y0 - 3L + ...), two passes per m-step... (to derive).
Pre-fill B rounds (N = 68: rounds 68, 84, ..., 148) read the lead WITHOUT overflow (land at small y > 0), then
overflow in the next entry. So pre-fill = "both round types land short of the threshold by a growing offset";
steady state = offset 0. Plan: derive the offset recurrence (lead_p = block_{p-1} - exh_p, both cases) with sympy,
then the entries after the lead, then the transition when the lower level becomes full (round 164 at level 3).

## 8. Pre-fill lead law DERIVED (rec3.py exact check, solve_prefill.py sympy)
Level j (A-size n, filling) feeds level j+1 (arrival length N = 2n). Passes alternate A (odd marker in the lead,
lands at y_odd, then K = y' = 4 y_odd + 13 and overflow at the start of the next gap) and B (no overflow in the
lead, lands at y_B > 0, marker, overflow in the next entry). With zz = lead zeros after the carry:
  lead_{p+1} = block_p - exh_{p+1} - 6, block_A = T + (zz-1) + 11 + 2K - 4(N+1) + 1, block_B = T + zz + 6 + 2c - 4(N+1) + 1
  =>  y_B(p+1) = -3 y_odd(p) + D_B,   y_odd(p+2) = -3 y_B(p+1) + D_A,
  D = (y0_{p+1} - y0_p) - T(J_p)/2 + exh_{p+1}/2 + 2N - (14 after A | 3 after B).
All drivers come from level j's law: J_p = 4^(n-1) - 1 - (4u_m + 5) (fill overflow after m law entries),
y0_{p+1} - y0_p = 4^(n+2)(u_{m+1} - u_m), shortener (level-j B round) y_end = 4^n - u_{m+1} + 2n - 4 (P1 at its last
entry). rec3.py: recurrence exact for all 12 consecutive pairs at N = 68 (rounds 60..156). Parities alternate
automatically (T, exh even): A leaves an even lead for B, B leaves an odd lead for A.
Solving (sympy): y_odd - N = 12(20X - 1)/19 u_m + X(1747 - 384n)/76 - (144n + 967)/152 + C 3^m   (= the fit of section 7).
Pre-fill A run entries after the lead: one or two real entries, then repeated overflows in the q-gaps 2*4^k - 2 of
the previous descent while y stays small (round 108: u = 1.28e33, 4.34e33, then u = y_prev + 1 in q-gaps).
Still to do: entries of pre-fill runs (A and B), the constant C per level (start of pre-fill), the switch to the
law when level j is full (rounds 164..180 at level 3), pre-pre-fill (level j+2 while level j fills, e.g. 139 at
rounds 92/124/140), births, end conditions.

## 9. Pre-fill list entries: a mutual lockstep (checked on rounds 100/108 exactly)
In pre-fill both round types overflow at the same size n' = N+1 (69 at level 3). Every entry is a block
2*4^n' + 6u + 10 written by the other type in the previous pass (same formula as the steady blockA).
- A pass (after the odd marker, whose K = 4 y_odd + 13 incs and 4 zeros come from entry 1):
    u^A_1 = 4 y_odd + 10 - 3 u^B_1(prev),   u^A_{i+1} = 4 u^A_i - 3 u^B_{i+1}(prev)
- B pass (lead lands at y_B, even marker):
    u^B_1 = 4 y_B - 3 u^A_1(prev),          u^B_{i+1} = 4 u^B_i - 3 u^A_{i+1}(prev)
- when the next gap is a q-gap 2*4^k - 2 of the previous descent, u_{i+1} = y_i + 1 (k = n') or the usual
  partial; the A run ends in q-overflows up to u ~ (3/4) 4^n'.
Side conditions in pre-fill reduce to positivity / size of these u (0 < u < 4^n' - 2n' - 5), y_odd > (n'-4)/2, etc.
## 10. Transition when the lower level becomes full (level 3, rounds 156..188)
156 last pre-fill A; 164 arrival at 69 (= steady N), overflow in the lead with J = 2.465e41 (not 2N+17: lead was
written by a pre-fill round); 172 A odd -> (70, 0), big J; 180 B J = 155 = 2*69+17 (law); 188 A u_1 = 751 = 10*70+51
(law). So two irregular passes, then the steady law self-starts; the pre-fill list is discarded and the steady
list restarts from 1 entry.

## 11. Where the danger is (margins.py over rounds 11..700)
- Overflows covered by the steady law: min lower margin J - (2n+5) = 12 (the B first overflows, proved exact).
- All other overflows (pre-fill, transitions, births, q-overflows): min margin 208,037,417 (round 32), mostly
  astronomically larger.
- Odd markers: the steady A landings (y = N, K = 4N + 13, margin 2N + 8 >= 20) and big-y ones (margin >= 1e14).
=> Proof architecture: exact laws (sections 3, 4, 8, 9) where margins are small constants; magnitude bounds
(u stays in [c 4^(n'-k), (1-c) 4^n'] style intervals) everywhere else. The remaining work is to state the
magnitude invariant for pre-fill/pre-pre-fill/birth phases at all levels and prove it is preserved.
## 12. End-of-round checks are level-0 facts
Level 0 is exactly periodic from round 3: odd rounds read 8*4^6+2290-ish, 8*4^6+736 (two overflows at 6) and
end in the level-1 lead (y_end = 14473 at n = 6, exh 39878); even rounds read x, two overflows at 7, q-chain,
tail. So kl (first trail block) is 10465 or 10534 >= 52, the round always ends at n >= 6, the tail is always
preceded by an even marker. Remaining end condition = the gap where the round ends is long enough
(zz >= 2E + 20): the lead of the next level up / a rest gap / blank tape; holds with huge margins in all data.

## 13. Coq: LevelLaw.v (steady law) done; pre-fill entry asymptotics (14 Dec, 03:40)
- `LevelLaw.v` (holdouts/.../busycoq/parametric, added to check_parametric.sh) compiles with Coq 8.18, no axioms:
  step / chain (lists of overflows on Round.Run, block 2*4^(a+2)+6u+10), uA / jB (the law), a_gap / b_gap (each
  round's gaps are the other's blocks), firsts (J_1 = 2n_B+17, u_1 = 10n+51). Queued as merge-train
  `lone-top-levellaw`.
- Schedule (sched.py): level j acts every 2^j rounds, alternating A/B: level 0 (6/7) every round, level 1 (15/16)
  every 2, level 2 (33/34) every 4 (B at 8k+4? A at 8k), level 3 (69/70) every 8 rounds, A passes 16 apart.
- Pre-fill entries at n' = 69 (pfent.py, pffit.py): entry 1 of the A passes is exactly
  alpha u_m + beta + (gamma + delta m) 3^m on all 6 A passes (resonance of the factor -3 twice per pass with the
  lead's own 3^m); deeper entries need higher powers of m. Leading behaviour: a_i(m) ~ alpha (64/19)^i 16^m,
  since the lockstep a_(i+1) = 4 a_i - 3 b_(i+1)(prev), b_(i+1) = 4 b_i - 3 a_(i+1)(prev) with b(prev) ~ a/16
  gives ratio 4/(1 + 3/16) = 64/19. Corrections are O((3/16)^m) relative.
- So the size-bound route: invariant "entry ratios within [3.3, 3.45], first entry within a factor of its
  leading term", which contracts (errors shrink like (3/16)^m), plus the end of a pass (list stops when the
  next gap is too short for another overflow, or a q-gap gives u ~ (3/4) 4^n'). Rounds 156/164 are the
  transition passes (m stops growing at 14 = full level 2).

## 14. Why "size bounds" alone cannot close the non-steady phases (14 Dec, 03:55)
Every entry of a pass is one LevelLaw.step: reading the other type's block 2X + 6w + 10 (X = 4^n') from deficit
u gives u' = 4u - 3w. Cases: u' > X: no overflow (fine, list ends); 0 <= u' <= X - 2n' - 5: overflow (fine);
X - 2n' - 4 <= u' <= X: overflow with I < 2n' + 5 = the side condition fails. So the danger is a window of width
2n'+5 just below X, relative width ~4^-n'. Sizes cannot exclude it: within a pass entries grow by ~64/19, so
the leading-order position of an entry is c 4^e (64/19)^i X, and how close that comes to 1 is a
linear-forms-in-logs question (Baker), not a magnitude bound. What is needed is exact arithmetic at each entry.
- Steady levels: exact and easy. u_i = ((144n + 792) 16^(i-1) - 27 + 6n)/15, so 15(u_i - X) = D + 6n - 27 with
  D = (144n+792) 16^(i-1) - 15 4^n; the window needs -36n - 33 <= D <= 27 - 6n. If 2i-2 >= n, D >= 4^n (144n+777).
  Else D = 16^(i-1) d with d = 144n + 792 - 15 4^k (k = n - 2i + 2 >= 1... ) and 15 4^k = 96 mod 144 for k >= 2,
  792 = 72 mod 144, so d = 120 mod 144, d != 0, |D| >= 24 16^(i-1); and D in the window forces
  (144n+792) 16^(i-1) ~ 15 4^n, i.e. 16^(i-1) >= (15 4^n - 36n - 33)/(144n+792), so |D| >= 24 16^(i-1) is far
  outside the window for n >= 2 (finite check for small k). => the steady list always ends cleanly. To add to
  LevelLaw.v as the "list end" lemma (numbers checked by hand only so far).
- Pre-fill: entries are alpha u_m + beta + poly_i(m) 3^m (section 13), so X - u' mixes 16^m and m^j 3^m terms;
  no congruence on J excludes small J (J mod 3 is fixed per level, J mod 64 takes many values). Closing
  pre-fill needs the exact closed form of every entry at every level and then an argument that X - u' is never
  in [0, 2n'+4]; this is open and may be genuinely hard (Diophantine).

## 15. List-end lemma proved; 1400-round margin census (14 Dec, 04:30)
- `LevelLaw.uA_end` (Coq, no axioms): for n >= 6 no steady A entry lands in (4^n - 2n - 5, 4^n] (closed form
  15 u_i = (144n+792) 16^i + 6n - 27, then the mod-144 congruence of section 14). In the queued patch.
- Correction to section 14's pessimism: the window only matters for entries whose leading-order position u/X is
  near 1. Pre-fill regular entries stay <= ~0.5 X until the transition; positions are smooth functions of
  (m, i) with relative corrections O((3/16)^m), and the level sizes n_j = 9 2^j - 2 make the hierarchy
  asymptotically self-similar with period 2 levels (log4(9.6 n + 52.8) = const + j/2 + o(1)), so the leading
  positions converge to fixed constants per parity of j. => size bounds + exact small-margin laws is viable after
  all, provided every small-margin event has an exact law.
- logs1400.pkl (rounds 1..1400, 10 s to make with dump.py). margins3.py: 16,954 overflows equal a law value at
  their index; of the other 481 the smallest margins are exact too: at the level-4 transition (rounds 732..860,
  n = 141) the B pass is the law prefix J_1..J_i then one last entry 4 J_i - 6 (1190, 22430, 362270 ...); all
  others have min(J - (2n+5), 4^n - J) >= 10^8.
- Next: the packet grammar (which gap of the packet is what, per level and phase), validated on 1400 rounds;
  that is the invariant the full proof needs.

## 16. Packet grammar and the proof plan (14 Dec, 05:00)
- gram.py / show2.py: the packet is a chain of levels; level l = a lead gap (~c 4^(N_l)) followed by the blocks
  its last pass pushed (A: 2X+6u+10, B: 2X-6J+10, pre-fill: 2X'+6u+10 at X' = 4^(N'+...)); one descent
  (2 4^k - 2, k = top..1) + TAIL only after the level where the last round ended; beyond that, pristine
  future levels "Q_K*1.4667 + descent" made at births (K = 283, 567, 2518 at round 400).
- lock.py: the pre-fill lockstep entry_(i+1) = 4 entry_i - 3 prev_(i+1) holds for EVERY pre-fill entry i >= 2
  at levels 69 (18/18 before the transition), 141 (139/139), 283 (9/9). Exceptions only after the transition
  (pairs of steady B passes, not lockstep pairs).
- Plan for the full proof:
  1. Rule set: per pass type (steady A/B, pre-fill A/B, transition, birth), the entries and the new lead as
     formulas in the previous state; first entry from the lead landing, last entry from q-gaps / list end.
     Validate by an abstract level model that reproduces every overflow list of rounds 1..1400 without the
     exact simulator.
  2. Every rule is a composition of Round.Run steps (LevelLaw.step/chain + R_odd + R_tail): generic Coq lemmas.
  3. Invariant = per level (phase, entries, lead) in the shapes of step 1, with the side conditions: exact laws
     where margins are constants (steady first entries, transition last entries 4J_i - 6), leading-order
     position bounds (u/X <= c < 1) with explicit error terms elsewhere. Self-similarity (period 2 in levels)
     reduces the constants to two limit cases plus the finitely many small levels checked by simulation.

## 17. Pre-fill pass rules are complete and exact (first.py, lastrule.py, qpos.py; 14 Dec 05:20)
Level size N' (X = 4^N'), entries u = X - J, P = previous pass's entries (the other type), y = deficit (log b[1])
at the marker just before the first overflow:
- A pass (odd marker): e_1 = 4y + 10 - 3P_1; e_(i+1) = 4e_i - 3P_(i+1) for i+1 <= |P|;
  then e_(|P|+1) = 4e_|P| + 6 (reads B's final gap 2X - 2, i.e. w = -2), then the q-entry
  e_(|P|+2) = 4e_(|P|+1) + 3X/4 + 6 = 16 e_|P| + 3X/4 + 30 (reads the descent's top q-gap X/2 - 2, w = -X/4 - 2).
- B pass (even marker): e_1 = 4y - 3P_1; e_(i+1) = 4e_i - 3P_(i+1) for i+1 <= |P| - 1 (B stops before A's q-entry).
Exact for every pre-fill pass at levels 69 (rounds 84..148) and 141 (268..588), except the pass right after
the birth (P = the birth pass's single q-entry) and the transition passes.
So A lengths go 1, 3, 4, 5, ... (+1 per A pass), B lengths = previous A length - 1.
- Danger now sits in a few explicit places: an entry near X; the w = -2 entry near X (e_|P| ~ X/4); the q-entry
  near X, i.e. 16 e_|P| + 30 in (X/4 - 2N' - 5, X/4]. qpos.py: the q position p = (16 e_|P| + 30)/(X/4) grows by
  ~862 = 16^2 64/19 per A pass: level 69: ..., 6.9e-4 (124), 0.5925 (140), then the transition at 156;
  level 141: ..., 1.6e-3 (572), 1.36 (604: no q-overflow, the transition starts). The crossing value is a
  leading-order constant per level; with the self-similarity of section 15 it should converge to two limits
  (level parity). If those stay away from 1, pre-fill is safe by size bounds. Checking levels 283/284 needs
  ~3000 rounds (dump running to /tmp/logs3000.pkl).

## 18. 10,000 rounds: levels 5-7, two filling regimes (14 Dec, 06:10)
dumpbig.py (events at n >= 60 only) ran rounds 1..10,000 in 13 min (log 1.9 GB in /tmp, not kept). The round
model's own checks (req) passed in every round, so no side condition fails through round 10,000.
- Steady sizes follow n_(j+1) = 2 n_j + 2: 7, 16, 34, 70, 142, 286, 574 (B sizes one less).
- Filling ("pre-fill") of level j+1 happens at size n_(j+1) - 1 for levels 3, 4, 6 (69, 141, 573: pass lengths
  A 1,3,4,5,... and B = A - 1, the rules of section 17), but at n_(j+1) - 2 for level 5 (284, rounds 796..2876):
  a different regime of single overflows with c = 0 chained by odd markers that land at y = 0 (J ~ 4^(167+i)),
  ending in three overflows with I = 4^n exactly (rounds 2812, 2844, 2876: margin 0 at the upper bound, allowed
  by R_over; must be an exact law). Level 7 starts at 1148 = n_7 - 2 in round 9836, so the 284-type regime looks
  like it holds for odd levels >= 5 and the 69-type for even levels: an eventual period 2, plausibly from
  frac(log4(9.6 n_j + 52.8)) = .750, .233, .725, .22 for j = 3..6 (two limits, slow drift) crossing a
  threshold between levels 3 and 5.
- Level j+2 while j fills ("pre-pre-fill", e.g. 1147 during 573's filling) shows the same 1,2,1,3,2,4,... lengths.
- census.py: non-law overflows have margin >= 10^28 except (a) the level-4 transition 4J_i - 6 entries (>= 900),
  (b) the I = 4^n entries above. Odd markers: the small ones are exactly the steady K - (2n+5) = 2n + 8 (69, 141,
  285); all others >= 10^20.
- Consequence for the proof: the hierarchy has at least two filling regimes and the choice depends on n_j's
  arithmetic; a uniform proof must (1) give exact rules for both regimes, their transitions and the
  pre-pre-fill, (2) prove which regime each level takes (an explicit inequality in j), (3) size bounds for the
  rest. Much bigger than the 3-4 days estimated; no sign so far that the path dies.

## 19. The level-5 (284) regime is a lockstep too (14 Dec, 06:30; rounds 796..2876 from /tmp/logs3000.pkl)
Each pass: tail arrival at (284, y ~ 2.9333 4^284), first overflow with c = y and J_1 ~ 1.296 4^(153+2p)
(J_1 = 16 P_1 + big correction, rule still to find), then a chain "odd marker landing at y = 0 (K = 4(X - J) + 13),
overflow with c = 0". In J (not u) the chain is the same lockstep shape as section 17:
   J_(i+1) = 4 J_i - 3 P_i   (P = previous pass's J list, same index i)   -- 842 of 845 entries exact,
the 3 others are the I = 4^n capped overflows at the end (2812..2876). Within a pass J_(i+1)/J_i -> 61/16.
Pass lengths 1,1,2,2,3,3,...,27 (round 2460), then shrinking by 2 per pass to 2 (2876): the transition, while
the chain hits J = 4^n. Margins: J ~ 4^(150..283) >> 2n+5, X - J >= 0 (= 0 only for the capped ones).

## 20. Section 8's lead recurrence is uniform in the level (rec4.py; 14 Dec 06:40)
rec4.py = rec3.py with n, step and rounds as parameters (NN, ST, R0, R1). At level 4 (NN=70, N=140, passes
every 16 rounds, shortener 8 rounds earlier): the two-step lead recurrence y_B = -3 y_odd + D_B,
y_odd' = -3 y_B + D_A with the drivers from level 3's steady law is exact on all 20 passes (rounds 284..588),
and every driver identity (J_fill, Delta y0 = 4^(n+2)(u_(m+1) - u_m), shortener list length) holds.
So the 69-type filling regime (levels 3, 4, presumably 6) is given by formulas in (n, m) only: leads (section 8),
entries (section 17). Remaining for this regime: the pass right after the birth, the transition passes.

## 21. One generic step covers filling AND the transition (gensim.py; 14 Dec 06:50)
Pass at size N' (X = 4^N'), previous pass P, lead landing y at the marker (odd for A, even for B):
  w-list = P, plus [-2, -X/4 - 2] for A passes;  e_1 = 4y + (10 | 0) - 3 w_1;  then for each next w:
  u' = 4e - 3w:  u' < 0 -> the round ends there;  u' > X -> no overflow, the pass ends;
                 X - 2N' - 5 < u' <= X -> DANGER (side condition fails);  else overflow, e = u'.
This reproduces exactly every pass with a marker arrival at level 4 (rounds 268..684: 27 passes, including
the shrinking transition 604..684) and level 3 (84..156). B passes end by "u' < 0" (A's q-block), A passes
by running out of w, transition passes by "u' > X". DANGER never occurs. Not covered yet: the first pass
after birth (no P) and the tail-arrival passes after the transition (164..196, 700..732), where the
steady law starts.
So for this regime the whole non-halting question is: the leading-order positions u'/X never fall in the
2N'+5 window below 1 — with leads from section 8 and P from the previous pass, all explicit.

## 22. Abstract simulator, extrapolation, and where the proof really stands (14 Dec, 07:30)
- absim.py: the 69-type filling regime as pure formulas (generic step of section 21 + lead recurrence of
  section 8 with the steady law below). Seeded once, it reproduces all 26 passes of level 4 (284..684,
  through the transition) and all 105 real passes of level 6 at size 573 (rounds 3052..9964, absim6.py with
  /tmp/logs10k.pkl), with no mismatch. abextra.py runs it from a synthetic seed (section 7 closed form, C = 0)
  at any level: n = 34, 70, 142, 286, 574, 1150, 2302 (filling sizes up to 4605): never DANGER; the closest
  approach of a crossing value u' to X is 0.68, 0.137, 0.117, 0.085, 0.0129, 0.0157, 0.0200 (relative).
- The obstacle (cross.py): at each crossing (a pass ending because u' = 4e - 3w passes X) the side condition
  needs u' not in [X - 2N' - 4, X]. The crossing values are explicit integers, but they carry no visible
  arithmetic structure that keeps them out of that window: u' - X is only fixed mod 9 (4 for A, 7 for B
  passes), not mod 27; no 4-adic structure; their relative positions look equidistributed, the minimum per
  level shrinking roughly like 1/n with ~n crossings per level. Excluding a window of relative width
  ~4^(-N') for every crossing of every level is a Diophantine non-coincidence statement; even Baker-type bounds
  for linear forms in logarithms are far too weak at this scale. README section "Gap sizes matter" shows such
  narrow windows do make the machine halt (anygaps_cex.py).
- Heuristic: per level ~n crossings, each hitting the window with chance ~2N'/X; summed over all levels this is
  below 10^-80 (level 3 alone: 4^-141). So the machine almost surely never halts, but this route turns the
  proof into a Collatz/Antihydra-like statement ("these explicit integers never land in these windows").
- What is solid and reusable: the reduction itself. Non-halting <=> (rules of sections 17/19/21 + steady law)
  never produce DANGER, given births/regime selection; LevelLaw.v (steady law, list end) in Coq.
- logs1400/logs3000 are not kept here (storage); remake with: python3 dump.py 3000 /tmp/logs3000.pkl (49 s); dumpbig.py 10000 /tmp/logs10k.pkl 60 (13 min).

## 23. The real failure condition is much narrower than I >= 2n+5 (14 Dec, 08:30; realcheck/)
Real-machine tests (realcheck/rs.c: run from state A on 0^56 W, print the packet after the K-th restart;
cmp5.py/table.py: round model with the lower bound on I removed ("relaxed") vs the real machine, packets ending
in a 3,000,000-cell gap so the round ends inside the packet):
- Overflow with I >= 4 followed by a long gap: the relaxed model's packet equals the real one in every case
  (n = 6..9, I = 4..17 and more). I = 3: real fine, model sometimes trips NDv ("odd degenerate").
  I = 1, 2: the real machine does not halt in that round but the packet differs (e.g. 12393/498207 vs model
  12366/498234). Halts seen only with a tiny next gap (I = 0..4 with next gap ~41 - 8I): never the case in the
  counter's dynamics, where the next gap is a block ~2X.
- So the side condition is really "I >= 3 or 4" (a constant), to be proved as a stronger Overflow lemma.
- v3.py: in the filling model, J = X - u' is 5 mod 9 for A-pass steps (except ~5%, first entries) and 2 mod 9
  for B-pass steps. So A steps can never hit J in {0,1,2,3}; B steps can hit only J = 2. But v3(J - 2) on B steps
  is geometric (353, 109, 34, 11, 5, 2 for valuations 2..7 at n = 142), i.e. 3-adically random: no congruence
  rules out J = 2 exactly.
- Net: the open condition shrinks from "miss a window of width 2N'+5" to "no B-pass step value equals X - 2
  exactly (and the rare non-5-mod-9 A values avoid X - {0..3})" — still a Diophantine exact-equality statement.

## 24. J = 2 is the one real failure (14 Dec, 08:50)
i2.py: an overflow with I = 1 leaves a well-formed packet, only 27 (or 6) cells moved from the next block into
the trail block; I = 2 leaves a corrupted packet (markers 1^3 0 1^3 0 1^3 0^14 1^7 ...) and the machine halts in
the next round (packet 0^10429 1^6 0^5000 1^6 0^3000000 1^6: halt at step 1,995,206, second round).
With the mod-9 classes of section 23 (lockstep J = 5 mod 9 on A passes, 2 mod 9 on B passes, so J never 0, 1, 3),
the whole question becomes: does any step value of the counter ever equal X - 2 exactly, i.e. J = 2?
That needs a lemma (Coq) for overflows with I >= 3 and I = 1 (constant-size cases), plus the exact-equality
exclusion, which looks 3-adically random (section 23).

## 25. Coq: overflow with I >= 5 when an even marker follows (14 Dec, 10:30; OverSmall.v)
- OverSmall.v (in the repo's busycoq/parametric, in check_parametric.sh, all Closed under the global context):
  s2_part = s2_climb stopped after any m increments (case A: climb finished within m; case B: after exactly m
  increments, RecT (l0 <* 1^(3(b-b'))) TLone (U b' 0 ++ L') d', with lv/cls bookkeeping).
  lead_even: from the full counter, I >= 5 increments, 1^6, K >= 2a+2 increments: case A = climb then incs,
  even_gap, incs; case B = marker absorbed (rabs, absorb_inv) mid-climb, then s2_climb with F = 2b'+2 on
  (b', L'++[d'], D0), then K - T2 incs. Value 3v' = 12I - 20 + 3K - 4^(a+3), length a+2, cells
  9 + 3(a+1) + 9 + R + cls = 7a + 28 + 2I + 2K. overflow_even_gap = cmQ + lead_even (same trail block as
  overflow_gap). Round.v: new constructor R_overe (seg ++ 0^2c ++ 0^2I ++ 1^6 ++ 0^2K).
- round_check.py uses R_overe when J < 2n+5 (K = 2a+2, carry 2K into the next gap). Two harness bugs fixed:
  zeros() did not shrink zz after an overflow (round-end test looked at the whole gap), and the synthetic blank
  tail was too short after an odd marker. 400-round run unchanged (same step counts).
- realcheck/cmp7.py (seed 2, 300 random packets, budget 3e8): every derivable packet matches rs.c (239/239,
  102 via R_overe). why.py: the 61 non-derivable fail only on J in 1..4, an odd marker right after a small
  overflow, or a next gap < 2K (random short gaps; never in the counter's dynamics).
- Net: open condition is now exactly J = 2 on B passes (plus rare non-5-mod-9 A first entries avoiding 1..4).
  The patch lone-top-levellaw was refreshed on origin/main a2ae6b0e (train 79 had merged an older LevelLaw.v).
