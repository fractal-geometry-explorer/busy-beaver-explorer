# Port of the 49767 rebuild-map proof to the siblings (started 14 Dec)

## 163594 = 1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---
- Same encoding as 49767 (5-cell digits 00000/00001, gap 00, tick state E instead of D, headers 0110101/0110111).
  Lean Machine/Rules/Phase exist (namespace H163594), Phase.lean written by the family's gen_phase.py.
- Rebuilder(M) of 49767/py/rebuild.py supports it (counters.MACHINES has S="E").
- survey.py / survey2.py / probe*.py (this folder): clean visits (state E on a header, two zeros left).
  Reading states seen: start ('' , h5) -> ('0000', h7) -> ('0001', h7) [no digits] -> reads pairs;
  ('0001',h7) + pair -> '' (end, h5) or -> ('0000', h7) (after a 00 pair; the rest is decremented: map.py W recursion).
  Runs of 11 pairs are crossed with phases (like 49767's skip families).
- The segmentation words+suffix is ambiguous at the bottom (probe2.py shows the lowest word looks changed);
  needs a careful look at the raw tape before writing fams for 163594.
- Pipeline to port (49767/py): famdata.py (M, state index 3->4, SUFS, HD), gen_fam.py, symglue.py, gen_all_steps.py,
  gen_start.py, gen_walk.py, gen_corr.py, gen_cover.py; Lean kits StepKit/StepRule/Glue/StepPasses with namespace H163594;
  a DeltaBound-style `walk` for 163594's map (Q/R with borrow, terms from map.py W).

## 14216 = 1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE
- Different encoding: 3-cell digits 000/100, gap 0, headers 01101010101/01101011101, copy and eat steps; py/closed.py.
- Only Machine/Blank/Rules/Phase in Lean. A port needs a new phase kit as well; do it after 163594.

## 05:15Z status
- 163594 DONE: rebuild_complete in lean/WalkComplete.lean; queued as merge-train/incoming/rebuild-map-163594.patch (on main 5fd73efed). Lean sources backed up in port/lean163/.
- 49767 converse had NOT landed (train 80 used the first patch). Re-queued as incoming/converse-49767.patch.
- Next: 14216 (1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE), headers 01101010101 / 01101011101, top form "".

## 14216 survey (05:30Z)
- vis14.py (copy here; scratch /home/user/work/port): tracer of clean visits (state D, gap '0', 11-cell header 0110101a1b1,
  V pairs). Rebuilder.candidate() picks a wrong gap for this machine (G0/G00 variants), so vis14 matches ticks itself with
  G='0' and learns all 4 headers (c.learn). Key printed = a+b flags.
- First look: an eat rebuild has only 3-5 clean visits. E.g. N=0b10110111011 (a=1,b=0): first visit (flags 00) has the
  low digits 011 -> 100 (N+1) under a suffix '0'; then flags 01 etc. Encoding has NO sentinel (form ''), top digit '100'.
- Plan: census of (flags, suffix) transitions as trans.py did for 163594; then parametrize famdata/gen_fam
  (3-cell words, gap '0', 11-cell headers, state D) and write StepKit/Carry for this machine; copy step a=0 separately.

## 14216 structure, second look (05:45Z)
- Test with realistic states: N = (0b1001 << 40) | low, n = |N| - 1 (closed.py check does this). With n = |N| + 2 the
  trace is misleading.
- rb.rebuild('01101011101', n, N) ends at a clean config with N2 = 2^40 (!) and a big V2: after the reading pass the
  low part of U is a counter written at a cell offset (tails like '001000...', '101000...'), and the phase fills it
  until a carry runs through the whole counter. So an eat rebuild = start pass + reading + fill phases whose words are
  misaligned with the old digits; much more than the 163594 structure (fill lemma of FamBase, not plain phase_to_zero).
- trans14b.py: census of whole visit sequences (raw tails). Needs n = |N| - 1 to be meaningful.
- Estimate: a fresh design, 1-2 days as the brainstorm said.

## 14216 KEY INSIGHT: the junction (07:20Z)
- After the reading, the left tape is "junction form": aligned low digits A (3-cell words, gap '0'), then the untouched
  top part T of the counter with ONE CELL MISSING at its bottom: stream (nearest head first)
      encU A (cons false (cons true (encU T' blank)))       -- T = 1 :: T' (junction digit is a 1)
  vs. aligned:  encU A (cons false (cons false (cons true (encU T' blank)))).
  Zeros '000' are shift-invariant, so the junction always sits at a 1 digit.
- Ticks act on A as usual. When A is all ones, the carry enters the junction: T+1 (carry through T's low ones), the
  digits up to the written position become aligned, the zeros above too, and the junction moves to the next 1 above.
  If the carry passes T's top, everything is aligned = clean config (U = 2^m). Checked by mis14.py (table in chat log):
  e.g. T=1000,A=1 -> E1(1)|0010 ; T=1010 -> E1(101)|10 ; T=1111 -> aligned 100000.
- So value is preserved: total X = val A + 2^|A| val T ; every tick X+1, V-1; ends clean with U = 2^m, and the macro
  N' = X + V. The whole eat rebuild = reading (to the junction form) + "junction phase" (ticks) + map's final phase.
- Lean plan: junction carry lemmas via symtm (params w = |A| ones, j = low ones of T', z zeros above, 4 headers x
  V parity) + a junction-phase theorem (induction on T) + reading steps (survey still to do: visits before the
  junction form; use junc14.py) + copy step (a = 0).

## 14216 reading states (07:45Z), from bfs14.py (probe14.step + describe)
- Visits during the reading: L = enc(X') + suffix (aligned to the ORIGINAL word grid; compare cells absolutely with
  enc(N), the left end never moves). Terminal: junction form J (L = enc(T)[:-1] + enc(A)), then only ticks.
- Start (eat, a=1): b=1 -> state (flags 00, suffix '1'), digits N unchanged. b=0 -> (00,'0') with digits N+1.
- (00,'1') and (10,'1') [same table]: low digits (low first) 00 -> (10,'0'); 01 -> (10,'1'); 10 -> J(11,A=[]);
  100 -> (11,'00'); 1^k 0 0^z (k>=2) -> J(10, A=0^(k-2) 1 0^z ...) [e.g. 1110 -> J10 A=01, 11100 -> J10 A=010];
  1100 -> (10,'00100').
- (00,'0') / (10,'0'): read 1 digit d -> (same flags, suffix d+'100') i.e. '0100'/'1100' = MISALIGNED states
  (suffix contains a shifted word). probe14 cannot start from '0100' correctly (aligned synthetic X) -> '?'.
- (11,'00'): '' -> J(11,A=1) ; 0 -> (11,'00100').
- (10,'00100'): 0^z -> J(10, A=0 1 0^z).
- (00,'1100'): 0 -> J(00,[]); 00 -> (00,'00'); 1^k 0 0^z -> J(01, ...); 100 -> (01,'00100').
- Size: like 49767 (dozens of step families). Needs gen_fam/famdata generalized to 3-cell words, gap '0', 11-cell
  headers, state D, misaligned suffixes, and junction endpoints.

## 14216 Lean progress (08:40Z)
- py/gen_junction.py -> lean/Junction.lean (48 symtm lemmas j{h}_{mid,midz,top}{,w}_{odd,even}; count_first=True is
  essential: without it >10 min, with it 13 s; 866 KB, not backed up (regenerate)). Helper /home/user/work/lc14.sh.
- lean/JunctionPhase.lean (backup in port/lean14216/): Jt T := cons false (cons true (encU T blank)); jcarry_mid,
  jcarry_top (list form, glue by simp with rot_000, rot_01, rep_succ_r); kit (val_append, val_inj, ones_of_val,
  inc_rt, lead_split, encU_pad, val_pad); jtop_finish; jphase_step; **jphase**: from tcfg H A v (Jt T) R with
  2^(|A|+1+|T|) <= X + val v < 2^K reach tcfg H u (rf |v| false) blank R, |u| = K, val u = X + val v,
  X = val (A ++ true :: T). COMPILES.
- Next: reading steps from the start to the junction form (bfs14.py table in NOTES above), copy step (a = 0).

## 14216 reading: second gap (09:00Z), tail14.py
- State (00,'0') is NOT a reading state: it is a tick configuration with gap '00' (the counter's words end two cells
  before the head). Each visit (00,'0') -> '0100' -> ... is one tick (D+1, V length unchanged): '0000'->'0100',
  '0000100'->'0100000' = increment in the grid shifted by one cell. So b = 0 eats start with a phase in the
  gap-'00' geometry. Rebuilder.candidate() tries gaps G, G0, G00 for this reason.
- Next: survey with tick configurations of BOTH gaps ('0' and '00') recognised and phases jumped (learn the gap-'00'
  tick rules with c.learn(("00", H))), then redo the BFS of reading states as (gap, flags, suffix).

## 14216 READING AUTOMATON FOUND (model14.py, matches closed.py on 40k random macro steps)
Canonical tick forms: K1 f A v T := L enc(T) '1' enc(A) 0 D> H(f) V  (junk '1', A aligned to the gap) and
Jt (junk '10').  Only flags 00 and 10 occur with junk '1'.  s(00) = 010, s(10) = 000 (bits, low first).
- copy (a=0): N + 1 in Jt form (b=0: N = T 0 1^k -> Jt(T, A=0^k), flags 10; b=1: N = T 1 0^z 0 1^k ->
  Jt(T, A=0^k 1 0^z), flags 11), V = 1^(n+1).  Then jphase.
- eat b=1: Z(00) (K1 with A = []), T = N, V = 1^n.   eat b=0: N = T 0 1^k -> K1(00, A = 0^(k+1), T), V = 1^n.
- K1 with |A| = w >= 1: phase fills A to 1^w (V -= 2^w-1-val A), then the crossing by w (i = w div 2):
  w odd:  T = x 1^j 0 0^z 1 T2 -> Jt(flags 0x, A' = 0^j 1 0^z, T2), V' = x 1^(3i) s(f) ++ V
  w even (Z = w 0):
    0 1 T2            -> Z(10, T2),                         V' = 1^(3i) s(f) ++ V
    0 0 0^z 1 T2      -> K1(10, A' = 1 0^z, T2),             V' = 0 1^(3i-1) s(f) ++ V (i>=1); i=0: f=00 100++V, f=10 111++dec V
    1 y 1^j 0 0^z 1 T2 -> Jt(flags 1(not y), A' = 0^j 1 0^z, T2), V' = 0 1^(3i) s(f) ++ V
- Then jphase: n' = |V|, N'+V' = val(A' ++ 1 :: T2) + val V.
Crossing lemmas found by xb2.py (BFS over T's low digits with random rest, V's low bits random: no dependence
except the i=0 f=10 E-b case which decrements V).
