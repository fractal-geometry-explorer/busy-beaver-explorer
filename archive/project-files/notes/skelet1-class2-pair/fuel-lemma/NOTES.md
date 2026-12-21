# Fuel lemma for 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- (thread "Prove the Skelet 1-like fuel lemma", 9 Dec 2026)

## Tools (this folder)
- `Dump.lean`: run with the holdout's compiled lib (`lean --load-dynlib=out/native/lib.so Dump.lean` from the lean
  dir, LEAN_PATH as in check_native.sh) to dump every event of the Lean visible run (`avstep`, bound 2^28):
  `m kind |vis| |ds| ...` per line; kind c = carry-type special, o = overflow with abstract leftover (hidden count +1),
  v = overflow with exact leftover (visitor, hidden count unchanged). 77 s for all 4,468,397 events.
  `ev.txt.gz`: (m, kind) per event.
- `rsim.cpp` (C++/GMP, ~100x the Python): the untrimmed abstract run R from checkpoint 5000 (`ck5000.txt`),
  aligned with the Lean events, reporting TM10 quantities of the hidden digits at each event start.
  `rsim2.cpp` also logs deep events other than drops. Build: `g++ -O2 rsim.cpp -lgmpxx -lgmp` (needs libgmp-dev);
  run in a folder with ck5000.txt and ev.txt: `./rsim NE EVERY LO`.

## Facts from the visible run
- Never a cut after event 0 and never a merge into the hidden part; the hidden part changes only by +1 at each `o`.
- Rebuild kinds alternate strictly o, v, o, v (1,789,581 o and 1,789,582 v). Phase lengths F (arrivals between
  rebuilds, rebuild pass included) are powers of 2: 32768 (events 1-1908), 16384, 4096 (to event 62,074), then
  unequal pairs: (o-phase 8192, v-phase 2048), later (2048, 512), (1024, 256), (512, 512), (1024, 1024), ...

## TM10 invariant, regime 1 (events 0 to 62,083): holds exactly with margin 2
With r_i = Rof(hidden digits above i) + 2^h * (F_rem - 1) (h = hidden digits above i) and Rd, ub as in busycoq
Sk1Class2_v2 (TM10):
- o-phase (ends with O-M, hidden count +1) = TM10 phase A: v - Rd - 1 >= 2^(h+1) F and ub odd, every hidden digit;
- v-phase (ends with wall, visitor) = TM10 phase B: ub >= 2^(h+1) F and (v + k) odd, every hidden digit.
Checked on R at every event 0..62,083. Derivation: these are preserved iff F_o >= F_v >= F_o(next).

## Regime 2 breaks it (event 62,084)
Token view: every value keeps its parity along its path (touches per phase odd, u-gains even) except values
merged by drops, whose parity is the sum of two. Class alpha = v-slot in o-phases / u-slot in v-phases; class beta
the other way. Net change per cycle: alpha 2^(h+1)(F_v - F_o) + 1, beta 2^h(F_o - 2 F_v) + 1.
- Regime 1 (F_o = F_v): beta tokens run out in v-phases (drops, parity guaranteed); alpha tokens are stable, get
  merged at drops, and about a third of them are even.
- From event 62,076 (F_o = 8192, F_v = 2048) alpha tokens lose 2^(h+1)*6144 per cycle and run out in o-phases.
  The even ones run out as d1(u,1) -> d0(u,0): at event 62,084 R makes a deep d0(0,.) 3 digits above the LSB.
- From there R runs a nested deep counter inside the hidden part: repeated deep O-Z / wall-Y / carry
  (4,866 of each in the first part of event 62,085), and its top climbs: 3 digits above the LSB at the start,
  2,709 digits up (hidden part 10,914 digits, cut ~8,200 digits above the LSB originally) after ~15 min of
  simulation, still inside event 62,085.

So the HidHyp `deliver` statement cannot be discharged by a TM10-type (single counter) invariant after event
62,084: the hidden part is itself a stack of counters there. Whether the nested level reaches the visible part
(which would contradict the arrival schedule the Lean run assumes) is being checked by running rsim2 further.

## Regime 3: the fresh deep counter (9 Dec, rsim3, about 25 CPU minutes)

After event 62,084 the bottom of the tape is a fresh counter, then an item `Y n` with n about 2^8222
(n has 2,477 decimal digits), then the 8,206 old hidden digits. Each O-Z turns the fresh counter's top
`d0(u,0)` into the next `Y` and decrements n by exactly 1; each wall-Y turns `Y n` into `d1(n,1)`.
Measured: 22,000 O-Z steps in about 25 minutes, Y descends to depth about 0.12 per O-Z (depth 2,666 after
22,000), the fresh counter's digits are about 2^depth, and the old digits are never touched (gap stays 8,206).
So event 62,085 needs about 2^8222 O-Z cycles unless the fresh counter reaches the old digits first: far
beyond direct simulation, so no long run was started. Next step is a closed form for this Y-driven counter.
Log: rsim3_deep_log.txt.gz (Y values replaced by their digit count). Source: rsim3.cpp.

## Regime 3, accelerated rule (9 Dec, fresh4.cpp)

Correction to the paragraph above: the old digits are not idle. State st_cyc1.txt.gz = just after the first O-Z of
visible event 62,085 (bottom: 4 fresh items, `Y n0` with n0 about 2^8219.13, then 8,203 old hidden digits, then the
visible part). Observed rule, checked exactly every cycle (fresh4 stops on any deviation): one cycle =
1 O-Z + 1 carry + 1 wall-Y + about 0.88 drops, and per cycle
- `Y n` loses exactly 1;
- the old digits above Y gain exactly 1 as a binary counter (TM10 carry: digit j loses about N/2^j of v, gains
  half that in u).
The fresh counter below Y grows about 0.12 digits per cycle with a about 2^depth. A copy truncated to 100 old digits
plus a sentinel reproduces the full run exactly (checked to cycle 1000), 50x faster.
Verified regular through cycle 70,000 (depth 8,429, a about 2^8433; past the depth where the original counter broke).

Consequences, if the rule keeps holding (the fresh counter's own regularity is NOT proved):
- The 8,203 old hidden bits are all 0 at st_cyc1, so the first arrival at the visible part comes after exactly
  2^8203 cycles. Event 62,085 needs 2,048 arrivals: about 2^8214 cycles.
- Fuel: old digit 0 has v about 2^8218.32 (the tightest); Y lasts 2^8219.13 cycles. Weighting arrivals by
  2^H (H = hidden old digits, +1 per o-event) along ev.txt: digit 0 runs out around visible event 62,092 and Y
  around 62,094. So the hidden part delivers a handful more events, then breaks again (another regime change),
  far short of the 2^31.8 arrivals the trimmed run's halt needs.
