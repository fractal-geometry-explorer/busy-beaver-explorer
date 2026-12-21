# E1 cluster: 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- (and three holdouts with identical run statistics in res66.txt:
# 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---, 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---, 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---)

## 4 December, ~20:00 UTC (thread "Find closed sets when one stack settles")
- `rt.c` (D-record style dump, here records in state C at the right end). Tape at C-records: a `10` sea with isolated
  doubles, D = `00`, J = `11`; the right end is `...J |2`. The tape grows only to the right (4 cells per record).
- Parity of gaps is automatic for a sea with isolated doubles (same type: odd gap, different type: even gap).
  Extra regularity seen on 300M steps (10,312 C-records): every J-J gap is 3 mod 4 (3, 7, 11, big ones all 3 mod 4);
  D-D, D-J, J-D gaps take both residues.
- Dynamics: between collisions exactly one gap shrinks by 2 per record, in a ruler pattern (gap i every 2^i records):
  feature i moves left 2 cells each time the carry reaches it. When a gap gets small, collisions rewrite locally or
  flip a whole run of features (D...D -> J...J) near the left end.
- Random tapes (`rnde2.c`, 12 random features, 5e6 steps): halts 23/200 (gaps up to 16), 5/200 (up to 60); with all
  J-J gaps 3 mod 4: 15/200 and 3/200, so that residue alone is not the shield. `rnde3.c` prints the halts: all are
  F reading 1 at the left edge of a long block of 1s written mid-sweep (the 1-runs of length up to 8102 in res66).

## ~20:45 UTC: the trip as a counter
- `trip.c` / `arr.c`: each trip (C-record to C-record) a zigzag front erases sea to `11` from the right end, 12 cells
  per bounce, then one rightward pass restores the sea. At each feature the front arrives in a fixed local state:
  D-feature: `B 00|1111` = pass, `D 00|1011` = stop; arrival is B when the gap from the previously passed feature is
  3 mod 4, D when it is 1 mod 4. J-feature: arrival D (gap 2 mod 4), E (gap 0 mod 4), F (J-J gap 3). Every feature
  in the swept range moves 2 cells left, so the trip is a binary-counter increment whose digits are gaps mod 4; a gap
  that keeps shrinking eventually becomes small and triggers a collision.
- Gaps mod 12 on 10,312 C-records: D-D odd (all residues), J-D even (all), J-J 3/7/11 (3 mod 4), D-J 0 or 6 mod 12
  except 28 cases (gaps 356, 730, 950, 1358). The last J sits 1 mod 12 from the right end.
- Random tapes with D-J = 0 mod 6, J-J = 3 mod 4, gaps >= 12: 0/400 halts (gaps up to 16), 2/400 (gaps up to 40);
  without the gap floor: 36/400 and 12/400. Some halts happen in pure sea at the edge of the 1-block, so the front's
  phase is set by the passed features, not only by the gap in front of it.
- `rwlcps` (LEN 2; T 2-12; M 2, 6, 12; K up to 12): every run reaches a halt in the abstraction. The traces mix
  1-block residues on the right with sea residues on the left that the real orbit ties together.

## ~20:55 UTC: verdict for now
- The leftmost gaps are the most significant digits: on 3e8 steps the first gaps go 60, 375, 835, 587 -> 57, 359, 807,
  527 while carries that reach the left end flip a whole run of D features to J and add features (10 -> 14). The
  leftmost gap shrinks by 2 per carry that reaches it, so the next left-end collision with a small gap is
  exponentially far away, and its input (the residues of all other gaps at that time) is effectively arbitrary.
- Random tapes that respect every observed residue rule (D-J 0 mod 6, J-J 3 mod 4, gaps >= 12) still halt at the left
  end after 1e6-2e6 steps (`rnde4.c` prints them). So, as for the defect-sea pair, halting is decided by rare far-future
  collisions, which fits the halt-time estimate (<1e-3) in notes/halt-time-estimates-20261130.md. No closed set is in
  sight; a certificate would have to prove that every left-end collision the counter can feed is safe, and the
  random tests say some are not.
