# Results

93 specs. Columns: the orbit from the start against the raw run; fuzzed states inside the lemma's hypothesis that the raw run confirmed; mismatches / unconfirmed (raw run did not arrive within the per-state budget).

| machine | lemma | orbit | fuzz confirmed | mismatch / unconfirmed |
|---|---|---|---|---|
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | Macro.lean: halts_iff (nxt_sound, nxt_halt for a ≥ 2): the Antihydra walk | 21 states to map step 20, 1,000,000,000 raw steps, budget | 555 steps, 10 halts | 0 / 0 |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | BitModel.lean: halts_iff_model (next on the word at a turn) | 349 states to map step 4740, 103,884,289 raw steps, map step cap (1500) | 497 steps, 103 halts | 0 / 0 |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | Blocks.lean: halts_iff (next_sound, none_halts for every block frame) | 493 states to map step 19398660, 58,718,674 raw steps, map step cap (10000000) | 361 steps, 35 halts | 0 / 0 |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | Blocks.lean: halts_iff (next_sound, none_halts for every block frame) | 493 states to map step 19398660, 59,262,434 raw steps, budget | 371 steps, 34 halts | 0 / 0 |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | Blocks.lean: halts_iff (next_sound, none_halts for every block frame) | 394 states to map step 1640250, 1,000,000,000 raw steps, budget | 417 steps, 19 halts | 0 / 0 |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | Cascade.lean: halts_iff (orbit of F on lists of block sizes) | 318 states to map step 1650, 1,000,000,000 raw steps, budget | 526 steps, 9 halts | 0 / 0 |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | PhaseMap.lean: halts_iff through CP.next_lands (tools/lean/TM/ClockPhase.lean). CP.next takes least witnesses by classical choice; fzNext computes the same value by counting P-steps (Piter is monotone, Piter_none_mono), with caps instead of the unbounded searches. | 25 states to map step 24, 11,970,081 raw steps, map undefined at orbit state 24 | 522 steps, 78 halts | 0 / 0 |
| `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | PhaseMap.lean: halts_iff through CP.next_lands (tools/lean/TM/ClockPhase.lean). CP.next takes least witnesses by classical choice; fzNext computes the same value by counting P-steps (Piter is monotone, Piter_none_mono), with caps instead of the unbounded searches. | 29 states to map step 28, 2,114,623 raw steps, map undefined at orbit state 28 | 596 steps, 4 halts | 0 / 0 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | PhaseMap.lean: halts_iff through CP.next_lands (tools/lean/TM/ClockPhase.lean). CP.next takes least witnesses by classical choice; fzNext computes the same value by counting P-steps (Piter is monotone, Piter_none_mono), with caps instead of the unbounded searches. | 303 states to map step 374, 27,179,967 raw steps, map step cap (400) | 570 steps, 30 halts | 0 / 0 |
| `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map) | 305 states to map step 448, 1,000,000,000 raw steps, budget | 298 steps, 16 halts | 0 / 0 |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | DMMap.lean: halts_iff (step_state for every C k a b) | 373 states to map step 18948, 1,000,000,000 raw steps, budget | 528 steps, 72 halts | 0 / 0 |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map) | 493 states to map step 19398660, 116,518,209 raw steps, budget | 538 steps, 0 halts | 0 / 0 |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map) | 383 states to map step 42628, 1,000,000,000 raw steps, budget | 298 steps, 47 halts | 0 / 0 |
| `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` | DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map) | 382 states to map step 40260, 1,000,000,000 raw steps, budget | 536 steps, 18 halts | 0 / 0 |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map) | 403 states to map step 132612, 1,000,000,000 raw steps, budget | 236 steps, 4 halts | 0 / 0 |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map) | 423 states to map step 378884, 1,000,000,000 raw steps, budget | 239 steps, 2 halts | 0 / 0 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | Map.lean: halts_iff (map_step for every (side, n, k)) | 361 states to map step 11844, 1,000,000,000 raw steps, budget | 252 steps, 10 halts | 0 / 0 |
| `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | HaltIff.lean: halts_iff_stuck (next on Ev F a b with a even, a ≥ 2, b ≥ 1, with step counts) | 33 states to map step 32, 1,000,000,000 raw steps, budget | 125 steps, 3 halts, step counts on 272 | 0 / 0 |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | EventMap.lean: visit_sound, visitHalts_sound (no halts-iff: not_halts_of_run only) | 326 states to map step 1336, 1,000,000,000 raw steps, budget | 582 steps, 1 halts | 0 / 0 |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | Events.lean: halts_iff (F: an event, or one machine step, on run-length states) | 307 states to map step 522, 1,000,000,000 raw steps, budget | 312 steps, 13 halts | 0 / 0 |
| `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` | Events.lean: halts_iff (F: an event, or one machine step, on run-length states) | 307 states to map step 522, 1,000,000,000 raw steps, budget | 313 steps, 9 halts | 0 / 0 |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | EvIff.lean: halts_iff (hstep for every state of the event map) | 19 states to map step 18, 1,000,000,000 raw steps, budget | 589 steps, 2 halts | 0 / 9 |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | F10-doubling/lean/Doubling.lean: haltsX_iff (soundX for every Good frame of the shared map F10.nxt) | 414 states to map step 236804, 1,000,000,000 raw steps, budget | 419 steps, 1 halts | 0 / 0 |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | F10-doubling/lean/Doubling.lean: haltsY_iff (soundY for every Good frame of the shared map F10.nxt) | 433 states to map step 757764, 1,000,000,000 raw steps, budget | 419 steps, 1 halts | 0 / 0 |
| `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | Frame.lean: halts_iff (next_sound for every token state) | 493 states to map step 19398660, 124,977,453 raw steps, map step cap (10000000) | 593 steps, 7 halts | 0 / 0 |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | Macro.lean: halts_iff (g_step for b ≠ 1, c ≥ 1; halt at b = 1) | 17 states to map step 16, 1,000,000,000 raw steps, budget | 535 steps, 16 halts | 0 / 16 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | Macro.lean: halts_iff (f on P n) | 24 states to map step 23, 1,000,000,000 raw steps, budget | 298 steps, 6 halts | 0 / 0 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | Macro.lean: halts_iff_mstep (mstep_sound, mstep_halt for every state) | 26 states to map step 25, 1,000,000,000 raw steps, budget | 577 steps, 23 halts | 0 / 0 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | Macro.lean: halts_iff (next on Dc k 0 z) | 37 states to map step 36, 1,000,000,000 raw steps, budget | 592 steps, 8 halts | 0 / 0 |
| `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB` | Macro.lean: next_sound for the macro step on X ls n cs, with its step count (behind halts_iff_run and the super step) | 376 states to map step 26052, 1,000,000,000 raw steps, budget | 589 steps, 1 halts, step counts on 589 | 0 / 0 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | Map.lean: halts_iff_orbit (map_step for every p and r ≥ 1) | 48 states to map step 47, 1,000,000,000 raw steps, budget | 563 steps, 20 halts | 0 / 0 |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | Map.lean: halts_iff (G on every node e fs b rest, s fs m rest) | 356 states to map step 8884, 1,000,000,000 raw steps, budget | 281 steps, 3 halts | 0 / 0 |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | Map.lean: halts_iff (G on every node v gs bs) | 441 states to map step 1060868, 1,000,000,000 raw steps, budget | 572 steps, 28 halts | 0 / 0 |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | Map.lean: halts_iff (next_reach; halt at m = 1, n % 3 = 1) | 17 states to map step 16, 1,000,000,000 raw steps, budget | 539 steps, 5 halts | 0 / 0 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | Map.lean: halts_iff (next_ok, next_halt for every a b c k) | 349 states to map step 24300, 1,000,000,000 raw steps, budget | 449 steps, 5 halts | 0 / 0 |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | Map.lean: halts_iff (F_sem for every Good node) | 326 states to map step 1336, 1,000,000,000 raw steps, budget | 207 steps, 9 halts | 0 / 0 |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | Map.lean: halts_iff (round_ok, round_halt for every a c) | 26 states to map step 25, 1,000,000,000 raw steps, budget | 241 steps, 13 halts | 0 / 0 |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | Map.lean: halts_iff (step_rel for every state) | 203 states to map step 202, 1,000,000,000 raw steps, budget | 600 steps, 0 halts | 0 / 0 |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | Map.lean: halts_iff (F on S c p b) | 330 states to map step 1928, 1,000,000,000 raw steps, budget | 594 steps, 6 halts | 0 / 0 |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | Map.lean: halts_iff (G on every node v gs bs) | 440 states to map step 1022980, 1,000,000,000 raw steps, budget | 552 steps, 48 halts | 0 / 0 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | Map.lean: halts_iff (sample_step for every p, r ≥ 1, with its step count) | 42 states to map step 41, 1,000,000,000 raw steps, budget | 527 steps, 17 halts, step counts on 565 | 0 / 0 |
| `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | Map.lean: next_sound on Ev n T with its step count (the map behind halts_iff_hybrid) | 31 states to map step 30, 1,000,000,000 raw steps, budget | 573 steps, 0 halts, step counts on 573 | 0 / 0 |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | Map.lean: halts_iff (next_ok, next_halt for every a b c) | 353 states to map step 40500, 1,000,000,000 raw steps, budget | 541 steps, 5 halts | 0 / 0 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | Map.lean: halts_iff (sample_step for every p, r ≥ 1, with its step count) | 37 states to map step 36, 1,000,000,000 raw steps, budget | 537 steps, 5 halts, step counts on 565 | 0 / 0 |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | MapG.lean: halts_iff (phiG on phase starts PS M (enc T), M ≥ 5) | 9 states to map step 8, 1,000,000,000 raw steps, budget | 598 steps, 2 halts | 0 / 0 |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | MapThm.lean: halts_iff (mstep on Kc x m s) | 360 states to map step 11252, 1,000,000,000 raw steps, budget | 592 steps, 8 halts | 0 / 0 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | Model.lean: halts_iff (nxt on the X, Y, Z states) | 361 states to map step 72900, 1,000,000,000 raw steps, budget | 336 steps, 4 halts | 0 / 0 |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | Model.lean: halts_iff_model, halts_iff_runM (bounceM on every counter state) | 380 states to map step 35524, 1,000,000,000 raw steps, budget | 599 steps, 1 halts | 0 / 0 |
| `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` | Converse.lean: halts_iff_stuck (phase_sound on PN d M Y; a stuck phase halts) | 36 states to map step 35, 1,000,000,000 raw steps, budget | 320 steps, 0 halts | 0 / 242 |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | Orbit.lean: halts_iff (next on X 1 N, N even) | 15 states to map step 14, 1,000,000,000 raw steps, budget | 145 steps, 5 halts | 0 / 0 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | Orbit.lean: halts_iff (step_rel for every state A a, S a cs, raw) | 17 states to map step 16, 1,000,000,000 raw steps, budget | 206 steps, 2 halts | 0 / 0 |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | Phase1.lean: halts_iff_orbit (next on S n, n ≥ 1) | 6 states to map step 5, 13,299 raw steps, map step cap (5) | 85 steps, 4 halts | 0 / 0 |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | Phases.lean: halts_iff (next_sound for every phase; e x z with z ≤ 1 halts) | 351 states to map step 5924, 1,000,000,000 raw steps, budget | 235 steps, 9 halts | 0 / 0 |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | Phases.lean: halts_iff (next_sound for every phase; e x z with z ≤ 1 halts) | 351 states to map step 5924, 1,000,000,000 raw steps, budget | 236 steps, 8 halts | 0 / 0 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | Phases.lean: halts_iff (next_sound for every phase; ps a c with c ≤ 1 halts) | 353 states to map step 7108, 1,000,000,000 raw steps, budget | 552 steps, 2 halts | 0 / 0 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | Phases.lean: halts_iff (next_sound for every frame) | 440 states to map step 1022980, 1,000,000,000 raw steps, budget | 597 steps, 3 halts | 0 / 0 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | Phases.lean: halts_iff (next_sound for every phase; e x z with z ≤ 1 halts) | 351 states to map step 5924, 1,000,000,000 raw steps, budget | 235 steps, 8 halts | 0 / 0 |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | Phases.lean: halts_iff (next_sound for every phase; e x z with z ≤ 1 halts) | 351 states to map step 5924, 1,000,000,000 raw steps, budget | 233 steps, 8 halts | 0 / 0 |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | Phases.lean: halts_iff (next_sound for every frame) | 448 states to map step 1667076, 1,000,000,000 raw steps, budget | 522 steps, 9 halts | 0 / 0 |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | Iff.lean: halts_iff (pstep on P n, with its step count) | 14 states to map step 13, 1,000,000,000 raw steps, budget | 281 steps, 6 halts, step counts on 281 | 0 / 0 |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | Reduce.lean: halts_iff (mstep on gap b ls rs with Inv) | 384 states to map step 44996, 1,000,000,000 raw steps, budget | 335 steps, 0 halts | 0 / 0 |
| `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` | Reduce.lean: not_halts_of_orbit (next_sound on C z y with its step count; only the no-halt direction is proved) | 30 states to map step 29, 1,000,000,000 raw steps, budget | 599 steps, 0 halts, step counts on 599 | 0 / 0 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | Reduction.lean: halts_iff (next on (k, u, v), u at least 3) | 34 states to map step 33, 1,000,000,000 raw steps, budget | 197 steps, 16 halts | 0 / 0 |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | Reduction.lean: halts_iff (next on r n m and z k) | 22 states to map step 21, 1,000,000,000 raw steps, budget | 176 steps, 4 halts | 0 / 0 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | Reduction.lean: halts_iff (K_step with its step count; halt at a = 1) | 57 states to map step 56, 1,000,000,000 raw steps, budget | 581 steps, 18 halts, step counts on 581 | 0 / 0 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | Reset.lean: halts_iff (next on Ph x c six) | 33 states to map step 32, 1,000,000,000 raw steps, budget | 233 steps, 5 halts | 0 / 0 |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | Reset.lean: halts_iff (F on the nodes z t and rs d) | 22 states to map step 21, 1,000,000,000 raw steps, budget | 181 steps, 6 halts | 0 / 0 |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | Round.lean: next_sound on token words (the round map) | 7 states to map step 6, 1,000,000,000 raw steps, budget | 538 steps, 0 halts | 0 / 12 |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | Round.lean: halts_iff (round_ok for every Valid i j J) | 38 states to map step 37, 1,000,000,000 raw steps, budget | 190 steps, 19 halts | 0 / 0 |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | Round.lean: halts_iff (next on E m k) | 26 states to map step 25, 1,000,000,000 raw steps, budget | 594 steps, 6 halts | 0 / 0 |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | Reduction.lean: round_next and round_halt for roundMap (behind halts_iff) | 1 states to map step 0, 51 raw steps, map undefined at orbit state 0 | 16 steps, 0 halts | 0 / 0 |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | Stack.lean: phi_sound (the stack map on SC s) and Twins.lean: blankC (the run from blank tape in state C reaches the first stack) | 14 states to map step 13, 1,000,000,000 raw steps, budget | 572 steps, 0 halts | 0 / 0 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | Stack.lean: phi_sound (the stack map on SC s) and Twins.lean: blankD (the run from blank tape in state D reaches the first stack) | 15 states to map step 14, 1,000,000,000 raw steps, budget | 561 steps, 0 halts | 0 / 0 |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | Stack.lean: phi_sound (the stack map on SC s) and Twins.lean: blankA (the run from blank tape in state A reaches the first stack) | 17 states to map step 16, 1,000,000,000 raw steps, budget | 566 steps, 0 halts | 0 / 0 |
| `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` | Stack.lean: phi_sound (the stack map on SC s) and Twins.lean: blankF (the run from blank tape in state F reaches the first stack) | 16 states to map step 15, 1,000,000,000 raw steps, budget | 552 steps, 0 halts | 0 / 0 |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | Orbit.lean: sweep_sound on E S p q r and Model.lean: from_P on P n, with exact step counts (the round map behind the reduction to G) | 111 states to map step 110, 1,000,000,000 raw steps, budget | 528 steps, 0 halts, step counts on 528 | 0 / 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 66 steps, 0 halts, step counts on 70 | 0 / 0 |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | Visit.lean: halts_iff (visit_sound_big: first run even and ≥ 12, other runs ≥ 1) | 309 states to map step 596, 403,483 raw steps, map step cap (600) | 265 steps, 6 halts | 0 / 0 |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` | Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context | not run | 86 steps, 0 halts, step counts on 88 | 0 / 0 |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | Walk.lean: wstep_good (one step of the base 31/10 walk on cfgW w, w ok) and BlankRun.lean: blank_to_17 | 13 states to map step 12, 1,000,000,000 raw steps, budget | 526 steps, 1 halts | 0 / 0 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | Wave.lean: halts_iff (next_some, next_none for every list with Inv) | 334 states to map step 2520, 1,000,000,000 raw steps, budget | 533 steps, 5 halts | 0 / 0 |
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | Wave.lean: halts_iff (next_some, next_none for every list with Inv) | 310 states to map step 633, 1,000,000,000 raw steps, budget | 574 steps, 1 halts | 0 / 0 |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | Wave.lean: halts_iff (next_some, next_none for every list with Inv) | 310 states to map step 633, 1,000,000,000 raw steps, budget | 574 steps, 1 halts | 0 / 0 |

## Needs a look

- `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`: rule unconfirmed: H140108.fam_loop m=45 j=13 l=33: not there after 20000000 steps
- `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`: rule unconfirmed: H140108.orbit_reach n=33 d=22 M=26 Y=8355717: not there after 20000000 steps
- `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`: rule unconfirmed: H155226.epoch_halt A=19: not there after 20000000 steps
- `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`: rule unconfirmed: H155226.epoch_sound A=20 A'=29899: not there after 20000000 steps
- `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`: rule unconfirmed: H145825.orbitG_val f=29 k=11 n=5 g=24303: not there after 20000000 steps
- `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`: rule unconfirmed: H145825.running_of_orbitG f=3 k=13 g=77479: not there after 20000000 steps
- `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`: rule unconfirmed: H145825.running_of_orbitG f=5 k=14 g=116222: not there after 20000000 steps
- `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`: rule unconfirmed: H95029.rounds n=5 R=TM.app [true, false, false, false, false.. a=31 k=2: not there after 20000000 steps
- `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`: rule unconfirmed: H95029.rounds n=12 R=TM.app [false, true, false, true] TM.bla.. a=2 k=4: not there after 20000000 steps
- `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`: rule unconfirmed: H95029.rounds n=9 R=TM.app [true, false, true, true, false] .. a=4 k=2: not there after 20000000 steps
- `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`: rule unconfirmed: H25221.W_pow_halts j=13 R=TM.app [false, true, true, true] TM.blan..: not there after 20000000 steps
- `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`: rule unconfirmed: H166535.orbit_reach i=19 m=11273 n=856723: not there after 20000000 steps
- `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`: rule unconfirmed: H166535.orbit_reach i=8 m=11292 n=5: not there after 20000000 steps
- `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`: rule unconfirmed: H166535.orbit_reach i=7 m=1 n=16931: not there after 20000000 steps
- `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`: rule unconfirmed: H48709.orbit_run i=40 k=122890 z=146: not there after 20000000 steps
- `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`: rule unconfirmed: H48709.orbit_run i=38 k=54616 z=149: not there after 20000000 steps
- `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA`: rule unconfirmed: H35366.orbit_reach k=25 a=7616 c=22293: not there after 20000000 steps
- `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA`: rule unconfirmed: H35366.orbit_reach k=30 a=61956 c=34377: not there after 20000000 steps
- `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA`: rule unconfirmed: H174634.orbit_reached n=21 s=H174634.S2.r 24269 14: not there after 20000000 steps
- `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC`: rule unconfirmed: H135376.reaches_26041: not there after 20000000 steps
- `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC`: rule unconfirmed: H135376.reaches_26041: not there after 20000000 steps
- `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC`: rule unconfirmed: H135376.reaches_26041: not there after 20000000 steps

- `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` (evmap_279.py): unconfirmed: state H279.S.k6 445 1512 21 8: map says ok H279.S.k7 3358 1845 22 8; raw run not there after 20000000 steps
- `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` (evmap_279.py): unconfirmed: state H279.S.k6 445 1517 17 3: map says ok H279.S.k7 3368 1850 18 3; raw run not there after 20000000 steps
- `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` (evmap_279.py): unconfirmed: state H279.S.k6 450 1512 17 3: map says ok H279.S.k7 3360 1849 18 3; raw run not there after 20000000 steps
- `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` (macro_101957.py): unconfirmed: state 2738 1: map says ok 6848 1; raw run not there after 2000000000 steps
- `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` (macro_101957.py): unconfirmed: state 2736 1: map says ok 6843 1; raw run not there after 2000000000 steps
- `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` (macro_101957.py): unconfirmed: state 2992 2: map says ok 7484 1; raw run not there after 2000000000 steps
- `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` (orbit_140108.py): unconfirmed: state (32, 35, 35): map says ok (33, 35, 8589934627); raw run not there after 20000000 steps
- `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` (orbit_140108.py): unconfirmed: state (24, 33, 54): map says ok (25, 33, 33554486); raw run not there after 20000000 steps
- `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` (orbit_140108.py): unconfirmed: state (27, 35, 26): map says ok (28, 35, 268435482); raw run not there after 20000000 steps
- `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` (round_130046.py): unconfirmed: state [H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q]: map says ok [H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.K, H130046.Tok.K, H130046.Tok.K, H130046.Tok.K, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q]; raw run not there after 20000000 steps
- `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` (round_130046.py): unconfirmed: state [H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q]: map says ok [H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.V, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q]; raw run not there after 20000000 steps
- `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` (round_130046.py): unconfirmed: state [H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q]: map says ok [H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.K, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.V, H130046.Tok.Q, H130046.Tok.V, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q, H130046.Tok.Q]; raw run not there after 20000000 steps

## Outside the hypothesis

States outside the lemma's hypothesis where the map's value and the raw run differ. The lemma does not speak there, so these are not errors; they show that the hypothesis is needed.

- `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` (antihydra_pair.py): 16 of 35
- `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` (cascade_95916.py): 1 of 65
- `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` (emap_13743.py): 251 of 472
- `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` (f10_25221.py): 14 of 180
- `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` (f10_78424.py): 14 of 180
- `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` (macro_101957.py): 3 of 33
- `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` (macro_144815.py): 1 of 1
- `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` (map_107208.py): 17 of 17
- `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` (map_21883.py): 18 of 384
- `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` (map_53489.py): 17 of 56
- `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` (map_86694.py): 29 of 58
- `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` (orbit_167198.py): 155 of 155
- `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` (phase1_87254.py): 1 of 1
- `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` (reduction_151747.py): 32 of 387
- `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` (reduction_31371.py): 1 of 1
- `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` (reset_130861.py): 7 of 362
- `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` (round_159080.py): 36 of 391
- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` (visit_114051.py): 1897 of 1899
- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` (visit_115768.py): 1897 of 1899
- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` (visit_12989.py): 1897 of 1899
- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` (visit_132708.py): 1897 of 1899
- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` (visit_156951.py): 1897 of 1899
- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` (visit_170624.py): 444 of 448
- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` (visit_173562.py): 1897 of 1899
- `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` (visit_175628.py): 190 of 329
- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` (visit_25839.py): 1897 of 1899
- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` (visit_26817.py): 1897 of 1899
- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` (visit_69987.py): 1897 of 1899
- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` (visit_95020.py): 1897 of 1899
- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` (visit_95740.py): 1897 of 1899
- `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` (wave_100296.py): 2 of 62

## Run lemmas, folder by folder (rules.py)

122 folders: 8734 lemmas, 104730 random instances, 104698 confirmed (96038 with the exact step count, 1232 halts), 0 mismatches, 32 unconfirmed.

| machine | lemmas | instances | confirmed | exact count | halts | mismatch / unconfirmed | run lemmas not tested |
|---|---|---|---|---|---|---|---|
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | 7 | 84 | 84 | 60 | 0 | 0 / 0 | none |
| `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | 991 | 11884 | 11884 | 11884 | 0 | 0 / 0 | 20 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` | 32 | 384 | 382 | 60 | 36 | 0 / 2 | 6 binder type not filled, 1 hypothesis not decidable |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | 32 | 384 | 384 | 252 | 0 | 0 / 0 | 4 binder type not filled |
| `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` | 18 | 216 | 216 | 204 | 0 | 0 / 0 | 14 binder type not filled |
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | 16 | 192 | 192 | 168 | 0 | 0 / 0 | 1 binder type not filled, 4 hypothesis not decidable |
| `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | 36 | 432 | 432 | 408 | 0 | 0 / 0 | 1 binder type not filled, 3 hypothesis not decidable |
| `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` | 50 | 600 | 600 | 600 | 0 | 0 / 0 | 1 binder type not filled |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | 14 | 158 | 158 | 132 | 2 | 0 / 0 | none |
| `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | 232 | 2784 | 2784 | 2784 | 0 | 0 / 0 | 13 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` | 42 | 504 | 504 | 504 | 0 | 0 / 0 | 1 error, 5 hypothesis not decidable |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` | 30 | 360 | 360 | 360 | 0 | 0 / 0 | 1 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` | 30 | 360 | 360 | 360 | 0 | 0 / 0 | 1 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` | 30 | 360 | 360 | 360 | 0 | 0 / 0 | 1 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` | 46 | 552 | 552 | 552 | 0 | 0 / 0 | 1 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | 46 | 552 | 552 | 552 | 0 | 0 / 0 | 1 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` | 29 | 348 | 348 | 348 | 0 | 0 / 0 | 2 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` | 29 | 348 | 348 | 348 | 0 | 0 / 0 | 2 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | 29 | 348 | 348 | 348 | 0 | 0 / 0 | 2 error, 1 hypothesis not decidable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | 29 | 348 | 348 | 348 | 0 | 0 / 0 | 2 error, 1 hypothesis not decidable |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` | 34 | 408 | 408 | 408 | 0 | 0 / 0 | 2 error, 1 hypothesis not decidable |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | 34 | 408 | 408 | 408 | 0 | 0 / 0 | 2 error, 1 hypothesis not decidable |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | 5 | 60 | 60 | 36 | 0 | 0 / 0 | 2 hypothesis not decidable |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | 34 | 399 | 399 | 372 | 3 | 0 / 0 | none |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | 24 | 288 | 288 | 156 | 24 | 0 / 0 | 4 binder type not filled, 2 hypothesis not decidable |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | 7 | 84 | 84 | 60 | 0 | 0 / 0 | none |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | 2 | 24 | 24 | 24 | 0 | 0 / 0 | 16 binder type not filled |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | 11 | 132 | 132 | 132 | 0 | 0 / 0 | none |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | 39 | 467 | 467 | 455 | 12 | 0 / 0 | none |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | 14 | 168 | 168 | 144 | 12 | 0 / 0 | 1 binder type not filled |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | 11 | 132 | 130 | 96 | 11 | 0 / 2 | 3 binder type not filled |
| `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` | 14 | 168 | 168 | 168 | 0 | 0 / 0 | none |
| `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` | 12 | 144 | 144 | 144 | 0 | 0 / 0 | 2 binder type not filled, 1 error, 1 hypothesis not decidable |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | 22 | 264 | 264 | 168 | 12 | 0 / 0 | 2 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | 37 | 444 | 441 | 336 | 36 | 0 / 3 | 4 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | 16 | 192 | 192 | 192 | 0 | 0 / 0 | none |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | 5 | 60 | 60 | 36 | 0 | 0 / 0 | 16 binder type not filled |
| `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` | 53 | 636 | 636 | 540 | 0 | 0 / 0 | 4 binder type not filled |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | 38 | 456 | 456 | 384 | 24 | 0 / 0 | 7 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | 12 | 144 | 144 | 144 | 0 | 0 / 0 | none |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 6 | 72 | 72 | 48 | 0 | 0 / 0 | 2 hypothesis not decidable |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 5 | 60 | 60 | 60 | 0 | 0 / 0 | 3 binder type not filled, 2 error, 2 hypothesis not decidable |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | 31 | 372 | 372 | 348 | 24 | 0 / 0 | 3 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` | 81 | 971 | 967 | 780 | 0 | 0 / 4 | 9 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | 26 | 312 | 312 | 288 | 24 | 0 / 0 | 3 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | 13 | 154 | 153 | 96 | 21 | 0 / 1 | 1 binder type not filled |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | 84 | 1008 | 1008 | 1008 | 0 | 0 / 0 | 4 binder type not filled |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | 27 | 323 | 320 | 180 | 12 | 0 / 3 | 1 binder type not filled |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | 41 | 492 | 492 | 348 | 24 | 0 / 0 | 12 binder type not filled, 1 error, 2 hypothesis not decidable |
| `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` | 286 | 3432 | 3432 | 3240 | 48 | 0 / 0 | 18 binder type not filled, 2 hypothesis not decidable, 1 no draw satisfied the hypotheses |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | 27 | 322 | 322 | 298 | 0 | 0 / 0 | 5 binder type not filled, 4 no draw satisfied the hypotheses |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | 67 | 793 | 793 | 504 | 1 | 0 / 0 | 6 binder type not filled |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | 20 | 240 | 238 | 156 | 12 | 0 / 2 | none |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | 12 | 144 | 144 | 120 | 0 | 0 / 0 | none |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 79 | 948 | 948 | 588 | 24 | 0 / 0 | 2 binder type not filled |
| `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` | 56 | 672 | 672 | 528 | 0 | 0 / 0 | 8 binder type not filled |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` | 97 | 1164 | 1164 | 1128 | 12 | 0 / 0 | 4 binder type not filled |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` | 144 | 1721 | 1721 | 1673 | 12 | 0 / 0 | 46 binder type not filled, 12 no draw satisfied the hypotheses |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | 144 | 1721 | 1721 | 1673 | 12 | 0 / 0 | 46 binder type not filled, 12 no draw satisfied the hypotheses |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | 33 | 394 | 394 | 240 | 12 | 0 / 0 | 4 binder type not filled |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | 18 | 216 | 216 | 204 | 12 | 0 / 0 | 2 binder type not filled |
| `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | 110 | 1320 | 1320 | 1116 | 0 | 0 / 0 | 4 binder type not filled |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | 0 | 0 | 0 | 0 | 0 | 0 / 0 | none |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | 74 | 878 | 878 | 756 | 26 | 0 / 0 | 7 binder type not filled, 5 no draw satisfied the hypotheses |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | 16 | 192 | 192 | 84 | 24 | 0 / 0 | 8 binder type not filled |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | 15 | 180 | 180 | 72 | 24 | 0 / 0 | 8 binder type not filled |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | 26 | 312 | 312 | 192 | 0 | 0 / 0 | 5 binder type not filled |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 61 | 732 | 732 | 528 | 0 | 0 / 0 | 7 binder type not filled, 1 error |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` | 16 | 192 | 192 | 168 | 0 | 0 / 0 | 3 binder type not filled |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` | 16 | 192 | 192 | 168 | 0 | 0 / 0 | 3 binder type not filled |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` | 14 | 168 | 168 | 144 | 0 | 0 / 0 | 3 binder type not filled |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` | 14 | 168 | 168 | 144 | 0 | 0 / 0 | 3 binder type not filled |
| `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` | 25 | 300 | 300 | 276 | 12 | 0 / 0 | 3 binder type not filled, 10 error |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | 28 | 336 | 336 | 168 | 0 | 0 / 0 | 13 binder type not filled |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | 17 | 204 | 204 | 120 | 12 | 0 / 0 | 2 binder type not filled |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | 1294 | 15528 | 15528 | 15480 | 36 | 0 / 0 | 1 binder type not filled |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | 46 | 548 | 548 | 312 | 20 | 0 / 0 | 3 binder type not filled, 5 hypothesis not decidable |
| `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` | 35 | 420 | 420 | 240 | 0 | 0 / 0 | 13 binder type not filled |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | 41 | 492 | 492 | 480 | 0 | 0 / 0 | 1 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | 22 | 264 | 264 | 216 | 0 | 0 / 0 | 2 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | 19 | 228 | 228 | 216 | 0 | 0 / 0 | none |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | 43 | 516 | 516 | 516 | 0 | 0 / 0 | none |
| `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | 35 | 420 | 420 | 288 | 24 | 0 / 0 | none |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | 31 | 372 | 372 | 264 | 24 | 0 / 0 | 5 binder type not filled, 1 hypothesis not decidable |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | 78 | 936 | 934 | 600 | 0 | 0 / 2 | 10 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | 28 | 336 | 336 | 180 | 0 | 0 / 0 | 11 binder type not filled, 2 no draw satisfied the hypotheses |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | 42 | 504 | 504 | 360 | 24 | 0 / 0 | 16 binder type not filled |
| `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` | 258 | 3096 | 3096 | 3072 | 24 | 0 / 0 | none |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | 26 | 312 | 312 | 168 | 24 | 0 / 0 | 4 binder type not filled |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | 11 | 132 | 132 | 84 | 0 | 0 / 0 | 3 binder type not filled |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | 35 | 420 | 420 | 420 | 0 | 0 / 0 | none |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | 56 | 672 | 672 | 564 | 36 | 0 / 0 | 3 binder type not filled, 3 no draw satisfied the hypotheses |
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | 26 | 310 | 310 | 168 | 34 | 0 / 0 | 3 binder type not filled, 1 hypothesis not decidable |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | 20 | 240 | 240 | 132 | 12 | 0 / 0 | 8 binder type not filled |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | 38 | 456 | 456 | 288 | 24 | 0 / 0 | 6 binder type not filled |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | 26 | 310 | 310 | 168 | 34 | 0 / 0 | 3 binder type not filled, 1 hypothesis not decidable |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | 26 | 312 | 312 | 288 | 0 | 0 / 0 | 17 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | 17 | 202 | 201 | 108 | 12 | 0 / 1 | 8 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | 38 | 456 | 456 | 312 | 24 | 0 / 0 | 5 binder type not filled, 1 hypothesis not decidable |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | 42 | 504 | 504 | 360 | 24 | 0 / 0 | 5 binder type not filled, 1 hypothesis not decidable |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | 37 | 444 | 444 | 336 | 24 | 0 / 0 | 5 binder type not filled, 1 hypothesis not decidable |
| `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | 18 | 216 | 216 | 216 | 0 | 0 / 0 | 1 binder type not filled |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | 1 | 12 | 12 | 12 | 0 | 0 / 0 | none |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | 71 | 852 | 852 | 708 | 72 | 0 / 0 | 3 binder type not filled |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | 52 | 624 | 612 | 492 | 0 | 0 / 12 | 14 binder type not filled, 3 no draw satisfied the hypotheses |
| `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` | 98 | 1176 | 1176 | 912 | 48 | 0 / 0 | 42 binder type not filled, 1 no draw satisfied the hypotheses |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | 20 | 240 | 240 | 240 | 0 | 0 / 0 | none |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | 17 | 204 | 204 | 192 | 0 | 0 / 0 | 3 binder type not filled |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | 33 | 396 | 396 | 348 | 0 | 0 / 0 | none |
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | 232 | 2784 | 2784 | 2712 | 24 | 0 / 0 | 65 binder type not filled |
| `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | 2 | 24 | 24 | 12 | 12 | 0 / 0 | none |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | 12 | 144 | 144 | 132 | 0 | 0 / 0 | 2 binder type not filled, 2 hypothesis not decidable |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 58 | 696 | 696 | 624 | 0 | 0 / 0 | 5 binder type not filled |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | 68 | 816 | 816 | 816 | 0 | 0 / 0 | 4 binder type not filled |
| `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | 270 | 3240 | 3240 | 3216 | 24 | 0 / 0 | 12 binder type not filled, 2 hypothesis not decidable |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | 46 | 552 | 552 | 480 | 24 | 0 / 0 | 4 binder type not filled |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | 38 | 456 | 456 | 324 | 12 | 0 / 0 | 11 binder type not filled, 1 hypothesis not decidable |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | 84 | 1032 | 1032 | 876 | 36 | 0 / 0 | 2 binder type not filled |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | 28 | 336 | 336 | 252 | 24 | 0 / 0 | 4 binder type not filled, 1 error |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | 1004 | 12041 | 12041 | 11993 | 12 | 0 / 0 | 538 binder type not filled, 22 no draw satisfied the hypotheses |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | 181 | 2165 | 2165 | 2117 | 12 | 0 / 0 | 53 binder type not filled, 14 no draw satisfied the hypotheses |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | 110 | 1313 | 1313 | 1265 | 12 | 0 / 0 | 30 binder type not filled, 8 no draw satisfied the hypotheses |

## Coverage of the orbit tier

Every entry of the orbit tier of `holdouts/one_lemma_away.json`, with the specs that test its machines.
56 entries: 42 with a spec for every machine, 3 for some, 11 for none.

- **The round map is total (potential below 2)**
  - `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`: round_130046.py; 5 run lemmas
- **The counter is never exactly 2^(B-1) at a one-block anomaly**
  - `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---`: no spec; 97 run lemmas
  - `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---`: no spec; 110 run lemmas
  - `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---`: no spec; 144 run lemmas
  - `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`: no spec; 144 run lemmas
  - `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`: no spec; 181 run lemmas
- **No anomaly with a gap 3q pending, and no word-end collision with too much fuel**
  - `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`: no spec; 1004 run lemmas
- **No lone 1 is born in the rule-102 bulk**
  - `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`: no spec; 25 run lemmas
- **No inside 000 in the (1110)^n particle system**
  - `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE`: no spec; 286 run lemmas
  - `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`: no spec; 270 run lemmas
  - `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`: no spec; 258 run lemmas
- **No block of zeros gets a halting size**
  - `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD`: no spec; 56 run lemmas
  - `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`: no spec; 98 run lemmas
  - `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`: no spec; 81 run lemmas
- **Each round's defect dies within one visit**
  - `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`: no spec; 12 run lemmas
  - `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---`: no spec; 12 run lemmas
- **No charge left by a front merge ever halts the counter**
  - `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`: model_40361.py; 38 run lemmas
- **The 3-adic phase orbit never reaches a halt**
  - `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`: mapg_103424.py; 67 run lemmas
  - `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`: no spec; 7 run lemmas
  - `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---`: no spec; 1 run lemmas
  - `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---`: no spec; 7 run lemmas
- **The zone never reaches the right end**
  - `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`: bitmodel_98995.py; 12 run lemmas
- **The F05 plan (base-5 marker counter)**
  - `@F05`: no spec
- **RoundGood: six start-twin pairs**
  - `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`: visit_170624.py; 42 run lemmas
  - `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`: visit_173562.py; 29 run lemmas
  - `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---`: visit_26817.py; 30 run lemmas
  - `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---`: visit_95740.py; 29 run lemmas
  - `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---`: visit_156951.py; 30 run lemmas
  - `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---`: visit_69987.py; 29 run lemmas
  - `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---`: visit_12989.py; 30 run lemmas
  - `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`: visit_25839.py; 29 run lemmas
  - `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`: visit_132708.py; 46 run lemmas
  - `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---`: visit_95020.py; 34 run lemmas
  - `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---`: visit_114051.py; 46 run lemmas
  - `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---`: visit_115768.py; 34 run lemmas
- **Antihydra**
  - `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`: antihydra_pair.py; 11 run lemmas
- **N is a power of two at a super step**
  - `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`: macro_bb6b.py
- **A Euclid coincidence**
  - `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA`: emap_13743.py; 232 run lemmas
- **A carry of value 2^t - 1 or 2^t - 2 at the end**
  - `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`: wave_141118.py; 26 run lemmas
  - `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF`: wave_41157.py; 26 run lemmas
  - `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD`: wave_100296.py; 24 run lemmas
- **The orbit of 4 lands on 5·2^k - k - 6**
  - `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE`: pstep_50372.py; 39 run lemmas
- **A power of two reaches the left end**
  - `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`: reduce_141594.py; 14 run lemmas
- **The recursion G meets G(4) before G(6)**
  - `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`: sweep_145825.py; 37 run lemmas
- **DeepMind's map visits m = 3b + 1**
  - `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---`: dmmap_9516.py; 16 run lemmas
- **A zigzag starts on a halting row**
  - `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`: phases_97525.py; 84 run lemmas
- **n + 2 a power of two**
  - `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB`: macro_144815.py; 33 run lemmas
- **p + 3 a power of two**
  - `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE`: reduction_31371.py; 18 run lemmas
- **F10's halving map reaches a critical frame**
  - `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC`: blocks_40644.py; 74 run lemmas
  - `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB`: blocks_36498.py; 56 run lemmas
  - `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`: blocks_105737.py; 71 run lemmas
  - `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`: f10_25221.py; 13 run lemmas
  - `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`: f10_78424.py
- **Unary blocks used up together**
  - `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`: map_52677.py; 16 run lemmas
  - `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB`: map_140043.py; 15 run lemmas
  - `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA`: map_139325.py; 20 run lemmas
- **A term D_k is a power of two**
  - `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD`: macro_101957.py; 26 run lemmas
- **A phase ends in the halting residue**
  - `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA`: reset_130861.py; 61 run lemmas
- **The two binary counters reach a corner**
  - `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`: no spec; 16 run lemmas
  - `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---`: no spec; 16 run lemmas
  - `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---`: no spec; 14 run lemmas
  - `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---`: no spec; 14 run lemmas
- **The fold map reaches a halt**
  - `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`: events_134427.py; 28 run lemmas
  - `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`: events_170561.py; 35 run lemmas
- **The remainder m_j is 0**
  - `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE`: orbit_167198.py; 17 run lemmas
- **The base 31/10 walk runs out at the wrong place**
  - `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA`: walk_66813.py; 1294 run lemmas
- **A halting odd pool without a bracket**
  - `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`: map_21883.py; 42 run lemmas
- **A reset with 2u = v**
  - `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC`: map_50923.py; 26 run lemmas
- **The orbit of 1 hits a threshold**
  - `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE`: phase1_87254.py; 33 run lemmas
- **A doubling leaves exactly one pair**
  - `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB`: emap_132148.py; 46 run lemmas
- **Q = 3M - 1, or Q = 3P - 16 / 3P - 24**
  - `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`: no spec; 2 run lemmas
  - `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`: no spec; 5 run lemmas
- **An overflow lands on (d, M, 2^(d+1) + 1)**
  - `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`: orbit_140108.py; 32 run lemmas
- **A near-power-of-2 chain**
  - `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`: mapthm_26350.py; 32 run lemmas
- **Z_k with k odd and n = 12k + 9**
  - `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`: map_70770.py; 991 run lemmas
- **The counter a runs out**
  - `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB`: dmmap_48788.py; 50 run lemmas
- **The wall counter y returns to 0 off a multiple of 3**
  - `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---`: reduce_141950.py; 14 run lemmas
- **Three- and four-counter budgets**
  - `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA`: map_74998.py; 14 run lemmas
  - `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`: map_20053.py; 34 run lemmas
- **Small reductions to a two- or three-number orbit**
  - `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`: macro_155226.py; 11 run lemmas
  - `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`: cascade_95916.py; 22 run lemmas
  - `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB`: map_86694.py; 31 run lemmas
  - `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC`: map_53489.py; 26 run lemmas
  - `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`: map_166535.py; 27 run lemmas
  - `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`: macro_48709.py; 20 run lemmas
  - `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD`: model_28830.py; 41 run lemmas
  - `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC`: round_91443.py; 22 run lemmas
  - `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE`: round_159080.py; 38 run lemmas
  - `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD`: reduction_151747.py; 26 run lemmas
  - `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA`: reduction_174634.py; 17 run lemmas
  - `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE`: map_107208.py; 17 run lemmas
  - `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`: reset_165234.py; 38 run lemmas
  - `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA`: map_35366.py; 78 run lemmas
- **E(x, 0) or E(x, 1)**
  - `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`: phases_137865.py; 31 run lemmas
  - `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE`: phases_113619.py; 38 run lemmas
  - `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`: phases_35167.py; 42 run lemmas
  - `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE`: phases_70028.py; 37 run lemmas
- **Every run even**
  - `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA`: visit_175628.py; 12 run lemmas
- **Event maps with a counter run-out**
  - `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC`: evmap_279.py; 84 run lemmas
  - `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`: eventmap_68273.py; 46 run lemmas
  - `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`: no spec; 41 run lemmas
  - `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC`: no spec; 2 run lemmas
  - `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`: phases_151878.py; 68 run lemmas
  - `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`: phases_149707.py; 28 run lemmas
  - `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC`: dmmap_135376.py; 52 run lemmas
- **Epoch maps that halt when m runs out**
  - `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE`: dmmap_89542.py; 19 run lemmas
  - `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC`: dmmap_24009.py; 35 run lemmas
  - `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD`: dmmap_25239.py; 43 run lemmas
- **A push run starts at a + 3 = 2^m**
  - `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`: orbit_pushrun.py; 79 run lemmas
- **A first block reaches 1**
  - `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`: map_4905.py; 58 run lemmas
- **DeepMind's map reaches A(a, a)**
  - `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC`: dmmap_113170.py; 35 run lemmas
- **Base-5 wall counters: two mergers close together**
  - `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`: no spec; 53 run lemmas
  - `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---`: no spec; 110 run lemmas
- **The stack map reaches a small uncovered case**
  - `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`: stack_78977.py; 18 run lemmas
  - `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---`: stack_47099.py; 11 run lemmas
  - `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---`: stack_116343.py; 20 run lemmas
  - `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`: stack_145615.py; 27 run lemmas
- **A 4/3 round map reaches a halting tail**
  - `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD`: roundmap_176107.py; 28 run lemmas
- **The clock-and-word phase map reaches a halt**
  - `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`: clockphase_131953.py; 6 run lemmas
  - `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`: clockphase_74449.py; 5 run lemmas
  - `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`: no spec; 16 run lemmas
  - `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`: clockphase_44966.py; 36 run lemmas
- **The token map stops at a parity defect**
  - `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF`: frame_139327.py; 18 run lemmas
- **The 33-rule chunk model never gets stuck**
  - `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`: no spec; 232 run lemmas
