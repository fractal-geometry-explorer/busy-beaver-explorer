# Follow-up 10 (TECHNIQUES.md): #146's tower engine on the base-3 countdown — result, 10 Dec 2026

Verdict: cannot be ported. No Coq proof; no upstream PR (no busycoq PR names this machine or its relatives).

#146's closing argument (InvM5, invM5_step_phase1/2, m5_cases_all) needs
1. a FIXED list at era boundaries: timer x + exactly five blocks t0..t4; an era drains t0 to r in 3..17, timer x -> 3^r0(x+D)-D becomes the new t4;
2. TOWER separation: 3^101 t0 <= t1, ..., t4 <= 3^(t0/20), so the era outcome depends only on t0 mod 15 (15 checked runs).

1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE--- (c4) has neither: one new digit per counter overflow (669 digits at 10^640, 1,990 at 10^1900 = log_9 of steps), neighbouring digits ~3x apart, losses 3^i x the top digit's, so they run out in no fixed order. 126 of 1,561 far-end shapes with small runs halt (data/topcases.txt of 1RB0LD_1RC0RF_...), so any invariant must control exact runs near the far end over lists of every length (same open step as F05's "two neighbouring blocks never empty together").

Drain forecast at 10^1900 (py/drain_forecast.py, checkpoints 107 and 109 of job oacc-to-1e1900): digit 7 from the far end (310,185,675 blocks) runs out near 10^6,300-10^7,800 steps, digit 3 near 10^66,000-10^80,000, top digit 10^577,000-10^775,000 (window-dependent). These are middle collapses; the README's top-collapse forecast (10^780,000) still stands.

G06 relatives with the same growing list (length ~ log_{b^2} steps): c1-c3 (same table), F05 base-5 wheels (13 gadgets at 3.5e17), 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA (8 blocks at 1.86e10). #146 itself: ~11 blocks at 2.2e73459.
#146's SymVal layer could serve as the arithmetic layer of a list-induction proof; it does not give the invariant.

Patch: merge-train/incoming/base3-countdown-vs-pr146.patch (README section, py/drain_forecast.py, recent.d).
