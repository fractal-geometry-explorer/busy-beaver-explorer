# Halt hunt: speedup assessment (30 Nov 2026)

State: job `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD-halt-hunt` reached 6e12 passes on 27 Nov (2.4e37 steps, no halt;
one close call y(5286351837766,0,1762117279258) d=+1 at pass 3,393,707,585,686). Continued as job `...-halt-hunt-2`
(6e12 -> 1e15), about 1e8 passes/s on one core.

- Skipping: crun already takes a whole growth run (up to 7 passes) as one residue-table step; an epoch costs about
  2.3 O(1) steps, ~45 cycles each. Dropping exact frame/step accounting gains only 8% (measured). Multi-epoch tables
  would need joint residues of a and r and grow too fast; realistic gain <= 2x. The x-map is chaotic (Lyapunov
  ~0.56 nats/pass), so no closed form across epochs is known. Since the hazard is ~0.24 expected hits per factor 10
  of passes, a 2x speedup adds only ~0.07 expected hits.
- Parallel search: one orbit, inherently sequential. No modular obstruction either: `modscan.c` over 3e9 passes
  shows the orbit visits halting residue classes for every modulus tested (2..128); odd moduli are fully mixed,
  powers of 2 only partly (y: 63/128 halting classes, Y: 27/128 at M=128).
- Certificate: lean/Close.lean `halts_iff_row` reduces halting to the orbit of y(3,0,5) hitting a row. A found halt
  can be confirmed by replaying the "at" checkpoints in run.log (every 1e10 passes, full state) as independent
  segments in parallel with an independent checker (prun pass-by-pass, or a native_decide Lean cpass per segment),
  then chaining. Verification parallelises even though the search does not. Exact step totals also add per segment.
