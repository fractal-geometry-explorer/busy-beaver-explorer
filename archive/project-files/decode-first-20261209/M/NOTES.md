
## Fragility & odds (9 Dec)
- 1e12-step macro run: no halt, width 880; LS 34,483,131,307; FE 940 (all znext=1 or end); Es>=3 958; Ds z>=2 24; D1 0. widths 218,292,405,491,652,770,880 at 1e6..1e12.
- perturb.py: (A) L block +2 (mod-4 defect): 0/40 halt in 1e8. (B) one zero run +1 (parity defect): 39/40 halt, median ~5000 steps.
  (C) gap = 0 mod 4 followed by a single 1: 10/65 halt within 1e8.
- So the invariant that matters is PARITY (L blocks even, runs in {0,1,even}); it breaks only via FE with znext != 1, which needs a run = 0 mod 4 next to a non-1 run.
  Routes: FE with cb = 1 mod 4 (r = cb+2 = 3 mod 4 pushes r-3 = 0 mod 4) when the group after the zero run has exactly 2 ones; or Ds (finite z>=6) with cb = 0 mod 4 then LS(2).
  Observed: cb=1 mod 4 FE ~13 per 1e12 (none with ones_after=1); Ds finite: all cb = 2 mod 4 (13/13).
  Crude random model: ~0.05-0.1 dangerous coincidences per decade x P(halt|danger) 0.15-0.5 => ~0.02 per decade.

## Delivered (9 Dec)
- Commit ef385039 on decode-first/m02; patch /mnt/project-files/merge-train/incoming/decode-first-1RB1RD_1LC---.patch (applies to origin/main); line appended to merge-train README.
- Odds: route neither, outlook probably-halts-unreachable, target coin, log10 p_ever -0.15, p_hunt ~4% at 1e15, confidence low.
