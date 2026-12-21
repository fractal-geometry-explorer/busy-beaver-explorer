# Own rule-proving simulator: status (4 December 2026)

- `rp.py` and `rpw.py`: a block/word macro simulator with chain steps, proven local rules, periodic re-chunking (cell-level and
  entry-level) and an optional whole-tape rule mode. `chk.py` checks each macro step against direct simulation (it passes on
  the BB(5) champion, which halts with 4,097 ones under '---').
- Starting point: PR 93's partner `1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---` at its last right turn, which is fast step 7,259
  before its halt (`p93_j7259.txt.gz`, made by `P93v.v`). The open machine `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` starts
  from the same tape plus `11`, in state B.
- Both machines get through the D words of sizes 3,600 down to 0 (all rules proved and applied). They stop at the last run of
  about 3·10^420 copies of `100`: `H_at1e420.pkl` and `O_at1e420.pkl`.
- That run is consumed by a counter. Each increment crosses about 6,000 tape segments to the right and back, so local rules
  can't capture it. The whole-tape rule mode proves rules, but each proof takes minutes, so it is too slow as it stands.
- Neither machine has halted in these runs. The partner's halt, which PR 93 proves, has not been reproduced yet, so nothing
  can be concluded about the open machine.

## Rewrite, later on 4 December
- `rpr.py` adds frozen regions: far tape segments become cached blocks, and each region's crossing is simulated once.
  `chkr.py` checks every macro step against direct simulation; it passes on the PR 93 partner and on the BB(5) champion.
- Fixes: the rule-proof shape check compared a list with itself (it now uses a copy); a failed rule application could
  leave the stacks half changed (it now checks before changing them); proofs stop when the configuration returns to the
  starting shape instead of after a fixed number of steps; failed keys are retried every 64th time they occur.
- Still open: at the final 3·10^420 run, the counter's inner loops change how the near-head segments are chunked from
  one cycle to the next, so their rules seldom match. A fixed block size can't fix this, because the large runs have
  word lengths 18, 30, ..., 14,262 (12j+6), which no single block size divides. Neither machine has been run to the end.

## Ligocki's simulator (4 December, afternoon)
- sligocki/busy-beaver at commit 6aa0e127, `Code/Quick_Sim.py`. It reproduces the BB(5) champion (47,176,870 steps).
- On both PR 93 machines from blank (default block finder, and -n 1, 3, 4, 6, 12): it proves up to about 100 rules, but none
  apply (0% rule moves), and the span reaches only about 2,000 to 6,500 cells in 4 to 25 minutes. Logs are in `../ligocki/`.
- Porting PR 93's rules (`../ligocki/port/rules.py`): all 18 tape rules check against direct simulation for the partner
  (src orientation). For the open machine, no choice of the CfgR/CfgL/CfgJ states satisfies more than 3 of them.
  `win.c` and `win2.c` show that at the partner's CfgR points the open machine has no configuration that agrees with the
  partner's tape outside a window of radius 4 to 32 around the head (fewer than 0.4% match). So there is no
  bounded-defect simulation, and the open machine needs its own rule set.

## Result (evening): see ../pr93-open/RESULT.md. The open machine runs past the partner's halt (no halt by 4.19M fast steps, tape about 10^553).
