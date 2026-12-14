# Long49-type proofs explainer (14 December 2026)

Builds [`pages/holdouts/long49-gears.html`](../../../../pages/holdouts/long49-gears.html): how busycoq's `Long49.v`
(BB6 `b9846f0`) and `SOC_Long49b.v` (`38e75fb`) prove `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` and
`1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` never halt, with the gear screen's 20 open machines.

The page has four live panels, all running the machines in the browser:

1. **Letters as gears** and a call lab: for Long49, Long49b, the binary-doubler lead
   `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` and the ternary table `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`
   (and any hub of the screen table, by clicking it), one call at a time on a word with an opaque rest, the same
   convention as `../gear-screen/seg.py`.
2. **The Long49b counter** `xb0 e0^m base`: checks `gM` (one digit of radix 4·2^m) call by call.
3. **The price**: runs Long49 to each ready configuration and prices r with `fit.js`, a port of `Long49.v`'s
   `Layout.Fit` (all 15 constructors with their side conditions), taking the least price over parses.
4. **The screen table**, from `gear_rows.json`.

Files:

- `page.html.in`, `style.css.in` (copied from `collatz-hard.html`), `fit.js`, `gear_rows.json`; `python3 build.py`
  writes the page, `python3 build.py --rows` first regenerates `gear_rows.json` from `../gear-screen/results/ranking.txt`.
- `check_rounds.py STEPS`: the same price in Python (exact fractions). `results/rounds.txt` is the run to 1.2·10^9
  steps: 11 rounds from Coq's start configuration (step 894) to step 1,192,041,904, every one with a parse of price
  at most 32 (largest 57853/4096 ≈ 14.12 at step 525,446).
- `check_fit.js results/rounds.txt`: reruns the machine in Node and compares fit.js with the Python prices round by
  round (all 11 agree).

The port is a check of what the invariant says on real tapes, not a proof: the Coq file proves it for every round.
