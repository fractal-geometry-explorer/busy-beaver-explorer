# Prepared upstream PR (PARKED 14 Dec: keep local until an upstream proof needs Gears.v): shared gear library

- Repo: ccz181078/busycoq, base `BB6`, branch cut from upstream BB6 `1db1e73` (current head on 14 Dec, 03:20 UTC).
- One commit: `gears-bb6-1db1e73.patch` (apply with `git am` on a branch from upstream BB6). Local commit f369058
  in the thread machine's clone; not pushed (project rule: one pushing thread, via merge-train/budget/gb.py).
- Diff: verify/Gears.v (new, 69 lines), verify/GearLetters.v (new, 46 lines, optional), verify/SOC_Long49b.v (-52/+4),
  verify/Makefile (Gears.v added to ALLVFILES).
- Checked with Coq 8.20.1: Gears.vo builds with the library, SOC_Long49b.v compiles unchanged otherwise (3 min 17 s),
  GearLetters.v 0.5 s; `Print Assumptions` of SOC20.nonhalt, Tern.digit3, BinDbl.bin: closed under the global context.

## Title
BB6: share the gear lemmas of SOC_Long49b in Gears.v

## Body
`SOC_Long49b.v` proves the gear lemmas (`gear`, `gear_one`, `pair_digit`, `gear_pair`, `turns`, `check_gear`) for its own
machine. This moves them, unchanged, into `verify/Gears.v`, generic in the machine (`Context {tm:TM}`), with two
one-line helpers: `fixed` (a one-phase gear passes `k*b` calls) and `digit` (k calls on a digit pass `k/n`).
`SOC_Long49b.v` imports it with `Notation gear := (@Gears.gear tm)`; `twice` and `digit` there become one line each.
No proof in SOC_Long49b changes otherwise.

`GearLetters.v` (optional; drop it if you prefer library files only) shows the reuse: the letter laws of two open tables,
`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` (a radix-3 gear, a two-phase letter, a doubler) and
`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` (binary digit behind doublers), one `check_gear` line per letter.
These are not decisions.

No dependency on other open PRs.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014Lng7qBxGKe3RoyU5SbF14
