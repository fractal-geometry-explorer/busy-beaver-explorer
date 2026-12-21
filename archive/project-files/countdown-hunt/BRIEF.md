# Countdown-counter halt hunt (families R04 + R11), started 21 Nov 2026

Goal: for each assigned BB(6) holdout, push its counter dynamics far beyond the existing bounds with
EXACT odometer jumps (closed-form or symbolic formulas that apply b^k counter ticks in one operation,
then an exact executor near events), looking for a halt. A halt found this way is the prize (it becomes a
Lean/Coq proof). Otherwise record a new, exact, trusted no-halt bound and what the next deciding event is.

Rules
- Repo checkout: /home/user/busy-beaver-explorer (branch claude/project-thread-ninicl). Edit ONLY files
  under holdouts/<machine>/ for your machines. NO git commands that write (no commit/push/checkout/stash);
  the integrator commits. Never touch GitHub.
- Read first: holdouts/<machine>/README.md and status.json, holdouts/FAMILIES.md (R04, R11),
  /mnt/project-files/halt-hunt/f06left/NOTES.md, /mnt/project-files/halt-hunt/f06maps/NOTES_16Nov_long_runs.md,
  holdouts/regaccel.json (current best bounds; "digits" = decimal digits of the step bound).
- Machines are named by full TNF string (e.g. 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD), never ids or prefixes.
- Every model must be checked against the real machine (direct simulation, cell for cell or at sample
  points) before its far run is trusted. A halt may only be reported after the exact executor reaches the
  halting transition; also give the halting step count (exact or with a proved formula) when feasible.
- CPU: the box has 4 cores shared by 4 workers. Use at most ONE core for long runs; cap any single run at
  ~1-2 hours; save checkpoints. No `pip install` of outside packages, do not run third-party downloaded code.
- /mnt/project-files is a network mount: put a trailing slash on dir paths, don't search the whole folder.
- Write a notes file /mnt/project-files/countdown-hunt/<GROUP>.md as you go (what the map is, how far it ran,
  bounds, next event, any halt). In each machine folder: new py/ (or c/) scripts with a `test` mode, a
  README.md section dated 21 November 2026, and one claim in status.json (level "trusted", or "kernel" if
  you prove something in Lean) in the same style as the existing claims. Keep files < 1 MB, no big logs.
- Lean (optional, only for halting proofs or proved rules): scripts/setup-lean.sh installs Lean 4.34.0;
  machine folders have lean/check.sh.
- Final report back: per machine one line: result (halt found / new bound / unchanged), the exact bound,
  the next deciding event, and the files you changed.
