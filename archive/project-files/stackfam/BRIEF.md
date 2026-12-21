# Brief for stack-family workers (thread "Simulate other stack-reduced families")

Goal: for each assigned BB(6) holdout (full TNF name; use full names in all text), turn DeepMind's stack reduction into
an accelerated simulator of the reduced rule T, run it far past the current bound, and look for (a) a halt
(H1: the orbit reaches a halt doorway), or (b) an argument that excludes the halt (affine/translated cycle N1, closed
predicate N2, mod-m residue shield N3, level towers H2). Record findings in Lean and on the machine's page.

Inputs
- DeepMind source (PR 58 head fdfcc90): /home/user/cryptids/BusyBeaver/BB6/Accelerations/StackReduction/M_<name with --- as HHH>.lean
  (also Stack.lean one level up; StackReduction/README.md). Many files contain real rules (e.g. nextStack, era/hub theorems,
  even *_halts theorems naming halting configurations); some contain only a closed tape language. Check early; if no
  transition rule, derive T empirically from runs (block-length lists at mode events) and verify symbolically.
- Family labels: /mnt/project-files/notes/deepmind-compile/pr55-58/families-by-machine.json
- Recipe distilled from 39 decided stack machines: /mnt/project-files/notes/stack-reduction-recipe/STACK_REDUCTION_TO_DECISION.md (read it).
- Repo checkout (shared, DO NOT run git commands, do not push, do not call GitHub): /home/user/bbe.
  Each holdout has holdouts/<M>/ with status.json (page claims), README.md, lean/ (check.sh using tools/lean), py/, c/.
  READ the machine's status.json and README first: several machines already have deep prior work (e.g. the
  1RB0LE_1LC0RE_0RA0LD family's chain law and 1.3e112 events; rleaccel runs to 10^18000+). Don't redo; extend.
  Tools: tools/py/bbtools (rleaccel*, symtm.py symbolic prover writing Lean shift rules, leangen.py), tools/c, tools/lean.
  Lean 4.34 is installed: `. /etc/profile.d/lean.sh`, then holdouts/<M>/lean/check.sh.
- Equivalences: holdouts/EQUIVALENCES.md, /home/user/busycoq may not exist; check /mnt/project-files/busycoq/.

Constraints
- 4 cores shared by 5 workers: use at most 1 core at a time, foreground runs at most ~25 minutes each. If a run needs
  longer, write it to follow the checkpoint contract in /mnt/project-files/notes/long-runs.md and register it with
  `longrun.py init` (do not `run` it); report the job id. Never nohup.
- Validate every simulator against the plain machine (tools/c or bbtools) for the first events/steps before trusting it.
- Only edit files under holdouts/<your machines>/ in /home/user/bbe (new files ok: py/, c/, lean/, update status.json
  claims with levels kernel/native/trusted/heuristic, and the verdict text if it changes). Keep Lean passing
  (run check.sh); if a Lean proof is not finished, leave it out of check.sh rather than broken. Keep files < 1 MB.
- Also copy all your new/changed files to /mnt/project-files/stackfam/<family>/ (mirror of the paths) because /home/user
  can vanish; write /mnt/project-files/stackfam/<family>/RESULTS.md: per machine, rule T (human readable), validation,
  how far it ran (events and a lower bound on steps), halt found or not, invariants found, Lean files added, open questions.
- Use claims honestly: "trusted" for C/Python runs, "kernel"/"native" only for Lean-checked facts.

Final answer to the thread: a concise per-machine table (machine, T summary, depth reached vs previous bound,
verdict/lead), list of changed files, any longrun job ids, and anything decisive (a halt or a proof) at the top.
