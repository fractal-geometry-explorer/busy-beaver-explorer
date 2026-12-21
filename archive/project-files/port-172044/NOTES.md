# Port of 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE (172044) to busycoq — working notes

Thread: "Port ... halting proof to busycoq". Work dir: /mnt/project-files/port-172044/
Build: busycoq BB6 branch (origin/BB6 33209bc) worktree at /home/user/bb6/verify; core built with coqc in dep order
(script /tmp/claude-0/bld.sh; `-native-compiler yes` in _CoqProject fails without coq-native, build with plain coqc).
Files (dev names; copy into verify/ as H172044*.v):
- coq/Sim.v  generic run-length simulator for any TM + soundness, both directions via Flip (no axioms: own ff lemmas)
- coq/Mac.v  tm, W=[1;1;0], X=[1;0;0], shift rules, level macros L (D leftwards) and R (C rightwards)
- coq/Zone.v visit rule for a zone (port of lean/Zone.lean), proved
- TODO: canonical form, Jump (port lean/Jump.lean to N), run loop with positive fuel, final vm_compute
Profile (py/prof2.py): 87.8M of 88.9M Lean rounds are the 87,854 overflow visits (walk whole tape, ~73 levels).
py/macrosim.py: leansim + macros L/R + canon at each visit: 17.6M rounds, same exact step count. No fold: 18.6M.
- 2026-11-16 ~03:30: Sim.v (segRun crossings + 2-copy crossings, needed), Mac.v, Zone.v, Jump.v, Run.v all compile, no admits.
  vm_compute speed: 1e5 rounds 0.14 s, 1e6 rounds 3 s. Full run test T2.v running.
- 2026-11-16 ~04:30: DONE halting proof. Halt.v: run_halts : run 33554432 start = RHalt (vm_cast_no_check, 164 s),
  halts_172044 : halts tm c0, Print Assumptions: Closed under the global context. chooseV multiply swapped (pw * x)
  to avoid quadratic Pos.mul (4M rounds 41 s -> 19 s).
  Build order: H172044Sim Mac Zone Jump Run Halt (in /home/user/bb6b with BB6 .vo files).
- 2026-11-16 ~03:20: halting proof merged in busy-beaver-explorer (PR #248); fork branch claude/project-thread-kihhxw
  (commit 594cece) has the halting-only single file. Draft upstream PR text: busycoq-PR-draft.md (not opened).
- 2026-11-16 ~04:10: COUNTED proof in ccoq/ (CSim CMac CZone CJump CRun CHalt; assemble.py + header.txt -> single
  file). Every lemma uses busycoq multistep with exact counts. Jump count closed form Jz V ps = 11V+6V(V-1)+Gt V ps
  (Gt sum over levels, Qz(n)=sum div2), evaluated as Jf/Gf (one multiplication per level; Gf_Gt, Jf_Jz).
  tryJump also checks ntrT V ps (no level count truncated). Full vm run: RHalt K, K = STEPS-1 exactly, 475 s
  (Jz with two mults/level was ~2.5x slower). steps_172044 : halts_in tm c0 (N.to_nat K) /\ uniqueness.
