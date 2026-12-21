# busycoq (Coq 8.18) proofs for 65826 and 11019: notes

Work area /home/user/bcwork; deliverables /mnt/project-files/busycoq/H65826/, H11019/; generators also in
/home/user/wt-b/holdouts/<M>/py/coq/ (no commit). Lean originals: holdouts/<M>/lean/{Exec,Classes}.lean,
py/replay/{engine,gen}.py.
## Log
- started: reading /mnt/project-files/busycoq/{README.md,lib/SymRun.v}, /home/user/bc/verify.
- busycoq at /home/user/bc is the BB6 branch: it has its own BB62.v / Individual62.v and needs Eqb, HashTable, Enumerate
  (core order: LibTactics Eqb HashTable Helper Pigeonhole TM Compute Flip Permute Enumerate Individual BB62 Individual62).
  The other thread's lib/BB62.v is for busycoq main (no q_eqb etc.); my build script must not overwrite BB62.v if present.
- lib/SymRun.v has unary nat counts -> not usable (counts 1.6e7 .. 3.2e8). Ported the Lean executor (11019 version,
  superset) to Coq with N counts: /home/user/bcwork/v/SymExecN.v (compiles; Section over tm, evSt, thr, strat;
  run = N.iter; runTo/runTo1/chkRule/chkR/chkL boolean checks with soundness; no funext: instV_ext).
  Pitfalls: `map` is Streams.map (use List.map), `&&` needs andb, S1/S are constructors (don't name variables S1).
- 65826 DONE in /home/user/bcwork/v: H65826_Data.v (tm, shift tables, T0_ok), H65826_Rules.v (12 chkRule lemmas, T_ok),
  H65826_Arrive.v (10 s), H65826_Period.v (11 s), H65826.v (nonhalt : ~ halts tm c0; Closed under the global context).
  Peak ~430-450 MB each. Generator: wt-b holdouts/<65826>/py/coq/gen_coq.py OUTDIR (16 s). vm_compute is fast: no chunking.
  Timing helper: python3 /home/user/bcwork/tm.py coqc ... (no /usr/bin/time here).
  Still to do for 65826: copy to /mnt/project-files/busycoq/H65826/, README, build_H65826.sh, gen copy, build log.
- 11019 DONE: H11019_Classes.v (hand), generated Data/ClassData/Chunk0..7/Arrive/H11019.v; chunks 24-35 s, 446 MB each;
  nonhalt closed under the global context. Generator wt-b holdouts/<11019>/py/coq/gen_coq.py OUTDIR (5.5 min; it
  monkeypatches py/replay/gen.py's write()).
- Delivered to /mnt/project-files/busycoq/: lib/SymExecN.v, H65826/, H11019/ (v files, README.md, build.log),
  build_H65826.sh, build_H11019.sh, gen/gen_H65826.py + H65826_engine.py + H65826_replay.py,
  gen/gen_H11019.py + H11019_engine.py + H11019_replay.py + H11019_cert.json. Regeneration from gen/ copies is
  byte-identical. Clean builds pass on BB6 branch copy and on a fresh clone of busycoq main (SymExecN has its own
  lpow_times because main's Helper.v lacks lpow_mul). ALL DONE; only the final report remains.
