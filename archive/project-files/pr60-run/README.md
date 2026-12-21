# Full check of busycoq PR 60 (two halting proofs), split into 8 shards

Machines: `1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE` (LopsidedCamper, 523 jobs) and
`1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA` (Halt_1RB0LF_1RC1RA, 313 jobs). 4 jobs were done first (results/).
The other 832 are split into shards/S1.txt to S8.txt, about 22 h each on 4 cores.

- `coq-native.nar.xz`: the Coq 8.20.1 build with `-native-compiler yes` (nix-store --export; `coqnat.nix` rebuilds it).
- `framework.tar.xz`: busycoq BB6 (33209bc) `verify/` with Individual62 and both PR 60 frameworks compiled natively.
  Job .vo files are only valid against this exact framework, so every worker must use it.
- `run_shard.sh S<k>`: imports Coq, unpacks the framework into ~/pr60, runs the shard 4 jobs at a time, copies each
  finished job to results/<dir>/ and logs to results/log.txt. Restartable.
- When all 836 .vo are in results/, Chain.v + Halts273.v and Final.v are compiled in one place.
