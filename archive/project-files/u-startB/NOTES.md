# PR 93 engine runs for the U table (starts A, B, D)
ckB/ckD, runB/runD.log: old engine (build.sh, run.ml), checkpoints at fast steps 35,227,304 (B) and 29,077,778 (D).
zA/zB/zD.ck + .log: fast Zarith engine (buildz.sh, runz.ml in holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF/coq),
stopped 23 Nov 2026 00:11 UTC, no engine stop. Checkpoints at fast steps 601,531,739 (A), 627,839,771 (B), 659,729,468 (D),
tapes > 2^25798 / 2^25751 / 2^25808 cells. Resume: ulimit -s unlimited; ./runz B 1000000000000 zB.ck (OCaml 4.14.1 +
zarith 1.13, Ubuntu 24.04). Background processes die when the session idles, so keep the session busy while running.
