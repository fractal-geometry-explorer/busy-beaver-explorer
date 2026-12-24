#!/bin/sh
# Start the run-length model from random clean queues (README, "Towards the two bounds").  usage: random_queues.sh ./qsim2
# For each queue length M, size spread SP and reservoir RES: 300 seeds, 3000 visits each.
for M in 2 3 4 5 6 8 12 20 40; do for SP in 0 2 5; do for RES in 0 3 20; do
  $1 3000 6 $M $SP $RES 1 >/dev/null 2>&1
  for seed in $(seq 1 300); do $1 3000 6 $M $SP $RES $seed | tail -1 | cut -d' ' -f1; done | sort | uniq -c | tr '\n' ' '
  echo "  (M $M spread $SP reservoir $RES)"
done; done; done
