#!/bin/bash
# rules_all.sh DIR...   rules.py on each lean folder, two at a time (JOBS), skipping folders with a result
cd "$(dirname "$0")"; mkdir -p results_rules
. /etc/profile.d/lean.sh 2>/dev/null
printf '%s\n' "$@" | xargs -P ${JOBS:-2} -I{} bash -c 'b=$(basename $(dirname {})); [ -f results_rules/$b.json ] && exit 0; timeout ${RULES_TIMEOUT:-2400} python3 rules.py {} --json results_rules/$b.json > results_rules/$b.txt 2>&1; tail -c 1500 results_rules/$b.txt'
