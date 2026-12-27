#!/bin/bash
# run_all.sh SPEC...   three specs at a time (JOBS); skips specs that already have a result
cd "$(dirname "$0")"
printf '%s\n' "$@" | xargs -P ${JOBS:-3} -I{} bash -c 'b=$(basename {} .py); [ -f results/$b.json ] && exit 0; ./one.sh {}'
