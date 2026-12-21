#!/bin/bash
# mkstate.sh LOG P OUT: turn the "at P ..." line of a crun log into an ncal/crun state file (steps left at 0)
awk -v p="$2" '$1=="at" && $2==p { t=($5=="Y")?5:1; print t, $6, $7, $8, $2, $3, 0, 0, 0, 0, 0; exit }' "$1" > "$3"
[ -s "$3" ]
