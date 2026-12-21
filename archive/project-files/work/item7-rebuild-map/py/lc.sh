#!/bin/bash
# compile one file in M/lean, writing its olean to out/
M=/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/lean
LIB="$(dirname "$(command -v lean)")/../lib/lean"
export LEAN_PATH="$LIB:/home/user/bbe/tools/lean/out:$M/out"
f=$1; mod=$(basename ${f%.lean})
cd $(dirname $f)
if [ "$2" = "o" ]; then lean -o $M/out/$mod.olean $(basename $f); else lean $(basename $f); fi
