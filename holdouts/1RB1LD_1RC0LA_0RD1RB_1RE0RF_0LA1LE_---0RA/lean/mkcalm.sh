#!/bin/bash
# Write the engine for the table of CalmMachine.lean: Calm*.lean from the files of the same name, with the table changed.
set -e
cd "$(dirname "$0")"
for f in Rules Levels Macro Calls Engine; do
  sed -E 's/^import (Machine|Rules|Levels|Macro|Calls|Engine)$/import Calm\1/; s/H164391/Calm/g' "$f.lean" > "Calm$f.lean"
done
