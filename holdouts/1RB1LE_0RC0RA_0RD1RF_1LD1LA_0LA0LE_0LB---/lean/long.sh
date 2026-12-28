#!/bin/bash
# The whole run from blank tape to the halt in Lean, in parts (4.6 hours on 4 cores; up to 13 GB of memory).
#
# usage: LEAN=... LEANLIB=... ./long.sh STATES [PART...]
#   STATES   a directory with the saved words of c/omegafast.cpp, as run_states.sh writes them: files ROUND (the text ROUND)
#            and ROUND.ROUND.00, .01, ...
#   PART     the parts to check (default: all, and then End.lean)
#
# A saved word is only a value: LoadWord.lean defines it, and a part proves that the machine gets from one word to the next.
# With LR_CKPT set (longrun tool) finished parts are kept there and not checked again, and no part starts that may not fit.
set -e
STATES="$(cd "$1" && pwd)"; shift
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
[ -n "$LEANLIB" ] || LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"
MODS="Machine.lean Blank.lean Rules.lean Counter.lean Words.lean RowLaw.lean Rows.lean RowFast.lean RowPoly.lean RowOk.lean Chains.lean Fast.lean FastOk.lean FastRound.lean FastWord.lean LoadWord.lean"
[ -f out/native/lib.so ] || ../../../tools/lean/check_native.sh . "$MODS"
export LEAN_PATH="$LEANLIB:$PWD/../../../tools/lean/out:$PWD/out"
SO="--load-dynlib=out/native/lib.so"
OUT="${LR_CKPT:-out}"; mkdir -p "$OUT"
word() {
  [ -f "out/w$1.olean" ] && return
  printf 'import LoadWord\nnamespace H103399.Fast\nword w%s "%s/%s"\nend H103399.Fast\n' "$1" "$STATES" "$1" > "out/w$1.lean"
  $LEAN $SO -o "out/w$1.olean" "out/w$1.lean"
}
for p in ${@:-1 2 3 4 5 6 7 8 9 10 End}; do
  f=End; [ "$p" = End ] || f="Part$p"
  if [ -f "$OUT/$f.olean" ]; then cp -n "$OUT/$f.olean" out/; echo "$f: checked before"; continue; fi
  if [ -n "$LR_DEADLINE" ] && [ $(( LR_DEADLINE - $(date +%s) )) -lt ${PART_SECONDS:-5000} ]; then echo "no time left for $f in this chunk"; exit 75; fi
  for w in $(sed -n 's/^import w//p' "$f.lean"); do word "$w"; done
  s=$(date +%s)
  $LEAN $SO -o "$OUT/$f.tmp" "$f.lean"
  mv "$OUT/$f.tmp" "$OUT/$f.olean"; [ "$OUT" = out ] || cp "$OUT/$f.olean" out/
  echo "$f: $(( $(date +%s) - s )) s"
  if [ -n "$LR_CKPT" ]; then echo "last part checked in Lean: $f" > "$LR_CKPT/P.tmp"; mv "$LR_CKPT/P.tmp" "$LR_CKPT/PROGRESS"; fi
done
