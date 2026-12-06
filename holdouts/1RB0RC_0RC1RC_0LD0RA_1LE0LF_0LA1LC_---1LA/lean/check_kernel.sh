#!/bin/bash
# Check the kernel-only proof `nonhalt_kernel` (KReplay.lean): no native_decide anywhere.  LEAN, LEANLIB as for
# tools/lean/check.sh.  About 3 CPU-hours (73 minutes on 4 cores); JOBS Lean processes at a time (default 4, about
# 2 GB of memory each).
#
# The 55 part files (KR8_00, KA00..KA25, KP00..KP27) and the glue files KArrive.lean, KPeriod.lean are generated
# first (not in git): ../py/kernel/GenStates.lean prints the configuration every 5,000 executor moves (compiled
# evaluation, untrusted), ../py/kernel/gen_parts.py and gen_glue.py write the files.  Every piece is then checked by
# the kernel (`decide +kernel`), so the generator only proposes.
set -e
cd "$(dirname "$0")"
J=${JOBS:-4}
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN LEANLIB
./check.sh > /dev/null
../../../tools/lean/check.sh . KChain.lean > /dev/null
export LEAN_PATH="$LEANLIB:$PWD/../../../tools/lean/out:$PWD/out"
if [ -z "$SKIP_GEN" ]; then
  mkdir -p kstates
  "$LEAN" ../py/kernel/GenStates.lean
  G=../py/kernel
  python3 $G/gen_parts.py H65826 T0 R8_ kstates/rule8.txt . 41 > /dev/null
  python3 $G/gen_parts.py H65826 T A kstates/arrive.txt . 40 > /dev/null
  python3 $G/gen_parts.py H65826 T P kstates/period.txt . 40 > /dev/null
  python3 $G/gen_glue.py H65826 T A 26 8 KArrive.lean arrive_run_kernel 5037044 "⟨[], [], .A⟩" \
    "⟨[], cycToks ⟨16797709, []⟩, .E⟩" "\`arrive_run\` of \`Arrive.lean\`, checked by the kernel alone in 26 parts of at most 200,000 moves."
  python3 $G/gen_glue.py H65826 T P 28 37 KPeriod.lean period_run_kernel 5581714 "⟨[], cycToks ⟨65, [2]⟩, .E⟩" \
    "⟨[], cycToks ⟨321042993, [2]⟩, .E⟩" "\`period_run\` of \`Period.lean\`, checked by the kernel alone in 28 parts of at most 200,000 moves."
fi
ls KR8_[0-9]*.lean KA[0-9]*.lean KP[0-9]*.lean | xargs -P "$J" -I{} sh -c 'f={}; "$LEAN" "$f" -o "out/${f%.lean}.olean" && echo "== $f"'
for f in KRules KArrive KPeriod KReplay KAxioms; do echo "== $f.lean"; "$LEAN" $f.lean -o out/$f.olean; done
echo "ALL CHECKED (kernel only)"
