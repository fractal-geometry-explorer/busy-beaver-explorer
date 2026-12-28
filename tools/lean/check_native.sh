#!/bin/bash
# Check Lean files whose `native_decide` evaluations are long, with compiled code loaded.
#
# `native_decide` evaluates with Lean's interpreter, which calls compiled code for every definition of a module
# whose code is loaded.  This script compiles the shared library (tools/lean, TM.*) and the given modules of DIR to
# C, then to one shared library with `leanc` (part of the Lean toolchain), and checks the files CHECK... with it
# loaded (`lean --load-dynlib`).  The proofs are the same as without it; only the evaluation is faster (about 10x).
#
# usage: LEAN=/path/to/lean LEANLIB=/path/to/lib/lean tools/lean/check_native.sh DIR "MODULE.lean..." CHECK.lean...
#   DIR      the directory the files' module names are relative to (as for check.sh)
#   MODULE   the modules to compile (in dependency order, the ones CHECK imports); quoted, space separated
#   CHECK    the files to check with the library loaded
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
LEANC="$(dirname "$(command -v "$LEAN")")/leanc"
DIR="$(cd "$1" && pwd)"; shift
MODS="$1"; shift
# the .olean files first (check.sh compiles the library and the modules)
"$HERE/check.sh" "$DIR" $MODS > /dev/null
NAT="$DIR/out/native"
rm -rf "$NAT"; mkdir -p "$NAT"
export LEAN_PATH="$LEANLIB:$HERE/out:$DIR/out"
# The object file of a module is kept in LEAN_CACHE (as for check.sh) under the module's build key with "native"
# prefixed: the key covers the source and everything it imports, and the leanc flags are fixed here.
if [ -z "$LEAN_CACHE" ] && [ -d /mnt/project-files/lean-cache ]; then LEAN_CACHE=/mnt/project-files/lean-cache; fi
[ "$LEAN_CACHE" = off ] && LEAN_CACHE=
cc() {  # cc SRC_DIR FILE NAME
  local key="" c=""
  key="$(cat "$1/out/${2%.lean}.olean.key" 2>/dev/null || true)"
  if [ -n "$key" ] && [ -n "$LEAN_CACHE" ]; then
    key="$(printf 'native -O3\n%s\n' "$key" | sha256sum | cut -c1-64)"; c="$LEAN_CACHE/${key:0:2}/$key.o.gz"
    if [ -f "$c" ] && gzip -dc "$c" > "$NAT/$3.o.tmp" 2>/dev/null; then mv -f "$NAT/$3.o.tmp" "$NAT/$3.o"; touch "$c" 2>/dev/null || true; return 0; fi
    rm -f "$NAT/$3.o.tmp"
  fi
  (cd "$1" && $LEAN "$2" -c "$NAT/$3.c")
  "$LEANC" -c -O3 -DLEAN_EXPORTING -fvisibility=default "$NAT/$3.c" -o "$NAT/$3.o"
  if [ -n "$c" ] && mkdir -p "$(dirname "$c")" 2>/dev/null; then
    gzip -c "$NAT/$3.o" > "$c.tmp.$$" && mv -f "$c.tmp.$$" "$c" || rm -f "$c.tmp.$$"
  fi
}
if (cd "$DIR" && grep -q "^import TM.MeetFind" $MODS); then for f in Meet MeetFind; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.SpanFind" $MODS); then for f in Meet Span SpanFind; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.DigitRun" $MODS); then cc "$HERE" TM/DigitRun.lean TM_DigitRun; fi
if (cd "$DIR" && grep -q "^import TM.GapQueue" $MODS); then cc "$HERE" TM/GapQueue.lean TM_GapQueue; fi
if (cd "$DIR" && grep -q "^import TM.GapQueueLong" $MODS); then cc "$HERE" TM/GapQueueLong.lean TM_GapQueueLong; fi
for f in Basic Fin CTL ListFrame Sync Insert Shield Resync Rounds RLE MapOrbit RSim MacroRules Tame MacroRun PdsExit DfaPair; do cc "$HERE" "TM/$f.lean" "TM_$f"; done
cc "$HERE" TM.lean TM_all
if (cd "$DIR" && grep -q "^import TM.FrontRun" $MODS); then for f in Push Front FrontRun FrontFar FrontStop; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.D[iu][ae][lt]" $MODS); then for f in Dialogue DialogueFind Duet; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.PairBlocks" $MODS); then cc "$HERE" TM/PairBlocks.lean TM_PairBlocks; fi
if (cd "$DIR" && grep -q "^import TM.ResidueWalk" $MODS); then cc "$HERE" TM/ResidueWalk.lean TM_ResidueWalk; fi
if (cd "$DIR" && grep -q "^import TM.WordCounter" $MODS); then cc "$HERE" TM/WordCounter.lean TM_WordCounter; fi
if (cd "$DIR" && grep -q "^import TM.MixedWalk" $MODS); then cc "$HERE" TM/MixedWalk.lean TM_MixedWalk; fi
if (cd "$DIR" && grep -q "^import TM.History" $MODS); then cc "$HERE" TM/History.lean TM_History; fi
if (cd "$DIR" && grep -q "^import TM.RadixWalk" $MODS); then cc "$HERE" TM/RadixWalk.lean TM_RadixWalk; fi
if (cd "$DIR" && grep -q "^import TM.FallWalk" $MODS); then for f in MixedWalk FallWalk; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.LeadWalk" $MODS); then cc "$HERE" TM/LeadWalk.lean TM_LeadWalk; fi
if (cd "$DIR" && grep -q "^import TM.EndsWalk" $MODS); then for f in LeadWalk EndsWalk; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.FairShare" $MODS); then cc "$HERE" TM/FairShare.lean TM_FairShare; fi
if (cd "$DIR" && grep -q "^import TM.Multiplier" $MODS); then cc "$HERE" TM/Multiplier.lean TM_Multiplier; fi
if (cd "$DIR" && grep -q "^import TM.MultiplierBlocks" $MODS); then cc "$HERE" TM/MultiplierBlocks.lean TM_MultiplierBlocks; fi
if (cd "$DIR" && grep -q "^import TM.Hybrid" $MODS); then cc "$HERE" TM/Hybrid.lean TM_Hybrid; fi
if (cd "$DIR" && grep -q "^import TM.PowSieve" $MODS); then cc "$HERE" TM/PowSieve.lean TM_PowSieve; fi
if (cd "$DIR" && grep -q "^import TM.CarryRun" $MODS); then cc "$HERE" TM/CarryRun.lean TM_CarryRun; fi
if (cd "$DIR" && grep -q "^import TM.RightMemo" $MODS); then cc "$HERE" TM/RightMemo.lean TM_RightMemo; fi
if (cd "$DIR" && grep -q "^import TM.FlatRun" $MODS); then cc "$HERE" TM/FlatRun.lean TM_FlatRun; fi
if (cd "$DIR" && grep -q "^import TM.Signal" $MODS); then cc "$HERE" TM/Signal.lean TM_Signal; fi
if (cd "$DIR" && grep -q "^import TM.Cascade" $MODS); then cc "$HERE" TM/Cascade.lean TM_Cascade; fi
if (cd "$DIR" && grep -q "^import TM.Talk" $MODS); then for f in Signal Cascade SharedWord Talk; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.Hybrid" $MODS); then cc "$HERE" TM/Hybrid.lean TM_Hybrid; fi
if (cd "$DIR" && grep -q "^import TM.\(CarryRun\|ChunkRun\|WordRuns\)" $MODS); then cc "$HERE" TM/CarryRun.lean TM_CarryRun; fi
if (cd "$DIR" && grep -q "^import TM.Tiling" $MODS); then cc "$HERE" TM/Tiling.lean TM_Tiling; fi
if (cd "$DIR" && grep -q "^import TM.DigitWord" $MODS); then cc "$HERE" TM/DigitWord.lean TM_DigitWord; fi
if (cd "$DIR" && grep -q "^import TM.BlockQueue" $MODS); then cc "$HERE" TM/BlockQueue.lean TM_BlockQueue; fi
if (cd "$DIR" && grep -q "^import TM.Stream" $MODS); then cc "$HERE" TM/Stream.lean TM_Stream; fi
if (cd "$DIR" && grep -q "^import TM.CarryWave" $MODS); then cc "$HERE" TM/CarryWave.lean TM_CarryWave; fi
if (cd "$DIR" && grep -q "^import TM.WallBlocks" $MODS); then cc "$HERE" TM/WallBlocks.lean TM_WallBlocks; fi
if (cd "$DIR" && grep -q "^import TM.\(ChunkRun\|WordRuns\)" $MODS); then cc "$HERE" TM/ChunkRun.lean TM_ChunkRun; fi
if (cd "$DIR" && grep -q "^import TM.WordRuns" $MODS); then cc "$HERE" TM/WordRuns.lean TM_WordRuns; fi
if (cd "$DIR" && grep -q "^import TM.SameTable" $MODS); then cc "$HERE" TM/SameTable.lean TM_SameTable; fi
if (cd "$DIR" && grep -q "^import TM.Return" $MODS); then for f in ReturnSym ReturnRules ReturnWords ReturnStart ReturnParts; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.Memo" $MODS); then cc "$HERE" TM/Memo.lean TM_Memo; fi
if (cd "$DIR" && grep -q "^import TM.ClimbRun" $MODS); then cc "$HERE" TM/SameTable.lean TM_SameTable; cc "$HERE" TM/ClimbRun.lean TM_ClimbRun; fi
if (cd "$DIR" && grep -q "^import TM.SymRun" $MODS); then cc "$HERE" TM/SymFact.lean TM_SymFact; cc "$HERE" TM/SymRun.lean TM_SymRun; fi
if (cd "$DIR" && grep -q "^import TM.RuleTable$" $MODS); then cc "$HERE" TM/KRun.lean TM_KRun; cc "$HERE" TM/RuleTable.lean TM_RuleTable; fi
if (cd "$DIR" && grep -q "^import TM.PassWord" $MODS); then cc "$HERE" TM/PassWord.lean TM_PassWord; fi
if (cd "$DIR" && grep -q "^import TM.BlockTable" $MODS); then cc "$HERE" TM/Memo.lean TM_Memo; cc "$HERE" TM/BlockTable.lean TM_BlockTable; fi
if (cd "$DIR" && grep -q "^import TM.SharedTape" $MODS); then for f in Memo BlockTable SharedTape; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
for f in $MODS; do m="${f%.lean}"; cc "$DIR" "$f" "M_${m//\//_}"; done
if (cd "$DIR" && grep -q "^import TM.PlaneWalk" $MODS); then cc "$HERE" TM/PlaneWalk.lean TM_PlaneWalk; fi
if (cd "$DIR" && grep -q "^import TM.FuelRun" $MODS); then cc "$HERE" TM/PairBlocks.lean TM_PairBlocks; cc "$HERE" TM/FuelRun.lean TM_FuelRun; fi
if (cd "$DIR" && grep -q "^import TM.WaysRun" $MODS); then for f in PairBlocks FuelRun Ways WaysRun; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.DigitVisit" $MODS); then cc "$HERE" TM/DigitVisit.lean TM_DigitVisit; fi
if (cd "$DIR" && grep -q "^import TM.DigitPower" $MODS "$@"); then cc "$HERE" TM/DigitVisit.lean TM_DigitVisit; cc "$HERE" TM/DigitPower.lean TM_DigitPower; fi
if (cd "$DIR" && grep -q "^import TM.ParitySweep" $MODS); then cc "$HERE" TM/ParitySweep.lean TM_ParitySweep; fi
if (cd "$DIR" && grep -q "^import TM.CommonWalk" $MODS); then for f in MixedWalk FallWalk PowSieve CommonWalk; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
if (cd "$DIR" && grep -q "^import TM.ScaleWalk" $MODS); then for f in LeadWalk ScaleWalk; do cc "$HERE" "TM/$f.lean" "TM_$f"; done; fi
"$LEANC" -shared -o "$NAT/lib.so" "$NAT"/*.o -Wl,--no-gc-sections
for f in "$@"; do
  echo "== $f (compiled code loaded)"
  start=$(date +%s)
  (cd "$DIR" && $LEAN --load-dynlib="$NAT/lib.so" "$f")
  echo "   $(( $(date +%s) - start )) s"
done
echo "ALL CHECKED"
