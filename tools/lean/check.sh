#!/bin/bash
# Compile Lean files in the order given, with a lean binary and its library (no Lake).  The shared library in
# tools/lean (TM.*) is always compiled first, into tools/lean/out, which every later file can import.
#
# usage: LEAN=/path/to/lean LEANLIB=/path/to/lib/lean tools/lean/check.sh [DIR FILE...]
#   DIR    the directory the files' module names are relative to (their .olean files go to DIR/out)
#   FILE   paths relative to DIR, in dependency order
# With no arguments it checks only the library and its tests.
#
# Build cache.  Each module gets a key: the SHA-256 of the lean version, the module name, the source file and the
# keys of the modules it imports (so a change anywhere below a module changes its key).  A module is not compiled
# again when
#   - its .olean in out/ was built from the same key (out/<module>.olean.key), or
#   - LEAN_CACHE names a directory holding <key>.olean.gz, which is then unpacked into out/.
# A module compiled with LEAN_CACHE set is stored there if it is part of the library or took at least
# LEAN_CACHE_MIN_SECONDS (default 3) to compile; quicker ones are not worth the space.  The key covers every input of the .olean, so a hit gives
# the file lean would have written; the proof in the source was checked when that file was first built.
# A hit touches the cached file, so tools/lean/cache_prune.sh can drop the least recently used entries first.
# LEAN_CACHE defaults to /mnt/project-files/lean-cache when that directory exists; LEAN_CACHE=off turns off both
# the shared cache and the out/ reuse, so every file is compiled and checked again.  A module that imports
# something other than Init, Std, Lean, the library or an earlier FILE is always compiled.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
if [ -z "$LEAN_CACHE" ] && [ -d /mnt/project-files/lean-cache ]; then LEAN_CACHE=/mnt/project-files/lean-cache; fi
MINSEC=${LEAN_CACHE_MIN_SECONDS:-3}
REUSE=1; if [ "$LEAN_CACHE" = off ]; then REUSE=0; LEAN_CACHE=; fi
mkdir -p "$HERE/out/TM"
export LEAN_PATH="$LEANLIB:$HERE/out"
LEANVER="$($LEAN --version)"
declare -A KEY  # module name -> key ("" if it cannot be cached)

# build SRC_DIR FILE : compile SRC_DIR/FILE to SRC_DIR/out/<module>.olean, reusing a cached build when the key matches
build() {
  local dir="$1" f="$2" mod="${2%.lean}" key="" imp k ok=1
  local name="${mod//\//.}" out="$1/out/${2%.lean}.olean"
  for imp in $(sed -n 's/^import[[:space:]]\+//p' "$dir/$f"); do
    case "$imp" in
      Init|Init.*|Std|Std.*|Lean|Lean.*) k=core ;;
      *) k="${KEY[$imp]}" ;;
    esac
    if [ -z "$k" ]; then ok=0; break; fi
    key+="$imp=$k;"
  done
  if [ $ok = 1 ] && [ $REUSE = 1 ]; then
    key="$( { printf '%s\n%s\n%s\n' "$LEANVER" "$name" "$key"; cat "$dir/$f"; } | sha256sum | cut -c1-64)"
  else
    key=""
  fi
  mkdir -p "$(dirname "$out")"
  if [ -n "$key" ] && [ -f "$out" ] && [ "$(cat "$out.key" 2>/dev/null)" = "$key" ]; then
    echo "   (unchanged, built before)"
    KEY[$name]=$key; return 0
  fi
  rm -f "$out.key"
  local c="$LEAN_CACHE/${key:0:2}/$key.olean.gz" tmp="$out.tmp.$$"
  if [ -n "$key" ] && [ -n "$LEAN_CACHE" ] && [ -f "$c" ] && gzip -dc "$c" > "$tmp" 2>/dev/null; then
    mv -f "$tmp" "$out"; echo "$key" > "$out.key"; touch "$c" 2>/dev/null || true
    echo "   (from the build cache)"
    KEY[$name]=$key; return 0
  fi
  rm -f "$tmp"
  local t0=$SECONDS
  (cd "$dir" && $LEAN "$f" -o "${out#$dir/}.tmp.$$")
  mv -f "$tmp" "$out"
  KEY[$name]=$key
  if [ -n "$key" ]; then
    echo "$key" > "$out.key"
    if [ -n "$LEAN_CACHE" ] && { [ "$dir" = "$HERE" ] || [ $((SECONDS - t0)) -ge "$MINSEC" ]; } \
        && mkdir -p "$LEAN_CACHE/${key:0:2}" 2>/dev/null; then
      # write once under a temporary name, then rename, so a reader never sees a partial file
      gzip -c "$out" > "$c.tmp.$$" && mv -f "$c.tmp.$$" "$c" || rm -f "$c.tmp.$$"
      STORED=1
    fi
  fi
}

STORED=0
# after one storing run in LEAN_CACHE_PRUNE_ODDS (default 5), keep the shared cache under its size limit
# (LEAN_CACHE_MAX_MB, default 300).  With 1 in 20 the cache reached twice its limit on a busy night (23 Dec 2026).
prune() { if [ $STORED = 1 ] && [ $((RANDOM % ${LEAN_CACHE_PRUNE_ODDS:-5})) = 0 ]; then LEAN_CACHE="$LEAN_CACHE" "$HERE/cache_prune.sh" "${LEAN_CACHE_MAX_MB:-300}" || true; fi; }
trap prune EXIT
for f in Basic Fin CTL ListFrame Sync Insert Shield Resync Rounds RLE MapOrbit RSim RSimCycle MacroRules Tame MacroRun ClockPhase PdsExit; do
  echo "== tools/lean/TM/$f.lean"
  build "$HERE" "TM/$f.lean"
done
build "$HERE" TM.lean
# TM.Hybrid is imported directly (not through TM.lean), so adding it changes no other module's key.
echo "== tools/lean/TM/Hybrid.lean"
build "$HERE" TM/Hybrid.lean
# TM.Cut and TM.Open (two ends joined at a cut; the simulator for a tape with an unknown side), TM.Cover (coverage
# checker) and TM.CoverTape, imported directly too.
for f in Cut Open Cover CoverTape; do
  echo "== tools/lean/TM/$f.lean"
  build "$HERE" "TM/$f.lean"
done
# TM.RLEIff (the run-length simulator stops exactly when the machine halts) is imported directly too.
echo "== tools/lean/TM/RLEIff.lean"
build "$HERE" TM/RLEIff.lean
# TM.Tiling (sweep transducers as checked tilings) is imported directly too.
echo "== tools/lean/TM/Tiling.lean"
build "$HERE" TM/Tiling.lean
# TM.GapQueue (maps that read low digits and write one digit at the top, run with a queue) is imported directly too.
echo "== tools/lean/TM/GapQueue.lean"
build "$HERE" TM/GapQueue.lean
# TM.GapQueueLong (the same for maps that now and then read very many digits) is imported directly too.
echo "== tools/lean/TM/GapQueueLong.lean"
build "$HERE" TM/GapQueueLong.lean
# TM.Untouched (machines that can only halt on untouched tape) is imported directly too.
echo "== tools/lean/TM/Untouched.lean"
build "$HERE" TM/Untouched.lean
# TM.OneSweep (from any tape, back to one end before a halt) and TM.FourOnes (its use for one table) and TM.NeedsWord (a halt needs a given word) are imported directly too.
for f in OneSweep FourOnes NeedsWord; do
  echo "== tools/lean/TM/$f.lean"
  build "$HERE" "TM/$f.lean"
done
# TM.Multiplier (two odometers whose digits multiply, with jumps) is imported directly too.
echo "== tools/lean/TM/Multiplier.lean"
build "$HERE" TM/Multiplier.lean
# TM.MultiplierUnits (what those odometers do to a word read in units of three cells) is imported directly too.
echo "== tools/lean/TM/MultiplierUnits.lean"
build "$HERE" TM/MultiplierUnits.lean
# TM.MultiplierBlocks (the same odometers followed on whole blocks of digits) is imported directly too.
echo "== tools/lean/TM/MultiplierBlocks.lean"
build "$HERE" TM/MultiplierBlocks.lean
# TM.WallBlocks (the marker counter of the forty F05 machines, block lists kept lazily) is imported directly too.
echo "== tools/lean/TM/WallBlocks.lean"
build "$HERE" TM/WallBlocks.lean
# TM.PairBlocks (whole blocks of rounds for the maps that subtract the smaller count and triple it) is imported directly too.
echo "== tools/lean/TM/PairBlocks.lean"
build "$HERE" TM/PairBlocks.lean
# TM.ResidueWalk (walks steered by the remainders of a growing number, many rounds at once) is imported directly too.
echo "== tools/lean/TM/ResidueWalk.lean"
build "$HERE" TM/ResidueWalk.lean
# TM.KRun (long runs of a map on numbers in Lean's kernel) is imported directly too.
echo "== tools/lean/TM/KRun.lean"
build "$HERE" TM/KRun.lean
# TM.PairRun (the maps of TM.PairBlocks in Lean's kernel) is imported directly too.
echo "== tools/lean/TM/PairRun.lean"
build "$HERE" TM/PairRun.lean
# TM.RuleTable (long runs in Lean's kernel from a table of rules found by tools/py/ruletable) is imported directly too.
echo "== tools/lean/TM/RuleTable.lean"
build "$HERE" TM/RuleTable.lean
echo "== tools/lean/TM/RuleTableText.lean"
build "$HERE" TM/RuleTableText.lean
# TM.MixedWalk (walks on a growing number with several kinds of passes, many passes at once) is imported directly too.
echo "== tools/lean/TM/MixedWalk.lean"
build "$HERE" TM/MixedWalk.lean
# TM.FallWalk (the same for passes that can make the number smaller) is imported directly too.
echo "== tools/lean/TM/FallWalk.lean"
build "$HERE" TM/FallWalk.lean
# TM.RadixWalk (the same in any number base, independent of the others) is imported directly too.
echo "== tools/lean/TM/RadixWalk.lean"
build "$HERE" TM/RadixWalk.lean
# TM.LeadWalk (maps on two numbers that compare them, many steps at once from the leading digits) is imported directly too.
echo "== tools/lean/TM/LeadWalk.lean"
build "$HERE" TM/LeadWalk.lean
# TM.EndsWalk (the same for maps that also read the last digits) is imported directly too.
echo "== tools/lean/TM/EndsWalk.lean"
build "$HERE" TM/EndsWalk.lean
# TM.MovingShield (two runs that differ in a finite part of a growing end halt together) is imported directly too.
echo "== tools/lean/TM/MovingShield.lean"
build "$HERE" TM/MovingShield.lean
# TM.Return* (returns of the head to a wall: symbolic rules, a recursive evaluator, long runs in parts) are imported directly too.
for f in ReturnSym ReturnRules ReturnWords ReturnStart ReturnParts; do
  echo "== tools/lean/TM/$f.lean"
  build "$HERE" "TM/$f.lean"
done
# TM.WordCounter (a word counting down against a counter counting up, whole stretches at once) is imported directly too.
echo "== tools/lean/TM/WordCounter.lean"
build "$HERE" TM/WordCounter.lean
# TM.Push (the two-word sweepers as one map on one side of the tape) is imported directly too.
echo "== tools/lean/TM/Push.lean"
build "$HERE" TM/Push.lean
# TM.History (two starts with the same history cannot both halt, so few starts halt) is imported directly too.
echo "== tools/lean/TM/History.lean"
build "$HERE" TM/History.lean
# TM.PairWalk (a walk on pairs with doublings, counted with TM.History) is imported directly too.
echo "== tools/lean/TM/PairWalk.lean"
build "$HERE" TM/PairWalk.lean
# TM.HalvingWalk (a walk on two numbers shared by five machines, counted with TM.History) is imported directly too.
echo "== tools/lean/TM/HalvingWalk.lean"
build "$HERE" TM/HalvingWalk.lean
# TM.SameTable (the same table with the states renamed, or in a mirror, started in another state) is imported directly too.
echo "== tools/lean/TM/SameTable.lean"
build "$HERE" TM/SameTable.lean
# TM.Front (what a round of TM.Push does to a word of whole digits and separators) is imported directly too.
echo "== tools/lean/TM/Front.lean"
build "$HERE" TM/Front.lean
# TM.FrontRun (the rounds on whole digits and separators as a program) is imported directly too.
echo "== tools/lean/TM/FrontRun.lean"
build "$HERE" TM/FrontRun.lean
# TM.FrontFar (the same program for compiled code: very long runs) is imported directly too.
echo "== tools/lean/TM/FrontFar.lean"
build "$HERE" TM/FrontFar.lean
# TM.FrontStop (where that program can stop: a short list of digit strings) is imported directly too.
echo "== tools/lean/TM/FrontStop.lean"
build "$HERE" TM/FrontStop.lean
# TM.FrontEnd (a stop needs a front that almost reaches the end of the word) is imported directly too.
echo "== tools/lean/TM/FrontEnd.lean"
build "$HERE" TM/FrontEnd.lean
# TM.DfaPair (closed sets given by two deterministic automata, for large certificates) is imported directly too.
echo "== tools/lean/TM/DfaPair.lean"
build "$HERE" TM/DfaPair.lean
# TM.CarryRun (a fast run on blocks of cells, one block carried behind the head) is imported directly too.
echo "== tools/lean/TM/CarryRun.lean"
build "$HERE" TM/CarryRun.lean
# TM.RightMemo (a run that remembers what whole right parts of the tape do) is imported directly too.
echo "== tools/lean/TM/RightMemo.lean"
build "$HERE" TM/RightMemo.lean
# TM.FlatRun (a fast run on blocks of cells in one flat array, for irregular tapes) is imported directly too.
echo "== tools/lean/TM/FlatRun.lean"
build "$HERE" TM/FlatRun.lean
# TM.Memo (a memoized run on a tree of blocks, for counters nested in counters) is imported directly too.
echo "== tools/lean/TM/Memo.lean"
build "$HERE" TM/Memo.lean
# TM.SymFact, TM.SymRun (a run with the lengths of long runs as unknowns, repeated patterns taken at once) are imported directly too.
echo "== tools/lean/TM/SymFact.lean"
build "$HERE" TM/SymFact.lean
echo "== tools/lean/TM/SymRun.lean"
build "$HERE" TM/SymRun.lean
# TM.BlockTable (a run on blocks of cells with one table, for machines that leave most of the tape behind) is imported directly too.
echo "== tools/lean/TM/BlockTable.lean"
build "$HERE" TM/BlockTable.lean
# TM.ChunkRun (a run on chunks of 16 cells, looked up in one table) is imported directly too.
echo "== tools/lean/TM/ChunkRun.lean"
build "$HERE" TM/ChunkRun.lean
# TM.WordRuns (a tape as a list of repeated words) is imported directly too.
echo "== tools/lean/TM/WordRuns.lean"
build "$HERE" TM/WordRuns.lean
# TM.SharedTape (a run on shared trees of blocks that remembers every crossing) is imported directly too.
echo "== tools/lean/TM/SharedTape.lean"
build "$HERE" TM/SharedTape.lean
# TM.DfaPairExit (the same with exits: a halt comes only after an exit) is imported directly too.
echo "== tools/lean/TM/DfaPairExit.lean"
build "$HERE" TM/DfaPairExit.lean
# TM.DfaPairRuns (no long run of 1s before an exit) is imported directly too.
echo "== tools/lean/TM/DfaPairRuns.lean"
build "$HERE" TM/DfaPairRuns.lean
# TM.DigitRun (sequences steered by their last digits, many terms at once) is imported directly too.
echo "== tools/lean/TM/DigitRun.lean"
build "$HERE" TM/DigitRun.lean
# TM.Signal (the crossings of one cut follow an eventually periodic word) is imported directly too.
echo "== tools/lean/TM/Signal.lean"
build "$HERE" TM/Signal.lean
# TM.Cascade (a half line driven by a long word, in short stretches) is imported directly too.
echo "== tools/lean/TM/Cascade.lean"
build "$HERE" TM/Cascade.lean
# TM.SharedWord (long words as trees with shared parts) and TM.Talk (two sides of a cut, each followed alone through a long conversation).
echo "== tools/lean/TM/SharedWord.lean, Talk.lean"
build "$HERE" TM/SharedWord.lean
build "$HERE" TM/Talk.lean
# TM.FewStarts (few starts halt when each number has few numbers before it) is imported directly too.
echo "== tools/lean/TM/FewStarts.lean"
build "$HERE" TM/FewStarts.lean
# TM.PowSieve (tripling against thresholds 5·2^k - k - 6, walked backwards by remainders) is imported directly too.
echo "== tools/lean/TM/PowSieve.lean"
build "$HERE" TM/PowSieve.lean
# TM.CommonWalk (maps on several numbers as a walk on one number, needs TM.FallWalk) is imported directly too.
echo "== tools/lean/TM/CommonWalk.lean"
build "$HERE" TM/CommonWalk.lean
# TM.DigitWord (one counter model for two tables: words of digits, trips over them, and a program that answers for a word) likewise.
echo "== tools/lean/TM/DigitWord.lean"
build "$HERE" TM/DigitWord.lean
# TM.Stream (two halves of the tape that answer each other: a program for any machine, and its proof) likewise.
echo "== tools/lean/TM/Stream.lean"
build "$HERE" TM/Stream.lean
# TM.CarryWave (a row of digits, each fed by the one below and settled for all time) is imported directly too.
echo "== tools/lean/TM/CarryWave.lean"
build "$HERE" TM/CarryWave.lean
# TM.BlockQueue (maps that eat low digits and write one digit at the top, run with a queue) is imported directly too.
echo "== tools/lean/TM/BlockQueue.lean"
build "$HERE" TM/BlockQueue.lean
# TM.PlaneWalk (walks on two growing numbers steered by n mod 4, many rounds at once) is imported directly too.
echo "== tools/lean/TM/PlaneWalk.lean"
build "$HERE" TM/PlaneWalk.lean
# TM.Meet and TM.MeetFind (a run on irregular spots and the alternating gaps between them, many cycles at once) are imported directly too.
echo "== tools/lean/TM/Meet.lean, TM/MeetFind.lean"
build "$HERE" TM/Meet.lean
build "$HERE" TM/MeetFind.lean
# TM.Span and TM.SpanFind (the same for any repeated words between the spots) are imported directly too.
echo "== tools/lean/TM/Span.lean, TM/SpanFind.lean"
build "$HERE" TM/Span.lean
build "$HERE" TM/SpanFind.lean
# TM.FuelRun (a machine that burns fuel cannot halt before the fuel is gone) is imported directly too.
echo "== tools/lean/TM/FuelRun.lean"
build "$HERE" TM/FuelRun.lean
# TM.ParitySweep (round trips that take running parities, 2^k of them at once) is imported directly too.
echo "== tools/lean/TM/ParitySweep.lean"
build "$HERE" TM/ParitySweep.lean
# TM.Ways and TM.WaysRun (a run in blocks of cells that remembers its loops) are imported directly too.
for f in Ways WaysRun; do
  echo "== tools/lean/TM/$f.lean"
  build "$HERE" "TM/$f.lean"
done
# TM.FairShare (over q^k starts in a row all remainder sequences are equally frequent) is imported directly too.
echo "== tools/lean/TM/FairShare.lean"
build "$HERE" TM/FairShare.lean
# TM.WalkShare (how rarely a walk that moves down by one comes down to 0) is imported directly too.
echo "== tools/lean/TM/WalkShare.lean"
build "$HERE" TM/WalkShare.lean
# TM.PairCount (pairs of numbers counted on lines) and TM.SubTripleCount (few pairs halt when a round subtracts the smaller number
# from the larger and triples it) are imported directly too.
echo "== tools/lean/TM/PairCount.lean and SubTripleCount.lean"
build "$HERE" TM/PairCount.lean
build "$HERE" TM/SubTripleCount.lean
# TM.ClimbRun (a word next to a run of ones kept as a number, for the climbing-run pair) is imported directly too.
echo "== tools/lean/TM/ClimbRun.lean"
build "$HERE" TM/ClimbRun.lean
# TM.DigitVisit (counters on digit words, many visits at once) is imported directly too.
echo "== tools/lean/TM/DigitVisit.lean"
build "$HERE" TM/DigitVisit.lean
# TM.PassWord (rounds of nested visits on a word, with a lower bound for the steps) is imported directly too.
echo "== tools/lean/TM/PassWord.lean"
build "$HERE" TM/PassWord.lean
# TM.DigitPower (the same with repeated pieces, through the events at the last digit) is imported directly too.
echo "== tools/lean/TM/DigitPower.lean"
build "$HERE" TM/DigitPower.lean
# TM.ScaleWalk (the same with a third number that only doubles) is imported directly too.
echo "== tools/lean/TM/ScaleWalk.lean"
build "$HERE" TM/ScaleWalk.lean
# TM.Dialogue, TM.DialogueFind, TM.Duet (half tapes visited very many times, as short lists of visits) are imported directly too.
for f in Dialogue DialogueFind Duet; do
  echo "== tools/lean/TM/$f.lean"
  build "$HERE" "TM/$f.lean"
done
if [ $# -eq 0 ]; then
  mkdir -p "$HERE/out/Test"
  for f in BB2 BB4 Loop2 Loop2Cert Examples ListFrame Sync Cycle PdsBB4 Cover DfaPair; do
    echo "== tools/lean/Test/$f.lean"
    build "$HERE" "Test/$f.lean"
  done
  echo "ALL CHECKED"
  exit 0
fi
DIR="$(cd "$1" && pwd)"; shift
mkdir -p "$DIR/out"
export LEAN_PATH="$LEAN_PATH:$DIR/out"
for f in "$@"; do
  echo "== $f"
  build "$DIR" "$f"
done
echo "ALL CHECKED"
