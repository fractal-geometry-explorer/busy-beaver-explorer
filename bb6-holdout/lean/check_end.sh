#!/bin/bash
# Check the end-to-end theorem (run ./check.sh first):
#   1. the proved modules BB6/RouteTree.lean, BB6/CleanTree.lean, BB6/RouteExplore.lean, BB6/CleanRange.lean,
#      BB6/RouteEntry.lean, BB6/EntryTree.lean, BB6/CleanEntryTree.lean, BB6/SmallEnd.lean, BB6/WideEntry.lean,
#      BB6/BigEnd.lean, BB6/MassPar.lean, BB6/RouteEntryC.lean, BB6/EntryTestsC.lean and BB6/Count3.lean (the
#      machine's count of 1s plus state weight, conserved mod 3) (seconds);
#   2. the exit and endgame trees, the endgame trees that pass end meetings at distance 2, and the run from blank
#      tape to width 2^20, evaluated by Lean's kernel (`decide +kernel`; no compiler is trusted): the generated
#      modules thm/ExitPieces*.lean, thm/EndgamePieces*.lean and thm/EndgameClosePieces*.lean hold one theorem per
#      subtree, thm/PrefixPieces*.lean one per stretch of 5,000 rounds; they compile in parallel (JOBS at a time,
#      default 4; about 1 GB of memory each), and thm/ExitTheorem.lean, thm/EndgameTheorem.lean,
#      thm/EndgameCloseTheorem.lean and thm/PrefixKernel.lean assemble them;
#   3. the BB6 modules compiled to a shared library (lean -c, leanc), loaded with --load-dynlib so that native_decide
#      runs the evaluated checks as native code (this adds the C compiler to the trusted base; without it the prefix
#      alone takes about an hour in Lean's interpreter);
#   4. the theorem files, in stages whose files are independent and compile JOBS at a time: the kernel-checked run to
#      width 2^20 (thm/PrefixKernel.lean), the loop through its passes (thm/LoopTheorem.lean), the halts after the
#      exit and the loop, the loop's chain with end meetings at distance 2 passed, which closes only from R = 2, 4, 8,
#      16, 32 and 48 (thm/LoopClose.lean, nothing evaluated), the pass-start trees from a pass start to the next
#      landing or clean tape at every depth (thm/PassHalt.lean, the proved explorer of BB6/PassTree.lean, nothing
#      evaluated), and with the classes of thm/LoopClose.lean at their close leaves (thm/PassHaltClose.lean), the eighth
#      of the pass starts with R = 6 that halt (thm/PassHaltR6.lean, six rounds on the class evaluated by the kernel),
#      the eight classes of pass starts that the mark model takes to a close at distance 0, each a halt
#      (thm/PassHaltClasses.lean, the model run on each class by the kernel), the classes of pass starts that reach a
#      clean tape at once (thm/PassClean.lean, five or seven rounds on each class by the kernel), eight families of pass
#      starts with R >= 178 at every width that halt
#      and that the pass-start tree for R >= 178 leaves open at every depth, two more at each scale of the third gap
#      from 2^12 to 2^32 (R = 178 and R = 182), full passes of the loop's chain onto two of them, four with R = 230
#      that halt with no other pass start on the way, and two with R = 486 at each scale from 2^12 to 2^30
#      (thm/PassOpenHalt.lean, the model run on the families by the kernel), 88 more with R >= 769, one on each lane
#      of a census at R = 770 to 1,004, one at each scale from 2^13 to 2^30 on one lane, eleven on a route that census
#      misses, ten on the routes a census near R = 5,000 adds, five on a route a census with b free at every
#      R = 38 (mod 64) adds, 24 on gamma's lane W - b + 2R + 5,138 = 2^16 and two on that lane at 3 * 2^39 that are
#      wider than 2^41 with 15W <= 64(W - b), every condition the open case puts on the pass start (thm/LaneHalt.lean,
#      the same), the 4-wall pass on its whole class (thm/FourWallPass.lean, eight rounds by the kernel) and ten
#      families with 0 to 9 passes of it before the re-entry, so routes of every length (thm/RouteLoop.lean, the
#      same), the blank-tape prefix to width 2^32 (thm/Prefix.lean, about 4 minutes), the clean-tape tree at every depth
#      (thm/CleanTheorem.lean, the proved explorer, nothing evaluated), the clean tapes of width in [2^32, 2^41) run
#      one by one (thm/CleanDirect.lean, about 11 minutes), thm/EndToEnd.lean, thm/EndToEndDirect.lean and
#      thm/EndToEndClose.lean, the routes from two-marker states with their loop entries (thm/RouteTheorem.lean,
#      thm/RouteEntryTheorem.lean, thm/RouteEntryHalt.lean, nothing evaluated), the clean-tape tree with loop entries
#      and its chain from blank tape (thm/CleanEntryTheorem.lean, thm/CleanEntryHalt.lean, nothing evaluated), that
#      chain joined to the pass-start trees, with the plain clean-tape tree taken first where it resolves a clean tape
#      (thm/PassEntryHalt.lean), the same with loop entries from which the loop's chain ends at no small right end
#      (thm/CleanSmallTheorem.lean, thm/SmallEndHalt.lean, nothing evaluated), and the two together
#      (thm/OpenSmallHalt.lean), and with loop entries whose right end is at least a 32nd of the width, from which the
#      chain ends at a pass start of the wide shape that none of the 29 families above meets above width 2^35
#      (thm/CleanWideTheorem.lean, thm/WideHalt.lean, nothing evaluated), and with loop entries whose middle wall is
#      far from the end, from which the chain ends at a pass start with 15W <= 64(W - b) (thm/CleanFarTheorem.lean,
#      thm/FarHalt.lean, nothing evaluated), and with far loop entries from which no run of full passes ends at a
#      right end below 769, from which the chain ends at R >= 769 (thm/CleanBigTheorem.lean, thm/BigEndHalt.lean,
#      nothing evaluated), and the routes and the clean-tape tree with the loop entries that cannot close in the
#      narrower classes of closeClassC (thm/RouteEntryHaltC.lean, nothing evaluated), joined to the pass-start trees
#      with those classes (thm/PassEntryHaltClose.lean), and the clean-tape trees with those loop entries and the
#      small-end, wide, far or big-end checks (thm/CleanTreesC.lean, nothing evaluated), joined to the pass-start
#      trees in the theorems with those checks (thm/OpenHaltClose.lean, nothing evaluated), and six families of pass
#      starts with the far shape, R >= 769 and width above 2^41 that halt on the 4-wall loop's lanes with two to five
#      passes, three of them wider than 2^66 (thm/LoopFarHalt.lean, the model run on them by the kernel), which make
#      exactly that many passes (thm/RouteLoopFar.lean, the same), the two of
#      them at four and five passes that the conserved count keeps the run from blank tape off and two on the same
#      routes that meet it (thm/LoopFarCount.lean, the same), and the end-to-end statement with the count's widths
#      mod 6 (thm/CountHalt.lean, nothing evaluated); prints the axioms of the final theorems;
#   5. with them, the measure of the clean-tape trees' cut classes at 36 digits (thm/CleanMass.lean,
#      thm/CleanDirectMass.lean, thm/CleanKernelMass.lean, thm/CleanEntryMass.lean, thm/CleanEntryKernelMass.lean,
#      thm/CleanSmallMass.lean, thm/CleanWideMass.lean, thm/CleanFarMass.lean, thm/CleanBigMass.lean, about 5 minutes
#      each), with --deep also at 40 digits (thm/CleanMass40.lean, thm/CleanDirectMass40.lean, about half an hour each;
#      thm/CleanEntryMass40.lean, evaluated on all cores by BB6/MassPar.lean), and with --deeper also that of the tree
#      with loop entries at 44 digits (thm/CleanEntryMass44.lean, two hours of CPU, about an hour beside the --deep
#      files on 4 cores).  No theorem about the machine uses them.
# usage: LEAN=/path/to/lean LEANLIB=/path/to/lib/lean [JOBS=4] ./check_end.sh [--interpreted] [--deep] [--deeper]
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
LEANC=${LEANC:-$(dirname "$LEAN")/leanc}
export LEAN_PATH="$LEANLIB:$PWD/out"
JOBS=${JOBS:-4}
INTERP=""; DEEP=""; DEEPER=""
for a in "$@"; do
  case $a in
    --interpreted) INTERP=1 ;; --deep) DEEP=1 ;; --deeper) DEEPER=1 ;; *) echo "unknown option $a"; exit 1 ;;
  esac
done
for f in RouteTree CleanTree RouteExplore CleanRange RouteEntry EntryTree CleanEntryTree SmallEnd WideEntry BigEnd \
  MassPar RouteEntryC EntryTestsC Count3 Starts; do
  echo "== BB6/$f.lean"; $LEAN BB6/$f.lean -o out/BB6/$f.olean
done
for f in ExitStart EndgameStart EndgameCloseStart PrefixBase; do
  echo "== thm/$f.lean"; $LEAN thm/$f.lean -o out/$f.olean
done
PIECES=$(cd thm && ls PrefixPieces*.lean ExitPieces*.lean Endgame*Pieces*.lean | sed 's/\.lean$//')
echo "== thm/PrefixPieces*.lean, thm/ExitPieces*.lean, thm/Endgame*Pieces*.lean (kernel, $JOBS at a time)"
start=$(date +%s)
printf '%s\n' $PIECES | xargs -P "$JOBS" -I{} "$LEAN" thm/{}.lean -o out/{}.olean
echo "   $(( $(date +%s) - start )) s"
DYN=""
if [ -z "$INTERP" ]; then
  MODS="Basic Cycles Rules Iter Rows Rows2 Marks Model Mid Pkt Pkt2 Gap2 Blk Contact Events PktRun Round SymForm SymRound SymSplit Meets HaltClose HaltStretch Loop Ends RouteTree CleanTree RouteExplore CleanRange RouteEntry EntryTree CleanEntryTree SmallEnd WideEntry BigEnd MassPar"
  mkdir -p cbuild/so
  OBJS=""
  for f in $MODS; do
    # regenerate the C code and recompile only where it changed (a module's code can change with its imports)
    $LEAN BB6/$f.lean -c cbuild/so/$f.c.new > /dev/null
    if [ ! -f cbuild/so/$f.o ] || ! cmp -s cbuild/so/$f.c.new cbuild/so/$f.c; then
      mv cbuild/so/$f.c.new cbuild/so/$f.c
      $LEANC -O2 -fPIC -DLEAN_EXPORTING -c cbuild/so/$f.c -o cbuild/so/$f.o
    else
      rm cbuild/so/$f.c.new
    fi
    OBJS="$OBJS cbuild/so/$f.o"
  done
  $LEANC -shared -o cbuild/so/libBB6all.so $OBJS
  DYN="--load-dynlib=cbuild/so/libBB6all.so"
fi
# one theorem file; its output is printed when it is done
compile() {
  local s=$(date +%s)
  if $LEAN $DYN thm/$1.lean -o out/$1.olean > out/$1.log 2>&1; then
    echo "== thm/$1.lean ($(( $(date +%s) - s )) s)"; cat out/$1.log
  else
    echo "== thm/$1.lean FAILED"; cat out/$1.log; return 1
  fi
}
export -f compile
export LEAN DYN
stage() { printf '%s\n' "$@" | xargs -P "$JOBS" -I{} bash -c 'compile {}'; }
stage PrefixKernel EndgameTheorem ExitTheorem Prefix CleanTheorem RouteTheorem FourWallPass
stage OtherStarts                 # the two other machines on this table (half a minute, kernel only)
# each imports the one before (seconds each)
stage CleanEntryTheorem
stage CleanSmallTheorem
stage CleanWideTheorem CleanFarTheorem CleanBigTheorem
DEEPMASS=""
[ -n "$DEEP" ] && DEEPMASS="CleanMass40 CleanDirectMass40 CleanEntryMass40"
[ -n "$DEEPER" ] && DEEPMASS="$DEEPMASS CleanEntryMass44"
stage $DEEPMASS CleanDirect CleanMass CleanDirectMass CleanKernelMass CleanEntryMass CleanEntryKernelMass \
  CleanSmallMass CleanWideMass CleanFarMass CleanBigMass ExitHalt LoopTheorem RouteEntryTheorem EndgameCloseTheorem
stage LoopHalt
stage EndToEnd RouteEntryHalt PassHalt PassHaltR6 LoopClose
stage EndToEndDirect PassHaltClasses PassClean EndToEndClose PassHaltClose
stage CleanEntryHalt PassOpenHalt RouteEntryHaltC
stage PassEntryHalt LaneHalt CleanTreesC RouteLoop
stage SmallEndHalt PassEntryHaltClose LoopFarHalt
stage OpenSmallHalt RouteLoopFar LoopFarCount
stage WideHalt
stage FarHalt WindowHalt
stage BigEndHalt
stage OpenHaltClose
stage CountHalt
$LEAN thm/EndToEndAxioms.lean
echo "END TO END CHECKED"
