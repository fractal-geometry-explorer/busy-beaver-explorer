# The BB(6) holdout 1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE

Research materials on one of the six-state Turing machines whose halting status is open. **The question is not
settled here.** What this folder contains is a structural description of how the machine runs, the parts of it that
are proved (several of them in Lean 4), the computations behind the rest, and the programs that check them.

The full research log is [`notes/LAB_NOTES.md`](notes/LAB_NOTES.md). The summary page is
[`../pages/closing-gap-rule-map.html`](../pages/closing-gap-rule-map.html) (open it in a browser), including the table
"What is established, and how firmly"; [`../pages/mark-rule-stepper.html`](../pages/mark-rule-stepper.html) steps the
mark rules interactively.

## What is established

**Proved in Lean 4** (`lean/`, core library only, no Mathlib; no `sorry`):

- *The mark rules.* The tape is stripes `1010…` plus a few marks (gap `000`, marker `11`, wall `00`, block `111`);
  21 rules say how the machine moves them, each a theorem about `steps n` for every stripe length and any
  surrounding tape. Generated from the Python prover's traces (`rec/proofs.py`, `lean/gen_rules.py`).
- *The round theorem.* From the tape of any well-formed mark state, the machine reaches exactly the next round start
  that the mark model computes, or halts exactly where the model says it halts (`round_run`, `rounds_run`); from blank
  tape it follows the model for as many rounds as the model covers (`blank_rounds`).
- *The loop and its exit as theorems about the machine* (`lean/thm/`). The split trees are checked by a proved
  function, evaluated by Lean's kernel alone (`decide +kernel`, the check cut into subtree theorems). Each tree's
  leaves end at a stated event (`lean/BB6/Ends.lean`) that never holds after zero rounds:
  - `exit_stretch`: every loop state (walls at a, b, c, width E; a odd, b even, c odd, E even; every gap ≥ 390) runs
    without halting and with every end meeting at distance ≥ 3 until a clean tape, a break of the end-meeting chain,
    or a loop state again after a full pass (358 classes: 298 breaks, 58 clean tapes, 2 passes);
  - `endgame_stretch`: for every even R ≥ 2, every phase-0 pass start (walls at a, b, E − R − 1, width E; every gap
    ≥ 448) either has R in the closing set {2, 4, 8, 16, 24, 32, 48, 64, 176} and its left countdown L₁ in R's class
    (for these R in turn: L₁ ≡ 0 mod 2, 0 mod 2, 0 mod 8, 0 mod 32, 32 mod 64, 0 mod 64, 0 mod 128, 0 mod 128,
    0 mod 128; and L₁ ≡ 3 mod 7 always), or runs without halting and without a close until it leaves phase 0 or its
    end meetings leave the chain, at a round start that is not three walls, or it lands on three walls again by one
    of the loop's three steps, each with its exact map, checked at every such leaf: a full pass (R′ = R/16,
    L₁′ = L₁/64, W′ = E + 24), a half pass from E ≡ 2 mod 4 (R′ = R/2, W′ = E + 6) or a break of the chain at round 7
    (R′ = (4E + 4R − b + 110)/32, W′ = E + 24). One tree with R as a coordinate covers every R ≥ 178; each smaller R
    has its own tree;
  - the loop's chain (`LoopChain`, `loop_chain_halt` in `thm/LoopTheorem.lean` and `thm/LoopHalt.lean`): if the
    machine halts from a pass start with gaps ≥ 448, its run follows these steps through every landing whose gaps are
    again ≥ 448, at any width (by induction on the halting time, since a round-7 break can raise R; a half pass comes
    only as the first step, since every landing has W′ ≡ 0 mod 4). So within the loop a run closes only from a pass
    start whose R is in the closing set and whose L₁ is in R's class; otherwise it runs close-free until it leaves the
    chain (a round start that is not three walls, or a landing with a gap below 448, which from a width ≥ 2¹³ happens
    only after a half pass from a middle wall within 896 of the end: `landing_wide`, `loop_halt_leaves`). After that a
    run can come back to phase-0 pass starts and close later (see the notes, October 27).
  - **The σ bound** (`LoopChain.sigma`, `loop_halt_sigma`, `blank_halt_sigma`): a pass divides R³ and L₁² by the same
    factor, and the closing classes have R³/L₁² ≤ 176³/256², so a close through the loop needs R³/L₁² ≤ 176³/256² at
    the start of the chain's last run of full passes: log₂W ≤ σ + 6.38, with σ = 3 log₂(W/R) + 2 log₂(|L₁|/W) there.
    At a round-7 landing that needs E < 2²⁴, so from a pass start of width ≥ 2²⁴ a close through the loop is p full
    passes after at most one half pass (`LoopChain.close_wide`, `blank_halt_wide`). The bound is attained
    (R = 2,816, L₁ = −16,384: one pass to R = 176, L₁ = −256, then a close).
  - **Past the chain's end** (`BB6/PassTree.lean`, `thm/PassHalt.lean`): pass-start trees, built by an explorer proved
    to build only checked trees, follow the run on to the next landing (close-free, a step of the chain) or a wider
    one-marker clean tape, at every depth with nothing evaluated (`pass_next`). By induction on the halting time, a
    halt from a pass start of width ≥ 2¹³ follows the chain to a last pass start that is in a closing class, or in a
    cut class of its tree at every depth, or from which the run goes on to a wider clean tape and halts from there
    (`pass_halt_chain`). Some cut classes are real halts: 1/8 of the pass starts with R = 6 leave the loop at round 2
    and close at distance 0 in round 7, and the machine halts there (from walls 743, 1,802, 3,319, width 3,326, after
    11,362,209 steps; for the whole class in Lean, `pass_r6_halt`).
  - **Every close at the right end is a halt** (`BB6/CloseHalt.lean`, `thm/PassHaltClasses.lean`): a close with the
    end marker at distance 0 that the model reaches is a halt 54 steps later (`reach_close_halt`). Every close leaf of
    the pass-start trees halts; with R = 6's eighth they are eight classes by residues of b and W (all of R = 2, 3/8 of
    R = 4, 1/32 to 1/256 of R = 8, 16, 32 and 48), proved to halt (`pass_class_halt`), as is every pass start whose
    loop chain reaches one (`chain_class_halt`). In 600,000 random pass starts the model's run ends at a clean tape
    or at that close, and every close passes through one of the classes.
  - **Pass starts with R ≥ 178 that halt** (`thm/PassOpenHalt.lean`): past the loop chain's end the run can enter the
    loop again, through an end meeting off the chain whose halving chain runs to 0, and close. A family with R = 178
    does so at every width (walls a, b and b + 467, width b + 646, b ≡ 2,010 mod 2¹⁴, such as walls 1,523, 2,010 and
    2,477 and width 2,656, which closes in round 19), and the pass-start tree for R ≥ 178 leaves all of it open at
    every depth (`family_open_halt`, `sym_open_halt`). Seven more such families are proved (`open_halt_families`;
    an exhaustive scan of the widths 2,048 to 3,072 finds eleven closing placements, seven of which repeat at every
    width), and a full pass of the loop's chain can land on one (`full_pass_open_halt`: from R = 2,976 to R = 186 at
    width 13,400). The route repeats at every scale: for each j from 10 to 30 a family with R = 178 and
    W − b = 2^(j+2) − 378 meets the end off the chain at 2^j − 2, halves to 0 and closes (`reentry_open_halt`), and
    so does one with R = 182 (`reentry6_open_halt`), whose three-wall round start in round 7 is no landing of the
    loop's chain; a full pass lands on one at width 29,404 (`full_pass_open_halt6`: from R = 3,552 to R = 222).
    Above R = 483, two lanes with W − b + 2R + 22 = 2^(12+s) − 636 halt at every scale tried (`lane486_open_halt`:
    R = 486, s = 0 to 18), and four families with R = 230 halt with no other pass start on the way
    (`no_pass_open_halt`). Above R = 769 (`thm/LaneHalt.lean`), a family halts open at every depth on every lane a
    census at R = 770 to 1,004 finds, and δ at R = 998 at each scale from 2¹³ to 2³⁰ (`lane769_open_halt`), and on the
    routes found since, ζ at eleven scales among them (`route769_open_halt`), and on γ's lane Q + 5,116
    (`gamma769_open_halt`), where one is wider than 2⁴¹ with 15W ≤ 64(W − b), every condition the open case puts on
    the pass start (`lane769_far_wide`).

  The number of rounds in all three is existential (chosen per class by an untrusted program), but each stretch ends at
  its stated event. The first versions (`exit_no_halt`, `endgame_no_close`, `loop_no_close`, `loop_pass`) said only
  that the run reaches some round start without halting or closing, which zero rounds satisfy; see the notes,
  October 27, "The stretches must say where they end".
- *End to end from blank tape* (`lean/thm/EndToEnd.lean`, `lean/END_TO_END.md`): `blank_halt_clean` says that if the
  machine halts from blank tape, it first reaches a clean tape of even width W ≥ 2³² that the clean-tape tree leaves
  open at **every** depth, and halts from there, the mark model run from that clean tape reaching a close at the right
  end or an interior contact; `blank_halt_loop` adds that every pass start with gaps ≥ 448 the run passes is
  followed by the loop's close-free stretch, the halt coming only after it (after a pass start in a close class, or
  after the run leaves the loop). `never_halts_of_cut_classes` is the first read backwards: the question is reduced
  to the clean tapes of width ≥ 2³² left open at every depth (at 36 digits they lie in 1,660,024 residue classes of
  W/2 of measure 2.4 × 10⁻⁵, at 40 digits in 9,188,898 of measure 8.4 × 10⁻⁶: exactly the open classes of the
  exhaustive check, the smallest members of classes at the cone's edge being run directly). The pieces: the model's run from
  blank tape to the clean tape of width 2³² (`thm/Prefix.lean`, 1.2 × 10⁹ rounds by `native_decide`, the only
  evaluation `blank_halt_clean` rests on), and the clean-tape tree (`BB6/CleanTree.lean`, `BB6/RouteExplore.lean`,
  `thm/CleanTheorem.lean`): at every depth, from every clean tape of width ≥ 2³² outside the cut classes, the machine
  reaches a wider clean tape without halting. The tree is built by an explorer proved to build only trees that pass
  the check, so this part uses the standard axioms only.
  `blank_halt_clean_direct` (`lean/thm/EndToEndDirect.lean`) raises the bound to 2⁴¹: the clean tapes of width in
  [2³², 2⁴¹) in the cut classes (26,508,327 of them) are run one by one in Lean, each to a wider clean tape
  (`thm/CleanDirect.lean`, `native_decide`), and above 2⁴¹ the tree with the cone W ≥ 2⁴¹ leaves open the same
  classes. `blank_halt_exit` adds the exit stretch, to its exit event,
  after every loop state the run passes. `blank_halt_structure_kernel` is all of this from width 2²⁰ instead of 2³²,
  with **no `native_decide`** (the standard axioms only): `blank_prefix_kernel` (`thm/PrefixKernel.lean`) checks the
  run from blank tape to the clean tape of width 2²⁰ (294,033 rounds) with Lean's kernel, and the clean-tape tree over
  the widths ≥ 2²⁰ takes over from there. Its cut classes are the same (1,660,024 at 36 digits).
  With the loop entries and the pass-start trees (`lean/thm/CleanEntryHalt.lean`, `lean/thm/PassEntryHalt.lean`),
  `blank_halt_pass` follows the whole run: a halt from blank tape needs a clean tape of width ≥ 2⁴¹ in a cut class of
  the clean-tape tree with loop entries at every depth (1,255,963 classes at 36 digits, measure 1.83 × 10⁻⁵), or a pass
  start wider than 2⁴¹ in a cut class of its pass-start tree at every depth, reached from a loop entry that cannot close
  along the loop's chain. Some pass starts in those classes halt (1/8 of those with R = 6, `pass_r6_halt`). But the
  plain clean-tape tree follows the run on through every entry, so the run reaches such a pass start only after a clean
  tape that the plain tree leaves open at every depth (`blank_halt_open`; at 36 digits one of the 404,061 of its
  1,660,024 cut classes that meet a loop entry). And its loop chain ends at none with a right end below 178, where
  every known halt from a pass start closes: `blank_halt_small` (`lean/thm/SmallEndHalt.lean`) puts the pass start a
  halt needs in the tree for R ≥ 178,
  since past a loop entry that passes a small-end check (every entry at 36 digits does) the loop's chain ends at R ≥ 178
  (full passes keep R³/L₁², and a round-7 break from a width ≥ 2³⁷ lands above 177³/9). So the question is whether the
  run reaches one of the open clean tapes, and from those, one of the open pass starts with R ≥ 178:
  `blank_halt_open_small` (`lean/thm/OpenSmallHalt.lean`) states the two together, and `never_halts_of_open` says that a
  negative answer to both would show the machine never halts. The second is about reaching: open pass starts with
  R ≥ 178 that halt exist at every width (`sym_open_halt`, `open_halt_families`, `lean/thm/PassOpenHalt.lean`) and at
  every scale of the third gap tried (`reentry_open_halt`, `reentry6_open_halt`), also where a full pass of the loop's
  chain lands (`full_pass_open_halt`, `full_pass_open_halt6`). The run reaches none of the 29 families of
  `open_halt_families` and `reentry_open_halt`: the chain from a loop entry ends at a pass start
  with W ≤ 64R + 6 or 15W ≤ 64(W − b), which the families are only below width 2³⁵ (`blank_halt_not_family`,
  `lean/thm/WideHalt.lean`), and in fact with 15W ≤ 64(W − b) (`blank_halt_open_far`, `lean/thm/FarHalt.lean`), which
  keeps it off the eight routes by which the halting classes with R = 178 to 198 close (untrusted, `runs/reentry.py`;
  larger R has other routes), and with R ≥ 769 (`blank_halt_open_big`, `lean/thm/BigEndHalt.lean`), which keeps it
  out of every halting class with a smaller right end, whatever its route, the families of `reentry6_open_halt`
  (R = 182), `no_pass_open_halt` (R = 230) and `lane486_open_halt` (R = 486) among them; the two lanes of the last
  recur past that, at every R ≡ 486 (mod 512 or 1,024) and every scale, and pass starts with R ≥ 769 that halt, open
  at every depth, exist on every lane the census finds there and on every route found since (`lane769_open_halt`,
  `route769_open_halt`, `lean/thm/LaneHalt.lean`); on γ's lane Q + 5,116 one of them has the far shape and width
  above 2⁴¹ (`lane769_far_wide`), so there the shape alone does not rule out the halt.
  Deeper trees shrink the open clean tapes' measure (6,582,732 classes of measure 6.0 × 10⁻⁶ at 40 digits, 33,928,389
  of 1.93 × 10⁻⁶ at 44, by `native_decide` on all cores, `lean/BB6/MassPar.lean`), but not the number of open classes
  at a fixed number of digits: nearly every one holds a 2-adic value of W/2 that no depth settles, so closing them
  needs an argument that uses that W is an integer (`lean/END_TO_END.md`, "Deeper trees").
  Each such class holds a Cantor set of these values, not one (below every class cut at 24 digits but 2 the tree still
  cuts 42 to 304 classes at 36 digits), so no never-zero countdown can close a class, and an argument from integrality
  would have to settle a question of the Collatz kind (`integ/INTEGRALITY.md`).
- *The route tree* (`lean/thm/RouteTheorem.lean`, `lean/ROUTE_TREE.md`): `route_tree_clean`, the certificate's
  two-marker route tree as a theorem about the machine, at every depth and cone constant, with the standard axioms
  only (the same explorer); at 36 and 40 digits its cut classes are the Python certificate's (measure 5.9 × 10⁻⁶ and
  1.5 × 10⁻⁶, evaluated by `native_decide`).

- *Two more machines on this table* (`lean/BB6/Starts.lean`, `lean/thm/OtherStarts.lean`, kernel only; 26 December):
  `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` halts from blank tape iff this table does from blank tape in state C, and
  `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` iff it does from state B. The three runs never meet (the count mod 3 of `Count3.lean`),
  so clean-tape widths are 4, 0 and 2 mod 6 for the starts A, C and B. A halt of either needs a clean tape of width ≥ 65,540
  in the cut classes at every depth (`m1_halt_clean`, `m2_halt_clean`). The exhaustive check below is about all clean tapes, so
  it covers all three. `blankrun/cells.c` compares the mark model with each machine cell by cell (10¹⁰ steps), `blankrun/three.c`
  follows the three runs in the model.

- *A lower bound on the steps* (`lean/BB6/HopSteps.lean`, `lean/BB6/Sweep.lean`, `lean/thm/StartSteps.lean`,
  `lean/thm/StartStepsFar.lean`; 27 December): from blank tape in each of the states A, B and C there is no halt in the first
  7 · 10¹² steps (kernel only), 10²⁹ steps and 5 · 10³⁶ steps (`native_decide`, half a minute and 26 minutes). The other theorems here count
  rounds and leave the number of steps open. The first gap of a round start with one marker bounces to the end marker, at least
  6⌊(W − 6)/4⌋² steps (`clean_first_round`); `sweep`, the clean-tape explorer with the members of its open classes run
  directly, checks that every clean tape of width in [512, 2⁴⁵) reaches a wider one at most J = 1000 cells wider; together that is
  at least about 2¹³⁵/(8 J) steps to width 2⁴⁵ (`hop_chain`). The real run takes about 180 times as many.

**Proved by certificates with independent checkers** (`cert/`): the exact end of the loop (40,991 classes; 83,699
for starts in either phase), the short exit from the loop (358 classes), and the route tree to 36 and 40 digits.
Every endgame, any-phase and exit leaf also checks through the Lean-verified symbolic model (`lean/CheckEndgame.lean`,
`lean/CheckExit.lean`).

**Exhaustive computation** (`csearch/nrefdfs2.c`, its 128-bit copy `csearch/nrefdfs2w.c`, `dfs/`): every clean tape
below 2^65 reaches the next clean tape without a halt: 205 billion settled classes and 662 billion direct runs, about
6.7 × 10^55 machine steps (`dfs/merged64.txt`; to 60 digits, `dfs/merged60.txt`).

**The depth in steps** (estimated): from blank tape the machine's steps grow like 0.0224 W³ in the tape width W (measured
directly at every power of two from W = 128 to 8,192, where it takes 12,302,443,249 steps; the ratio stays between 0.0207
and 0.0226). The run followed in the mark model to width 2⁴³ (`blankrun/`) is therefore about 10³⁷ steps, and the
exhaustive check to width 2⁶⁵ reaches about 10⁵⁷.

**Measured and heuristic** statements (how runs enter the loop, the odds of a halt beyond the exhaustive range) are
marked as such in the notes and on the summary page; they are not proofs.

**A correction found by the formalization.** The simulator used by the Python checkers and the C explorers mishandles
one end-of-tape sequence (the "trailing wall": a shift reaching a block in the last three cells, then a later shift
reaching the wall it leaves). Instrumented reruns (`audit/`) of the certificate checkers, the exhaustive check to 46
digits, the route trees and the plateau exits reproduce their results exactly and never reach that sequence; the
deeper exhaustive runs were made with the uninstrumented program. See "The trailing wall" in the notes. **Fixed
(October 27):** the checkers, the C engines current work uses (`nrefdfs2`, `lined`, `rtree3d`, `rtree3e`, `gx3`) and
the stepper now write the canonical form, as the proved model does, and `simtest/` checks every one of them against
the proved model on random tapes. With the fixed programs the certificates (exit, endgame, any-phase, 36-digit route tree) check with unchanged output, and the
exhaustive check to 60 digits reproduces `dfs/merged60.txt` exactly (`dfs/merged60_fixed.txt`), with the corrected case never occurring; the 64-digit run (`dfs/merged64.txt`) was made with the fixed engine. The other
programs in `csearch/` are kept as they were run.

## How to check

**Lean** (built and checked with Lean 4.34.0; no Lake project, only a `lean` binary and its library):

```sh
cd lean
LEAN=/path/to/lean LEANLIB=/path/to/lib/lean ./check.sh        # all 25 files, about a minute; prints the axioms
# the theorem files: the exit and endgame trees and the run to width 2^20 evaluated by the kernel (their modules in
# parallel, about 4.5 minutes with 4 cores), the prefix, the direct runs below 2^41 and the clean-tape trees' measures
# with native_decide as native code, the halts after each stretch, and the end-to-end theorems (about 22 minutes with
# 4 cores):
LEAN=/path/to/lean LEANLIB=/path/to/lib/lean ./check_end.sh
# the route tree at every depth (seconds) and its measure at 36 digits (4 minutes; DEPTH=40 adds 40 digits, 16 more):
LEAN=/path/to/lean LEANLIB=/path/to/lib/lean ./check_route.sh --fast
```

`thm/gen_exit.py` and `thm/gen_endgame.py` regenerate the theorem files from the trees
(`python3 thm/gen_exit.py thm/exit_tree.txt thm`, `python3 thm/gen_endgame.py thm/endgame_sym.txt
thm/endgame_small.txt thm`), which the untrusted builder `ExploreNC.lean` produces (`ExploreNC exit 390`,
`ExploreNC sym 178 448`, `ExploreNC 176 448 ""`).

**Certificates** (Python 3, exact rational arithmetic):

```sh
cd cert
gunzip -k *.gz
python3 check_endgame.py endgame_leaves.txt
CHECK_NOPHASE=1 python3 check_endgame.py endgame_anyphase_leaves.txt
python3 check_exit.py exit_leaves.txt
python3 check_tree.py tree36_leaves.txt          # hours
```

## Layout

| folder | contents |
|---|---|
| `notes/` | the research log |
| `lean/` | the Lean development (`BB6/`), the certificate runners, the tree builders, and `thm/` with the theorem files |
| `cert/` | certificate files (compressed), the independent checkers, and their outputs |
| `csearch/` | the C explorers (exhaustive check, route trees, plateau exits, and earlier experiments) |
| `dfs/` | merged results of the exhaustive check to 54, 56, 58, 60 and 64 digits, and the driver |
| `simtest/` | the differential test of the simulators (Python, C, stepper) against the proved model and the bare machine |
| `blankrun/` | the machine's own run from blank tape followed in the mark model to width 2⁴², with every pass start it passes analysed (how the run reaches it, its distance to the halting families, lanes and wide condition, the settle depth of its cycle), and the run's tables and data (`blankrun/README.md`) |
| `audit/` | instrumented copies of the checkers and explorers used for the trailing-wall audit, with their outputs |
| `rec/` | the Python symbolic prover of the mark rules, and the Python research scripts (simulators, invariant searches, halt-odds estimates, end-of-loop studies) |
| `conc/` | Python studies of the routes into the loop, the extra-wall loops and their exits |
| `lines/` | Python studies of the lines of clean tapes (records, reach, frontier) |
| `rt3/` | drivers and pin-form scripts for the 64-digit route tree |
| `runs/` | the 64-digit route-tree summary, the exact plateau exits, and the pattern maps; `lanes.py` and `lanehit.c` (the main halting lane past the loop entries) and `reentry.py` (the halting routes' re-entries into the loop and their R³/L₁² bounds) and `chain_end.py` (where runs of full passes from the loop entries can end) and `chain_lanes.py` (the chain's pass starts from the loop entries against the halting lanes) and `entry_member.py` (which of the blank-tape run's loop entries lie in the entry classes) and `lane_sigma.py` (which census lanes R′³/L₁′² at the re-entry rules out from any entry) and `end_l1.py` (which lane values the end's own L₁ leaves) and `close_l1.py` (which lane values a close's own L₁ leaves), see `notes/LAB_NOTES.md`, October 27 and 28 |
| `stepper/` | the mark-rule engine of the stepper page (`engine.js`) and the Node scripts run on it |
| `m2/` | the first JavaScript explorations of the machine (event and round extraction) |
| `lock/` | locks for the extra-wall loops (October 27): P and Q pass maps as Lean theorems, the quadratic never-zero countdown of Q, locks for every periodic word, why mixtures have none, and why no such lock can settle the open cases, whose runs almost never reach the loop; the return pieces that make up two-marker runs, with the eight largest and their countdowns as Lean theorems, and the two-marker states that halt (`lock/LOCK_NOTES.md`) |
| `integ/` | whether the fact that widths are whole numbers can close the open clean-tape classes (October 27): the branching below every open class as Lean-evaluated counts, the branching of single two-marker segments, why no lock can exist for a class, and the search for invariants modulo odd primes (`integ/INTEGRALITY.md`) |
| `ngramcps/` | the n-gram CPS decider of the Coq-BB5 paper run from blank tape at every practical width, with and without its history augmentations: every run reaches the halt PACKET→block, and halting "twin" round starts, whose windows all occur in the run, prove that it fails at every width up to 1,000; why the paper's other deciders do not apply either (`ngramcps/README.md`) |
| `sib/` | a simulator for any six-state machine from blank tape |

The notes are a working log kept as the research went. Paths in them such as `../csearch/gx3.c` are relative to
`notes/`. They also refer to intermediate files (sampled runs, large explorer outputs, the per-part outputs of the
exhaustive check) that are not included here; every one of them is regenerated by the program the notes name.

The research scripts are kept as they were run, not cleaned up: each expects to be run from its own folder, and some
need a compiled explorer from `csearch/` or an output file that is not included.

This work was done by the repository owner with Claude, Anthropic's AI model.
