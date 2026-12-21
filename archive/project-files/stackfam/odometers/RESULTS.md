# Stack family "odometers": results (worker of thread "Simulate other stack-reduced families", 4 Dec 2026)

Eight machines: single-mode M0 (4,4) multi-layer stacks in DeepMind's PR 58. All eight are the "two-word sweeper"
family of the repo (prefix `1RB0LE_1LC0RE_0RA0LD_1LA`, or a mirrored relative). DeepMind's rule T here is only a
run-length encoding of the tape (blocks `1^(d+1) 0^(1 + b%4)`, the head in state A between them) with local
transitions (stages `cfg_M0` → `cfg_D` → pushdown). The repo's earlier work (the chain law, `Layers.lean`) is far
above that level, so no simulator of T was built. This round extended the chain law and stage law instead.

Nothing decisive: no halt was found and nothing was proved to run forever.

## Summary table

| machine | rule (human readable) | depth now (previous) | verdict / lead |
|---|---|---|---|
| 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- | chain law (kernel); era changes: wave transducer + rewrite (new) | unchanged: 1000 changes of era (`handoff.py`, earlier round; 510 changes = 2.4·10^297 events by `wordchain.py jump`) | open; R3 now closed-form (trusted); every F entry reads 0 |
| 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE--- | same as 0LB | **1000 changes of era, 3.7·10^581 events** (was 200, 1.3·10^112) | open; same transducer predicts all 990 changes |
| 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA--- | **stage law, now kernel-proved for this table** (ported from 1LE) | **458 stages, ~10^322 events** (was 10^11 steps of C) | open; "undecoded middle" = stage layout |
| 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- | stage law (trusted; Lean port not done: left rows differ for E1 = 0RA) | **367 stages, ~10^283 events** (was 10^11 steps) | open; "undecoded middle" = stage layout |
| 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC--- | chain law + defects (earlier rounds) | unchanged (~10^927 events) | not worked on this round |
| 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA--- | chain law + defects (earlier rounds) | unchanged (~10^906 events) | not worked on this round |
| 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- | stage law (earlier rounds, kernel) | unchanged (~10^480 events) | not worked on this round |
| 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- | mirrored relative of 0RE (not a renaming) | unchanged (10^11 steps) | not worked on; next: mirror the stage-law runner |

Events are machine-level events, each at least one step, so they are lower bounds on steps.

## 1. What an era change hands on (E1 = 0RA machines 0LB and 0LE)

Tool: `holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/erachange.py` (`collect`, `table`, `rewrite`, `fentries`).
Data: `data/x0lb.json.gz`, `data/x0le.json.gz` (1000 changes of era of each machine: phases, wave states, old and new
words, cell positions). Validation: `collect` reproduces the same records as the first version of the script. The
underlying runs are the repo's `wordchain.py` era jumps, which spot-check the chain law by running cell by cell.

**Phases.** At the last event of an era, Z + 1 starts nested units (a wrapping word sends 3 increments one at a time
to the next word). Phase a_i ∈ {1,2,3} = how many increments of its current batch word i has taken when the carry
leaves the last word. The phases follow from the words by the chain law alone.

**R3 in closed form (trusted).** The head's return to the event cell (the "wave") is a finite right-to-left
transducer. Its state on leaving word i is a function of (type of word i, state on entering it, word i empty?,
phase of word i+1). It starts in C off the last word; ending in A at the event cell means d > 0, ending in C means
d = 0. 23 rules:

- W not empty: C→E, A→D, B/E→(D if right phase 1,2 else E)
- W empty: C→(E,F,A for right phase 1,2,3), A→C, B/E→(D if right phase 1,2 else A)
- U not empty: E→C, D→A, C→A, A/F→(A if right phase 1,2 else C)
- U empty: E→(C,B,E) [0LE: (C,E,E)], D→A, C→A, A/F→(A if right phase 1,2 else E)
- Z: E→A, D→C, C→C, A/F→(C if right phase 1,2 else A)

So between non-empty words there are two modes (W: C→E with U: E→C, or W: A→D with U: D→A), and only empty words
switch between them. Validation: fitted on 990 changes of 0LB (69 keys, none ambiguous), it predicts all 990 changes
of 0LE (0 wrong, 0 unseen), and the reverse. Fitted on 0LB changes 10–499 alone, it predicts 489 of changes 500–999
right, 0 wrong, and 11 meet a key it has not seen.

**New words (trusted, 98.5 %).** In mode 1 a word's start moves +2 cells (a = 1) or −2 cells (a ≥ 2) and it reads
a − 1. In mode 2 it stays and reads 3 − a. Then the chain law's carries apply. When d is odd, a W is read as a U one
cell to its left and vice versa. Of the words whose neighbours are not empty, this matches 25,101 and misses 371
(0LB), or matches 24,635 and misses 408 (0LE). Not closed yet: the new Z (made of the d eaten N digits and the low
words), the last word (it gains a digit), words next to empty words, and the 1.5 % of misses.

**F entries (trusted).** In 400 changes of era, F is entered 2,417 times in 0LB and 2,386 times in 0LE. Every entry
ends a leftward sweep A E C D A E C D … over `1010 1010 …` that stops where D reads a 1. F always reads 0 there, with
`1 0 0 0 1 0` on its right. The cells before the sweep read `0 1 | 1 0 1 0 …`, which looks like the separator `01`
(token c) in front of a U (my interpretation; not checked word by word). A halt would need `1 1` there, as before a
U that follows d directly, which the chain grammar never has.

**The halting sibling 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1LB--- (busycoq PR_SOMDC23Halt.v).** It differs from 0LB
only in F0 (1LB). It follows the same chain law (`wordchain.py check 3000000`: 22,241 events by the law, 0
mismatches) and has the same F sweeps (`[0]1000 1…` windows in its first F entries). There F writes a 1 on the cell it
reads, turning `01` into `11`, which is the context in which a later sweep ends with F on a 1. That is the likely
mechanism of its halt; I did not follow its run to the halt. Runs: no halt in 2·10^10 plain steps; after 9 era jumps
(~4·10^7 events) it leaves the chain layout, and >10^11 further steps from there gave no halt. I had no local copy
of PR_SOMDC23Halt.v and did not fetch it.

## 2. The "undecoded middle" of 0LA and 0RE is the stage layout

The middle of these two machines is the stage layout of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---: the event cell
inside the tape with Z empty; on its left, base-3 words parted by `1010` (a wrap sends 2); on its right, the binary
chain (a wrap sends 3). The 1LE machine reaches it after 10^128 events; these two reach it early (by step 10^8).

- New tool `holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/stagerun.py MACHINE START STAGES`. It runs START
  plain steps, then follows the run with `stage_law.py`, the Lean law ported to Python. It checks every event run cell
  by cell against the law, jumps by the law iterated, spot-checks each jump (random points rebuilt and run cell by
  cell for 3 events), and runs every change of stage cell by cell. The final line printed by stage_law.run ("after
  10^128 events") is a 1LE leftover. Here the stages start after START steps.
- 0LA (`stagerun.py … 100000000 1000`, stopped by a 25-minute limit): 458 stages, ~10^322 events, no halt. 5,572
  consecutive pairs of events run cell by cell follow the law and none fail it. 22,318 spot-check events, 0
  mismatches. Log: `data/stagerun_0LA.log.gz`.
- 0RE (same command, same limit): 367 stages, ~10^283 events, no halt. 5,709 pairs follow the law, none fail it.
  24,655 spot-check events, 0 mismatches. Log: `data/stagerun_0RE.log.gz`.
- **Lean (kernel), 0LA.** `lean/Visit.lean`, `Layers.lean`, `Stage.lean`, `Junction.lean` are the 1LE files with the
  0LA table. They give the chain law `layer_event`, the stage law `chain_event` and `chain_event_open`, and the
  half-digit item `chain_event_junction`. Three 1LE rows pass through F reading 0 and fail here (`v_A_01_EcAfEaBa`,
  `v_B_11_EcAf`, `v_B_10_Bd`). Nothing uses them, so they were dropped. `lean/check.sh` passes (ALL CHECKED); no
  sorry.
- 0RE, Lean not done. The E1 = 0RA `Layers.lean` of 0LB checks for this table (3 rows dropped). But the left rows of
  `Stage.lean` differ: run on this table, `stage_rows.py` shows that a digit 2 and the top, entered in D, exit in A
  rather than E. So `chain_event` must be adapted. The scratch attempt is not in the repo.

What is trusted in the stage runs: that each tape read off the run is in the layout, the port of the Lean functions,
the jump arithmetic, and the changes of stage (run cell by cell; their law is not closed).

## Files changed / added (repo /home/user/bbe, mirrored under holdouts/ here)

- `holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/erachange.py` (new), `py/stagerun.py` (new), `README.md`
  (new section "The wave of a change of era", Status, Scripts), `status.json` (3 trusted claims, verdict paragraph).
- `holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---/README.md` (new section), `status.json` (4 trusted claims,
  verdict paragraph), `py/jump1000_summary.json` (new; the full 2.8 MB jump json was not kept in the repo).
- `holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/lean/Visit.lean`, `Layers.lean`, `Stage.lean`, `Junction.lean`
  (new), `lean/check.sh` (now also checks these four), `README.md` (Status, new section, run, open questions),
  `status.json` (kernel claim, trusted claim, verdict).
- `holdouts/1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/README.md` (Status, new section, run, open questions),
  `status.json` (trusted claim, verdict).

No longrun jobs were registered. Every run fit in the foreground or in a ≤25-minute background run.

## Open questions / next steps

1. Close the era-change map for 0LB/0LE: the new Z from the eaten N digits, the last word, and words next to empty
   words. Then the era map is fully symbolic (words → words) and can be iterated with residues only (H2 style).
2. Prove the wave transducer. Its rows are visit rows of `Visit.lean` type with the phase as input: `cwave` in
   1LE's `CWave.lean` is the E1 = 0RE analogue and the template.
3. Turn the F observation into a lemma: an F entry needs a left sweep ending at `?1 10 (1010)*`, and the chain
   grammar (plus the rewrite) never puts `11` before a U.
4. Port `chain_event` to E1 = 0RA (0RE): regenerate the left rows (`stage_rows.py` already gives them) and redo the
   composition in `Stage.lean` for the exit state A.
5. 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---: mirror the tape conventions of `stagerun.py`. Its tapes match those of
   0RE mirrored for most of the first 10^7 steps.
