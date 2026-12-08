# The "monotone list" holdouts: an order-based attack (lead 44, 5 December 2026)

The community tracker files six open holdouts under **Monotone list**. Lead 44 of the 5 December list proposed
looking for an order on the list (block-wise domination) under which every sweep is monotone, and proving from it
that the head never re-enters a halting context. This note records what came of that. **No machine was decided.**
The idea does not apply as stated, the halt doors turn out to be very local, and two generic searches built for the
job (below) do not close. Everything here comes from simulation (C simulators, `tools/monolist/`) unless it says
otherwise.

The six machines are three tables (`holdouts/related.json`):

| table | machines (full TNF names) | the list |
|---|---|---|
| T25 | `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`, `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`, `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` (one table, three start states, one of them mirrored) | runs of `001` (even) separated by `0001`, complemented by every sweep |
| T89 | `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`, `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` (one table, mirrored, two start states) | segments `x^k` (x = `10111110`) with separators that behave like carried digits |
| alone | `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` | pairs of `(10)`-blocks (big x, small y) |

## 1. Is the list monotone?

Not in a sense that gives an order for free.

- **1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---**: between left visits every pair (x, y) becomes (x − δ, y + δ). The
  big blocks shrink; the list is not monotone in any entrywise order (README of the machine).
- **T89**: the leading segment gains one word per sweep, but the separators between segments move like digits being
  carried, so the segment lengths go up and down (README of 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB).
- **T25**: looked at closely here (section 2). Every entry that survives a cycle has grown by 2, but entries are also
  eaten at the right end (they feed a counter) and created at the left end, so the list as a whole is not monotone
  either; "every entry +2" holds only for the entries that are carried over.

So the order would have to be on cycles, not sweeps, and to define it one needs the cycle map, which is exactly what
is missing for all six machines.

## 2. What a T25 cycle does (1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC)

Write `a = 001`, `b = 0001` and their complements `c = 110`, `d = 1110`. At the start of a cycle the head has just
complemented the whole tape on a rightward pass; the tape is a short left end, then the list as `d c^x1 d c^x2 ...`,
then a long run `c^n` (the counter), and the head at the right end.

1. **Refill** (proved in Lean on 7 December 2026, `lean/Refill.lean` of the machine). The head bounces between the
   counter and the last list entry. Each bounce of three turns eats one `c`
   of the last entry and adds to the counter (steps 330,842 to 335,437: the last entry `d c^4` is eaten while the
   counter, written `0 1 a^n` at that moment, grows from `a^33` to `a^56`).
2. **Conveyor** (one whole conveyor step, both kinds of round trip and the turn between them, proved in
   Lean on 7 December 2026 for even entries and lists of any length: `conveyor_step` in `lean/Trip.lean`). The head then makes one round trip per list entry, from the right end to the boundary between the
   complemented list (left) and the restored list (right) and back. Each round trip moves the last complemented entry
   `d c^x` across the boundary, where it reappears as `b a^(x+2)`, and takes 1 from the counter on each of its two
   turns. From the run (step: left part, head, right part; the first `0 1 a^n` is the restored list's front, the
   last one the counter):

        339,525   ... d c^18 d c^11 11 <B> 0 1 a^11 b a^12 b a^12 b a^12 b a^12 0 1 a^49
        340,326   ... d c^18           <C> 1 a^12 b a^12 b a^12 b a^12 b a^12 b a^12 0 1 a^48
        341,253   ... d c^4 d c^17 11  <B> 0 1 a^13 b a^12 b a^12 ... 0 1 a^47
        342,250   ... d c^4            <C> 1 a^18 b a^14 b a^12 ... 0 1 a^46
        344,632   ... d c^6            <C> 1 a^4 b a^20 b a^14 b a^12 ... 0 1 a^45

   The entry `c^12` (shown half moved as `c^11 11`) settles as `a^14`, the entry `c^18` as `a^20`, and `c^4` is on its
   way (`1 a^4`); the counter loses 1 per turn.

   The turning point moves one entry to the left per round trip, so the cycle costs about (list length) x (tape
   width) steps.
3. **Left end.** When the boundary reaches the left end the head extends the tape to the left a number of times
   (8 times at steps 13,379,860 to 13,494,513, each extension adding one `b`, that is one entry 0), and a new cycle
   starts with a rightward pass that complements everything again.

After the last extension (step 13,494,581) the head runs right once over the whole list, one entry at a time (a
zig-zag of about 175 steps per entry, steps 13,499,470 to 13,506,508), and complements it unchanged: the front
`0 1 a b^7 a^4 b a^2 ...` becomes `1 0 d^7 c^4 d c^2 ...`, so the 0-entries are not merged or recoded, they stay
as entries `d` (0 copies of `c`). Then the refill starts at the right end with the last entry, and the next cycle
runs as above. The values that look irregular (a 16 or 18 among 4s and 6s) are entries of different ages: each
cycle adds 2 to every entry, and the left end adds new 0-entries.

**What is proved in Lean (7 December 2026).** The refill (`lean/Refill.lean`) and one whole conveyor step
(`conveyor_step` in `lean/Trip.lean`, by induction on the list): with the last complemented entry
`1110 (110)^(2x+1) 11` left of the boundary, an odd front entry, even entries and an odd counter, two round trips
and the turn between them carry that entry across and return to the same shape. **Not proved yet:** the conveyor
step when the complemented entry before it is a 0-entry `d` (the lemma needs at least one `110` there), the left
end extensions, the complementing pass, and the hand-overs between the phases. Those close the cycle map; the
invariant "front odd, carried entries even, counter odd" that `conveyor_step` preserves is the natural candidate for
the list invariant that rules out `111` ahead of the head.

**Correction and the full set of phases (8 December 2026).** Following the head's turning points over whole cycles
(not only the boundary moments) changes the picture above in three ways.

- *Every round trip goes to the right end.* The conveyor's round trips run from the boundary to the counter and back
  (slow zig-zag right, fast sweep left), and so do the "extensions" at the left end: each of those is one more round
  trip from the left end, costing one counter `001` and pushing one 0-entry onto the front. They stop when the
  counter is empty. The "rightward pass that complements everything" after the last extension is simply the last
  round trip, which finds no counter at the right end.
- *The counter often runs out before the boundary reaches the left end.* The refill then starts at the right end
  anyway and the conveyor restarts from the right end, while the old boundary stays frozen in the list (a short odd
  word such as `0 1`, `0 5` or `.1` among the entries) until a later sweep reaches it. In the first 10^9 steps there
  are 61 refills (`tools/monolist/t25refills.c`, starts less than 10^6 steps apart counted as one): in 28 the counter ran out before the left end (no extension), in 28 the boundary reached the left
  end and 2 to 63 extensions followed, and 5 had exactly one. At most two frozen boundaries were seen at once.
- *0-entries are crossed by the zig-zag, but they change the turn.* The rightward zig-zag crosses an entry `0001`
  with no `001` like any other: it passes through state A on the first cell after it, as it does at every entry
  (`zero_entry_A`, `zero_entry_B` in `lean/Turns.lean`; that cell is always 0). What differs is the turn near the
  boundary: when the complemented entry before the one being carried is a 0-entry `1110`, the head does not come
  back to the boundary as in `turn_t` but goes on right in state C over the whole restored list, a different pass.

So the cycle map has more branches than "refill, conveyor, left end": the pieces still to prove are the turns at a
0-entry and at a frozen boundary, the passes they start, the extension round trip, and the refill when it reaches
the entry before the last. `lean/Turns.lean` proves the zig-zag over a 0-entry and the hand-over out of the
conveyor into the refill, `exhaust_one` / `exhaust_zero`: the turn at the right end when the counter holds one `001`
or none, it ends with C on the blank cell after `11`, the shape where the refill rules start.

A shape explorer was started for the remaining branches (`/mnt/project-files/t25-cycle/`, not in the repository
yet): a symbolic run in which a whole list of entries is one token and is crossed in one step by a rule found
automatically from a single entry (`zigzag` and `sweep` rules come out as in `Trip.lean`). It already reproduces the
conveyor round trip; the turns at the boundary need entries cut at a different place than the sweeps that made
them, which is the next thing to handle.

**Shapes at long turns are few (8 December 2026, later).** Every head turn of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC
in the first 10^9 steps whose sweep covers at least a sixth of the tape was abstracted to list level: each run of
entries on the left (`1110 (110)^(2k)`, 0-entries included) and on the right (`(001)^(2k) 0001`) became one list
token, and the front, the carried entry and the counter became parity-keeping parameters. All 18,526 such turns fall
into 246 shapes with 329 observed transitions. The count reaches 245 at 5.7·10^8 steps and stays put to 10^9. A
symbolic run of each shape (lists crossed by rules found automatically) lands on a shape in every branch for 157 of
the 240 shapes after normalising, and no branch halts. The rest, mostly the turn where C sits at the end of the
left list, branch too much to finish. Every unresolved branch tried with small concrete values (60 of 60) reaches a
known shape on the real machine. This is a map found by sampling, not a proof. Code, seeds and results:
`/mnt/project-files/t25-cycle/` (project files, not in the repository); the next step there is to stop splitting on
parameters that only set a list's length.

**Halt door.** Only A reading 1 halts; A is entered only by E1 → 1RA, and E only by C1 → 0RE. So a halt at step t
needs, at step t − 2, the head in state **C reading 1 with `1 1` on the two cells to its right**, so a `111` that
starts under the head in a state other than D. Call "no `111` right of the head, except one starting under the head
in state D" the side invariant; it implies that the machine never halts. From blank tape a `111` right of the head
can only appear through C0 → 1LD with `C> 0 1 1` (which also breaks "C never has `11` ahead") or F0 → 1LB, and the
latter is harmless because F always has the 0 just written by B to its right. Checked on all three T25 machines for 10^9 steps (`chkdoor.c`, `chk111.c`; for the two renamed starts the
state is renamed and for the mirrored one the side is mirrored):

| machine | state with `11` ahead | `111` ahead of the head (except under the head in the exempt state) |
|---|---|---|
| 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC | C: 0 times (C sees a 1 next 3,277,336 times) | 0 (exempt D: 1,630,880) |
| 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB | B: 0 times (3,267,156) | 0 (exempt A: 1,628,371) |
| 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- | A, mirrored: 0 times (3,272,223) | 0 (exempt B: 1,626,345) |

So the three machines share one sufficient condition for never halting: **the side ahead of the sweeps never holds
`111`**. In words: right of the head the tape is always in the uncomplemented form (`001`, `0001`, and short
leftovers of the zig-zags), which has no `111`; the complemented words `1110` stay behind the head. The right side's
language is small: of the 256 words of 8 cells, only 61 occur right of the head in 3·10^7 steps (102 of 1,024 for
10 cells).

**Robustness.** From the configuration at the start of the cycle at step 13,526,823, changing one list entry by ±1
(making it odd) or setting it to 0, at three places (entries 5, 30 and 60 of 83), gives no halt in 3·10^8 steps
(a throwaway script, not kept). The fuzz screen already found that single and triple bit flips never
halt (`fuzzscreen-sweep.tsv`). The door is well guarded locally, but by a mechanism that no small automaton captures
(next section).

## 3. Two generic searches (both negative)

**Learned closed language with run counters (`tools/monolist/ectl.cpp`).** A closed-set search in the style of
`tools/c/dfa_ctl.cpp`, but with side automata whose states mean "last k cells, and the number of cells since the
last marker word mod M" (markers `000`/`111` for T25, `00`/`11` otherwise), so that runs of `001` of even length are
expressible. Edges are learned from the run and then every edge the closure asks for is added (a least fixed point,
so sound). On all six machines with (K, k, M, markers) in {(3,6,6,`000,111`), (3,6,2,`00,11`), (3,6,4,`00,11`),
(3,8,8,`000,111`), (3,6,12,`000,111`)}, and for the first T25 machine also K = 4 with k = 8 and 10: the closure
reaches a halt within four rounds. The added edges let spurious tapes in (e.g. `11111`), which then grow.

**Backward k-induction from a side invariant (`tools/monolist/backwin.py`).** Take J = "every k-window right of the
head is one seen in the run" (plus the same on the left). J can only break at the cell next to the head, so the
patterns that break it are a finite start set; the exact predecessor relation run backwards from them, pruning
every pattern that already breaks J (sound by induction on the first failure), proves J if the tree dies. For
1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC:

| invariant | start patterns | tree size per level | stopped |
|---|---|---|---|
| right side only, k = 6 | 79 | 56, 62, 40, 42, 37 at level 5, then x1.25 per level | level 40 (69,274) |
| right side only, k = 8 | 480 | 318, 355, 228, 211, 181, 203, ... then x1.25 per level | level 43 (439,633) |
| right side only, k = 10 | 2,294 | 1,450, ..., 505 at level 7, then x1.28 per level | level 44 (439,283) |
| both sides, k = 8 | 984 | 645, ..., 388 at level 6, then x1.2 per level | level 41 (236,220) |

The tree first shrinks, then grows steadily: the surviving patterns follow a long rightward sweep backwards, and each
backward step over a `001` or `0001` doubles the choices. Folding them needs counts of words (`a^n`), which is again
the cycle map.

## 4. What it would take

For T25: the cycle map (refill, conveyor, left end) as Lean rules on lists of runs (the refill is done:
three rules, `refill_even`, `refill_odd0`, `refill_odd1`, and their composition `refill3`), then an invariant on lists that
includes "every carried entry is even" and the shape of the left end. The conveyor step is now proved
(`conveyor_step`); what remains is the 0-entry case of that step, the left-end extensions, the complementing pass and
the hand-overs (section 2). Proving the side invariant "no `111` ahead of the head" is then a corollary that holds for all three start
states. For T89 and 1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---, the list is not monotone, so an order-based argument
would need a different potential (for 1RB0LA_0LC0RD the sums x + y of the pairs are the candidate).

Reproduce (from `tools/monolist/`):

```sh
gcc -O3 -o chkdoor chkdoor.c && ./chkdoor 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC 1000000000 R C
gcc -O3 -o chk111 chk111.c && ./chk111 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC 1000000000 R D
g++ -O2 -o ectl ectl.cpp && ./ectl 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC 3 6 6 20000000 997 1000000 000,111
gcc -O2 -o rwin rwin.c && ./rwin 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC 30000000 8 100003 12 > rw8.txt
python3 backwin.py 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC 60 rw8.txt lw8.txt 300000   # lw8.txt from lwin.c
gcc -O2 -o t25refills t25refills.c && ./t25refills 1000000000 50000   # refill starts, extensions before each
```
