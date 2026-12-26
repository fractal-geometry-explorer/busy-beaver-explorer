#!/usr/bin/env python3
"""Regroup the undecided holdouts into families that one proof technique could settle together (20 November 2026; routes, board tiers and threads added 9 December 2026).

Writes holdouts/families.json (read by build_pages.py for the index page) and holdouts/FAMILIES.md.

How the families are made:

1. The undecided machines are the ones whose standing on the index is open, cryptid or pr (an outside proof that is
   not compiled here), read with build_pages.standing.
2. Table distance: for every pair of the 608 machines, the fewest transitions that differ between the two tables,
   minimised over the 720 renamings of the states and the mirror image (the start state is ignored, an undefined
   transition counts as a value of its own). Distance 0 is the same table from another start; distance 1 is one
   transition changed. Single-linkage clusters at distance <= 1 are the "table sets".
3. Families are table sets joined by a shared mechanism, read from each machine's own description (status.json
   summary) and the community tracker's class. The rules are in FAMILIES below: a family is a union of table sets
   (given by one member machine) and of machines whose description matches a pattern within a tracker class.
4. Machines left over keep the family of the 13 November plan (F01 to F12, project file plan/families.json), copied
   into OLD_FAMILY below so that the script does not need the project files.

5. Each machine also gets its halting-odds route (status.json `halting_odds.route`, HALTING_ODDS.md), its tier on the
   one-lemma board (one_lemma_away.json) and the project threads working on it (threads_active.json, a dated snapshot
   written by hand; update it before rerunning). The machines decided since the first ranking are read from the
   families.json of commit FIRST_COMMIT with git.

Needs numpy (only this script; the page build does not).
"""
import collections
import json
import os
import re
import sys
from itertools import permutations

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import build_pages as bp  # noqa: E402

ASOF = "9 December 2026"
FIRST = "21 November 2026"
FIRST_COMMIT = "022e2647"  # a commit whose families.json is the ranking of FIRST (520 undecided)

# ---------------------------------------------------------------- table distance


def parse(m):
    out = []
    for blk in m.split("_"):
        for t in (blk[:3], blk[3:]):
            out.append(None if t == "---" else (int(t[0]), t[1], "ABCDEF".index(t[2])))
    return out


def enc(tr):
    return [-1 if t is None else t[0] * 100 + (t[1] == "R") * 10 + t[2] for t in tr]


def relabel(tr, p, mirror):
    new = [None] * 12
    for s in range(6):
        for r in range(2):
            t = tr[2 * s + r]
            if t is not None:
                mv = t[1] if not mirror else ("L" if t[1] == "R" else "R")
                t = (t[0], mv, p[t[2]])
            new[2 * p[s] + r] = t
    return new


def distances(machines):
    perms = list(permutations(range(6)))
    T = [parse(m) for m in machines]
    base = np.array([enc(t) for t in T], dtype=np.int16)
    allr = np.array([[enc(relabel(t, p, mir)) for p in perms for mir in (0, 1)] for t in T], dtype=np.int16)
    D = np.zeros((len(machines), len(machines)), dtype=np.int8)
    for i in range(len(machines)):
        D[i] = (allr != base[i][None, None, :]).sum(axis=2).min(axis=1)
    return D


def table_sets(machines, D, th=1):
    par = list(range(len(machines)))

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for i in range(len(machines)):
        for j in range(i + 1, len(machines)):
            if D[i, j] <= th:
                par[f(i)] = f(j)
    groups = collections.defaultdict(list)
    for i in range(len(machines)):
        groups[f(i)].append(machines[i])
    return {m: min(g) for g in groups.values() for m in g}  # machine -> the set's smallest member, as its name


# ---------------------------------------------------------------- the families

# Each family: id, rank (1 = attack first), name, members (table sets named by one member, and/or description patterns
# within a tracker class), mechanism, technique, why ranked here. Text uses full machine names.
FAMILIES = [
    dict(id="R01", name="Base-5 marker counter on one five-state core (F05)",
         sets=["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---", "1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---"],
         old=["F05"],
         mechanism="Forty machines are one five-state core, `1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB_??---` in frame A, "
                   "differing in D1, F0 and the start; five more use the same core with E1 or F0 changed. The tape is a "
                   "list of 0010-blocks run like a nested base-5 counter; a machine can halt only at an F-event "
                   "(the detour through F) that reads a 1.",
         known="Lean proves the visit law, its closed form and a conservation law for all 40 on each machine's own "
               "table (`Family.lean` in each folder); the exact block-list map ran 37 of them to 10^200 steps, every "
               "F-event reading 0. The same-run step is done: ten twin pairs and six start-twin pairs "
               "(`EQUIVALENCES.md`; `Twin.lean`, `StartTwin.lean`) put 29 of the 40 into 13 classes, so the 40 are "
               "24 questions (a seventh start-twin pair parts at about 2.3·10^335 steps), and a recheck of all 40 block lists at every left-end event to 10^30 steps "
               "(21 November) found no further pair: the twelve start-E machines part from each other and from "
               "the start-A ones by the sixth left-end event.",
         technique="One invariant on the shared core: show that an F-event never reads 1, i.e. that the drift "
                   "b(i+1) - 5·b(i) is never within a few hundred of 0 when block i runs out. Clean visits keep every "
                   "drift fixed, so only the drifts made at merges matter. A proof on the core settles all 40 at once.",
         odds="low: the drifts made at merges behave like differences of unrelated large numbers. To 10^100 steps "
              "the 599 drifts of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- are all even but take every residue "
              "mod 9 and mod 25 (122 of 125 mod 125), and |b(i+1) - 5·b(i)| / b(i) gets as low as 0.015, so "
              "neither a congruence nor a ratio bound is kept. A proof would have to show that a chaotic integer "
              "process misses a thin set, a Collatz-type statement. Heuristically they do not halt: every drift "
              "made after the 30th left-end event is above 8·10^6 in size, against the few hundred a halt needs."),
    dict(id="R02", name="Clock and word: a block grows in doubling time while a word map runs 2^k times",
         pattern=(r"\bclock\b|doubling time|2\^k applications|2<sup>k</sup> applications", "Shift-overflow"),
         mechanism="A block at one end grows by 2, 3 or 4 cells per tick and tick k applies one word map P (one trip "
                   "of the head) 2^k times to the word beside it; halting is possible only when a rebuild of the end "
                   "goes wrong. Six tables.",
         known="The clock lemma (block growth and the 2^k trips, whenever the trips return) is proved in Lean for "
               "every k on six of them, for example `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` and "
               "`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`. DeepMind's file lists three as cryptids. Since 21 Nov: 12 of the 15 run on these six tables, the clock is in "
               "Lean for all 12 and the exact accelerated simulator covers them all (no halt; T20 and T45 members past 10^162 to "
               "10^202 steps). See `R02-clock-word/README.md`.",
         technique="Close the word map alone: find a regular language of words that P maps into itself and that "
                   "never triggers the halting rebuild (a SAT search over automata on the word, much smaller than the "
                   "whole-tape search that failed in `satctl.json`), then combine it with the clock lemma in Lean. "
                   "The same pipeline serves every member; only P changes. (21 Nov: P fails at every phase end, so the word "
                   "map cannot be closed alone; generic words make a phase end halt on four of the six tables, never on "
                   "T88, where an invariant that forgets the word is being searched with `tools/py/satctl_forget.py`.)",
         odds="medium: the remaining question is one finite-state map per machine, not a counter race; the three "
              "DeepMind cryptids are the least likely."),
    dict(id="R03", name="Blocks of 10s split by 01100: one table core with cursors that triple blocks",
         sets=["1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---", "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---"],
         mechanism="Twelve machines one transition apart (tracker class Chaotic Bell Class 3) and three neighbours "
                   "two transitions away: a list of blocks (10)^n separated by 01100 or single 1s, with a cursor or "
                   "reflector that walks through it and triples or moves blocks, on a budget held in the first block.",
         known="Round trips and the moving reflector are proved in Lean for several, for example "
               "`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` and `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`; "
               "`1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` has a halting tape of the same form proved in Lean.",
         technique="Do for this core what `Family.lean` did for F05: one generated Lean library of the shared rules "
                   "proved on every member's table, then an exact block-list map per member run far to hunt for "
                   "halts (the budget rules make a halt plausible).",
         odds="medium: shared rules make the library cheap; whether the runs halt is unknown."),
    dict(id="R04", name="Base-4 counters with countdown timers (Skelet 1-like)",
         pattern=(r"base-4|base 4", "Skelet|Shift|Unknown"),
         sets=["1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE", "1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD",
               "1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC", "1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA"],
         drop=["1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC", "1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB",
               "1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---"],
         mechanism="A base-4 counter whose digits sit between blocks, and blocks that lose 4^i (or 9, 24, 96, ...) "
                   "units per visit like timers; when a timer runs out digits fuse or a level is rebuilt.",
         known="Digit and sweep rules are proved in Lean for several; for `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` "
               "and `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` Lean proves that tapes of the same shape with short "
               "timers halt. `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` halts iff its twin "
               "`1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` halts from state B (Lean). "
               "`1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA` was decided by busycoq PR 64 (halts; compiled here 21 November).",
         technique="Halt hunting with exact odometer jumps (the PR 83 / PR 89 method: b^k ticks in one operation, "
                   "then an exact executor to the halt). In the week of 13 November this kind of family (F06) gave half of all decisions, "
                   "all of them halting.",
         odds="medium-high for halts: short-timer tapes halt, so a run that reaches one is a proof."),
    dict(id="R05", name="Cellular-automaton sweeps: running parity and Sierpinski triangles",
         sets=["1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF", "1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD"],
         extra=["1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"],
         mechanism="Each sweep rewrites the tape like one step of a one-dimensional cellular automaton. In "
                   "`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` and its slower twin "
                   "`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` a leftward sweep replaces a binary word by its running "
                   "parity, so the space-time diagram is Pascal's triangle mod 2; "
                   "`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` runs rule 102 (XOR); the others draw Sierpinski-like "
                   "triangles on blocks of 1s.",
         known="Lean proves for `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` (and, renamed, "
               "`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`) that one bounce maps the zone to the next row of "
               "Pascal's triangle mod 2 for every zone word, solves the rows by Lucas' theorem, and that a right "
               "turn at a frozen block of odd length halts whatever the zone; so halting depends on the parities of "
               "the frozen blocks, not on the zone's digits. At every right turn of the four runs on that table "
               "(10^10 steps for the first, 10^9 for the others) the tape right of the head is a word in the 2-cell "
               "letters 11, 01, which rules that out (observed, not proved). Two pairs run through the same tapes "
               "(observed); for the XOR machine the bulk-merge trigger is known and was last seen at 4.07·10^6 steps "
               "in a 10^11 run.",
         technique="For the parity machines, prove in Lean that sweep n writes row n of Pascal's triangle mod 2 in "
                   "4-cell letters. Lucas' theorem then gives every cell in closed form, and the halting condition "
                   "becomes a statement about binary digits that may be provable outright. The same template "
                   "(sweep = one CA step, then a closed form of the CA) is the route for the rest.",
         odds="medium for the parity pair, low for the others; untried, and a closed form is rare among holdouts."),
    dict(id="R06", name="Neighbours of DeepMind's PR 93 tables (the T3 and T4 engine)",
         sets=["1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF"],
         mechanism="Eleven open machines within one transition of the PR 93 tables, whose five decided members all "
                   "halt (PR 93, PR 100, PR 102, and our 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- and "
                   "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE). Behaviour varies: chaotic bells over runs 1^(6k+1), "
                   "sweeping transducers, counters with long digits.",
         known="`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` runs 10^1336 steps without a halt on the PR 93 engine, "
               "with a Coq skeleton that compiles and waits only for the engine to stop.",
         technique="Retarget the PR 93 run-length engine (each rule proved sound) to every member and run it to the "
                   "halt. It can prove halting only; a member that does not halt needs a different argument.",
         odds="medium: five of sixteen in this neighbourhood halted this way, but the remaining runs are already long."),
    dict(id="R07", name="Up/down counters and two binary counters with rebuilds",
         sets=["1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---",
               "1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE", "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC",
               "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB", "1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC---",
               "1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---"],
         mechanism="One counter counts up while another counts down; when the down counter is empty a rebuild eats low "
                   "digits of the other and refills it. A halt needs one exact rebuild (for example a walk that "
                   "crosses the whole counter).",
         known="Ticks are proved in Lean for every size; the rebuilds are known in closed form (checked, not proved) "
               "and iterated past 10^150,000,000 steps. Two former members were decided by outside non-halting proofs compiled here on 21 November: busycoq PR 57 "
               "(`1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC---`) and PR 58 "
               "(`1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC`); their wall invariants are the model for the rest.",
         technique="Prove the closed rebuild recursions in Lean and extend the PR 57/58 wall "
                   "invariant to the case where a rebuild reads only part of the counter (that is where it failed "
                   "for the three siblings).",
         odds="medium: the rebuilds are already explicit maps; the last step is a number-theoretic inequality."),
    dict(id="R08", name="Reservoir counters: a chaotic zone eats a reservoir behind a growing block",
         sets=["1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA", "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC",
               "1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA", "1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB",
               "1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB",
               "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD"],
         mechanism="A block of words grows at one end; behind it a zone of about a hundred cells is rewritten like a "
                   "counter and slowly eats a reservoir; the far end is touched at rare events, and only those can halt.",
         known="Lean proves the halting pattern for the four 111110-machines; a model of their leftmost zone "
               "reproduces every real arrival at the left end. For `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` the "
               "reservoir is decoded as independent mod-4 counters and Lean proves a halt can only happen beyond the "
               "far end.",
         technique="Prove the leftmost-zone reduction in Lean (the 16 November plan's item 3), then model two zones "
                   "with the block between them. Could settle the four 111110-machines either way, and the same tools "
                   "apply to the five reservoir eaters.",
         odds="medium for the four, low for the rest (their next events are 2^1100 sweeps away or more)."),
    dict(id="R09", name="Word map phi with a counter: one table, a race between word and collisions",
         sets=["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---"],
         mechanism="Six machines are one table with A1, F0 or the start changed (plus a separator counter one "
                   "transition away, `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`): a binary counter applies a word "
                   "map phi twice per step, and anomalies and collision cascades rewrite the word.",
         known="Each of the six has its own complete macro map in Lean (`lean/Full.lean`, `lean/XMap.lean`) and a proof "
               "that it never halts if that map never fails, plus a race invariant that leaves one Collatz-like "
               "coincidence. `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` and `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` "
               "share one map (`halts_iff_pair`); the other four maps differ on most collisions and their orbits share no"
               " configuration (`recent-proofs/r09-one-map-dec14.md`, 14 December 2026), so they are four more separate "
               "questions.",
         technique="Look for an invariant of each map that excludes its exceptional configuration (`ONE_LEMMA_AWAY.md`). A "
                   "failure found by running a map would be a halting proof for that machine (both machines of the F03 pair).",
         odds="medium-low: the race looks Collatz-like, but the reduction already exists."),
    dict(id="R10", name="Visit laws on streams (busycoq PR 59 family)",
         sets=["1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---", "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---",
               "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---", "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---",
               "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LA---"],
         mechanism="Two binary counters off one engine, read as a rewriting system on streams; the first four rules "
                   "are those of the PR 59 machines.",
         known="Busycoq PR 59 claims halting for `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---`, "
               "`1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---` and `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---`, and "
               "PR 55 non-halting for `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LA---`; all four compiled here on 21 November, so they are decided. The three "
               "open members rewrite 1011 differently and run past round 200,000 (visit law in Lean).",
         technique="For the three open members, continue the accelerated "
                   "visit-law run: our two halting proofs from 13 November came from this law.",
         odds="low to medium."),
    dict(id="R11", name="Nested ternary counters (draining odometers)",
         pattern=(r"ternary|base-3 countdown", "Skelet"),
         mechanism="Segments of 111-blocks (or digits between blocks) drained by 3^j per event; segments run out one "
                   "after another and the counter settles into a new regime.",
         known="Every rule of `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` and `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` "
               "is proved in Lean; `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` passes round 33,199,619 without a "
               "halt, its next event about 2.7·10^12 rounds out.",
         technique="Exact macro simulators to the first top-level overflow (halt hunting), as for R04.",
         odds="medium for halts."),
    dict(id="R12", name="Two-word sweepers: base-3 and binary counters side by side",
         sets=["1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---", "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---",
               "1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA", "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---",
               "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---"],
         mechanism="A base-3 counter and binary counters fed by one engine; overflows shift the layout and pile junk "
                   "into an undecoded middle.",
         known="The counters are proved in Lean for every size; DeepMind's file classes most of them as cryptids.",
         technique="Decode the middle first; no multi-machine proof is in sight.",
         odds="low."),
    dict(id="R13", name="Shifted-run quartet (F09)",
         sets=["1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---"],
         mechanism="Four tables one transition apart whose runs are one shifted run (observed to 2·10^12 steps): an "
                   "exact ternary counter whose digits are pairs of long alternating runs read mod 4.",
         known="The increment and the shuttle are proved in Lean for `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`; "
               "`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` has its own folder (`bb6-1RB1RF_1LC0LB`).",
         technique="A transfer theory for the shifted run would settle the four at once.",
         odds="medium-low."),
    dict(id="R14", name="Block lists rewritten like a cellular automaton (blocks of 4k+3 ones)",
         sets=["1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE"],
         mechanism="Bouncers whose tape is a list of numbers written as blocks of 4k+3 ones (or a dense and a sparse "
                   "form), rewritten chaotically on every round trip.",
         known="Halting patterns only.",
         technique="None yet; park unless R05 finds a usable closed form.",
         odds="low."),
]

COLLATZ = dict(
    id="R15", name="Collatz-like maps and cryptids (parked)",
    mechanism="The run is (provably, for many) the orbit of an explicit Collatz-like map: 3/2 and 4/3 growth with a "
              "parity- or residue-driven counter (Antihydra-like), doubling maps modulo a growing number, Euclid-like "
              "two-counter games, halving cascades.",
    known="Lean proves `halts_iff` for an explicit map for many of them (the index's 'proved map' column); DeepMind's "
          "file has a map or a cryptid label for most.",
    technique="No proof technique applies: these are open number-theory questions. Only halting can be decided, by "
              "running the proved maps far with big integers when the map is 'probviously halting'.",
    odds="very low for non-halting; occasional halts.")

PENDING = dict(
    id="R00", name="Outside proofs awaiting compilation (busycoq PRs 43 to 68: all done)",
    technique="Compiled on 21 and 22 November 2026 (`tools/coq/busycoq/prs-43-68`): every machine proof in PRs 43 to 68 "
              "compiles, including PR 60's 836 native_compute jobs, and all 34 machines moved to decided.")

# One line per family for the ranking table.
SHORT = {
    "R01": "one drift invariant on the shared core (same-run step done: 40 machines, 24 questions)",
    "R02": "automaton invariant for the word map P alone, plus the clock lemma in Lean",
    "R03": "shared Lean library for the core, then exact block-list runs to hunt halts",
    "R04": "halt hunting with exact odometer jumps (PR 83 / 89 method)",
    "R05": "prove each sweep is one CA step; closed form by Lucas' theorem for the parity pair",
    "R06": "retarget the PR 93 engine and run to the halt (halting only)",
    "R07": "prove the closed rebuild maps; extend the PR 57/58 wall invariant",
    "R08": "Lean leftmost-zone reduction, then a two-zone model",
    "R09": "invariant of each machine's map (five separate questions)",
    "R10": "accelerated visit-law runs (PRs 55 and 59 compiled: four decided)",
    "R11": "exact macro simulators to the first top-level overflow",
    "R12": "decode the middle first",
    "R13": "transfer theory for the shifted run",
    "R14": "none yet",
}

# The 13 November families (F01 to F12) for every machine that was open then; from the project file plan/families.json.
OLD_FAMILY_NAMES = {
    "F01": "Periodic blocks driven by a bounded engine", "F02": "Clock-and-word and two-counter shift-overflow counters",
    "F03": "Binary counters with markers, epochs and resets", "F04": "Collatz-like bells with a tail, prefix or stack",
    "F05": "Nested block counter with a shared core table", "F06": "Other block-list countdown counters (Skelet 1-like)",
    "F07": "Chaotic bells over block lists", "F08": "Counter beside a chaotic edge or wall",
    "F09": "Bouncers over lists of counters", "F10": "Block-splitting 'mess' machines",
    "F11": "Defect gases, particle seas and cellular-automaton zones", "F12": "Cryptids and 'probviously' halting machines",
}


TIERS = {"lemma": "lemma", "pair": "pair", "orbit": "orbit", "nearly": "nearly"}
ROUTES = ["verify", "hunt", "neither", "model", "proof", "decode"]
THREADS_ASOF = [""]


def halting_routes(rows):
    """machine -> the `route` of its status.json halting_odds (HALTING_ODDS.md)."""
    out = {}
    for m, e in rows.items():
        p = os.path.join(os.path.dirname(HERE), e["f"], "status.json")
        if os.path.exists(p):
            with open(p) as f:
                h = json.load(f).get("halting_odds") or {}
            if h.get("route"):
                out[m] = h["route"]
    return out


def board_tiers():
    """machine -> its tier on the one-lemma board (ONE_LEMMA_AWAY.md); the first tier listed wins."""
    with open(os.path.join(HERE, "one_lemma_away.json")) as f:
        d = json.load(f)
    order = list(d["tiers"])
    out = {}
    for e in sorted(d["entries"], key=lambda e: order.index(e["tier"])):
        for m in e["machines"]:
            out.setdefault(m, e["tier"])
    return out


def active_threads(und, tset, routes):
    """machine -> titles of the project threads working on it (snapshot in threads_active.json)."""
    p = os.path.join(HERE, "threads_active.json")
    if not os.path.exists(p):
        return {}
    with open(p) as f:
        d = json.load(f)
    THREADS_ASOF[0] = d["asof"]
    groups = {}
    with open(os.path.join(HERE, "groups.json")) as f:
        for g in json.load(f):
            groups[g["group"]] = set(g["machines"])
    out = collections.defaultdict(list)
    for t in d["threads"]:
        ms = {m for m in t.get("machines", []) if m in und}
        if "prefix" in t:
            ms |= {m for m in und if m.startswith(t["prefix"])}
        if t.get("table_set"):
            ms |= {m for m in und if tset[m] in {tset[x] for x in ms}}
        if "groups" in t:
            ms |= {m for g in t["groups"] for m in groups[g] if m in und and routes.get(m) == t.get("route", routes.get(m))}
        for m in ms:
            out[m].append(t["title"])
    return out


def left_since_first(und, rows):
    """Machines undecided in the first ranking (families.json at FIRST, from git) that are decided now."""
    import subprocess
    try:
        old = json.loads(subprocess.run(["git", "show", FIRST_COMMIT + ":holdouts/families.json"], cwd=HERE,
                                        capture_output=True, text=True, check=True).stdout)
    except Exception:
        return []
    out = []
    for m, fam in sorted(old["machine"].items()):
        if m not in und:
            out.append({"m": m, "family": fam, "st": rows[m]["st"] if m in rows else "gone",
                        "folder": rows[m]["f"] if m in rows else ""})
    return out


def load_old():
    p = os.path.join(HERE, "families_13nov.json")
    with open(p) as f:
        return json.load(f)


def main():
    with open(os.path.join(HERE, "triage.json")) as f:
        triage = json.load(f)
    with open(os.path.join(HERE, "known.json")) as f:
        known = {k: v for k, v in json.load(f).items() if not k.startswith("_")}
    spec_by = {s["machine"]: s for _, s in bp.specs()}
    rows = {r["m"]: r for r in bp.index_rows(triage, known, spec_by)}
    machines = sorted(rows)
    und = [m for m in machines if rows[m]["st"] in ("open", "cryptid", "pr")]
    old = load_old()
    D = distances(machines)
    tset = table_sets(machines, D)
    idx = {m: i for i, m in enumerate(machines)}
    desc = {m: (rows[m]["sum"] or "") + " " + (rows[m]["g"] or "") for m in machines}

    assigned = {}
    for fam in FAMILIES:
        mem = set()
        for s in fam.get("sets", []):
            mem |= {m for m in und if tset[m] == tset[s]}
        if "pattern" in fam:
            pat, cls = fam["pattern"]
            mem |= {m for m in und if re.search(pat, desc[m], re.I) and re.search(cls, rows[m]["tc"])}
        for o in fam.get("old", []):
            mem |= {m for m in und if old.get(m) == o}
        assert all(m in und for m in fam.get("extra", [])), fam["id"]
        mem |= set(fam.get("extra", []))
        mem -= set(fam.get("drop", []))
        for m in sorted(mem):
            if m in assigned:
                raise SystemExit(f"{m} in {assigned[m]} and {fam['id']}")
            assigned[m] = fam["id"]
    for m in und:
        if m in assigned:
            continue
        e = rows[m]
        if old.get(m) in ("F12", "F04") or e["st"] == "cryptid" or e["cr"] or (e["dm"] and e["dm"]["k"] in ("cryptid", "map")):
            assigned[m] = COLLATZ["id"]
        elif e["st"] == "pr":
            assigned[m] = PENDING["id"]
        else:
            assigned[m] = old[m]  # residual: the 13 November family

    pending = sorted(m for m in und if rows[m]["st"] == "pr")
    by = collections.defaultdict(list)
    for m, f in assigned.items():
        by[f].append(m)

    route = halting_routes(rows)
    tier = board_tiers()
    thr = active_threads(und, tset, route)
    sizes = collections.Counter(tset[m] for m in machines)
    label = {s: f"T{i}" for i, s in enumerate(sorted(sizes, key=lambda s: (-sizes[s], s)), 1)}

    def mrow(m):
        e = rows[m]
        return {"m": m, "id": e["id"], "st": e["st"], "tc": e["tc"], "old": old.get(m, ""), "set": label[tset[m]],
                "set_size": sizes[tset[m]], "folder": e["f"],
                "pr": [p[0] for p in e["pr"]], "map": bool(e["mp"]), "dm": e["dm"]["k"] if e["dm"] else "",
                "route": route.get(m, ""), "tier": tier.get(m, ""), "threads": thr.get(m, [])}

    fams_out = []
    for rank, fam in enumerate(FAMILIES, 1):
        fams_out.append({k: fam[k] for k in ("id", "name", "mechanism", "known", "technique", "odds")} |
                        {"rank": rank, "short": SHORT[fam["id"]], "machines": [mrow(m) for m in sorted(by[fam["id"]])]})
    fams_out.append({k: COLLATZ[k] for k in ("id", "name", "mechanism", "known", "technique", "odds")} |
                    {"rank": None, "short": "halt hunts on proved maps only",
                     "machines": [mrow(m) for m in sorted(by[COLLATZ["id"]])]})
    elsewhere = collections.Counter(assigned[m] for m in pending if assigned[m] != PENDING["id"])
    short = (f"compile and record; listed here are the {len(by[PENDING['id']])} with no other family, the other "
             f"{sum(elsewhere.values())} pending machines sit in " + ", ".join(sorted(elsewhere)))
    fams_out.append({"id": PENDING["id"], "name": PENDING["name"], "mechanism": "Various; no other family.",
                     "known": "", "technique": PENDING["technique"], "odds": "high", "rank": 0, "short": short,
                     "machines": [mrow(m) for m in sorted(by[PENDING["id"]])]})
    residual = {f: {"id": f, "name": OLD_FAMILY_NAMES[f] + " (rest)", "machines": [mrow(m) for m in sorted(by[f])]}
                for f in sorted(OLD_FAMILY_NAMES) if by.get(f)}

    out = {
        "_source": "holdouts/regroup.py, " + ASOF + ". Families of the undecided holdouts (standing open, cryptid or "
                   "pr on the index) that one proof technique could settle together; ranked R01 first. 'set' is the "
                   "table set (single-linkage at table distance <= 1 up to renaming and mirror; T1 is the largest, "
                   "and table_sets names each by its smallest member); 'old' is the 13 November family; 'pending' are the machines whose only proof is an "
                   "uncompiled outside pull request.",
        "asof": ASOF,
        "undecided": len(und),
        "families": fams_out,
        "residual": list(residual.values()),
        "pending": pending,
        "threads_asof": THREADS_ASOF[0],
        "left_since_first": left_since_first(und, rows),
        "machine": {m: assigned[m] for m in sorted(assigned)},
        "table_sets": {label[s]: {"size": n, "named_by": s} for s, n in sorted(sizes.items(), key=lambda x: label[x[0]]) if n > 1},
        "distance_pairs": {str(d): int(c) for d, c in zip(*np.unique(D[np.triu_indices(len(machines), 1)],
                                                                     return_counts=True))},
    }
    with open(os.path.join(HERE, "families.json"), "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
        f.write("\n")
    write_md(out, rows)
    print(len(und), "undecided;", {f["id"]: len(f["machines"]) for f in fams_out},
          {r["id"]: len(r["machines"]) for r in residual.values()})


STAND = {"open": "open", "cryptid": "cryptid", "pr": "awaiting review", "here": "decided here (Lean)",
         "computed": "decided by a trusted computation", "outside": "decided by a compiled outside proof",
         "merged": "decided upstream", "gone": "not on the index"}
ROUTE_WORD = {"verify": "verify", "hunt": "hunt", "neither": "neither", "model": "model", "proof": "proof",
              "decode": "decode", "": "none"}
TIER_WORD = {"lemma": "lemma", "pair": "pair", "orbit": "orbit", "nearly": "nearly"}


def counts(ms, key, order):
    c = collections.Counter(m[key] for m in ms if m[key])
    return " · ".join(f"{k} {c[k]}" for k in order if c[k]) or "-"


def threads_of(ms):
    c = collections.Counter(t for m in ms for t in m["threads"])
    return sorted(c, key=lambda t: (-c[t], t))


def thread_cell(ms):
    ts = threads_of(ms)
    n = sum(1 for m in ms if m["threads"])
    return f"{len(ts)} on {n}" if ts else "none"


def write_md(out, rows):
    L = []
    w = L.append
    fams = out["families"]
    allm = [m for f in fams for m in f["machines"]] + [m for r in out["residual"] for m in r["machines"]]
    w("# Families of the undecided holdouts (" + ASOF + ")")
    w("")
    w(f"Of the 608 holdouts, **{out['undecided']}** are undecided here: open, cryptid, or covered only by an outside "
      f"proof that has not been compiled here ({len(out['pending'])} machines). The first version of this ranking "
      f"({FIRST}) had 520; the {len(out['left_since_first'])} decided since are listed "
      "[at the end](#decided-since-21-november-2026). This note regroups the undecided machines into families where one "
      "proof technique could settle several at once, and ranks the families. The machine-readable version is "
      "[`families.json`](families.json), written with this note by [`regroup.py`](regroup.py); the "
      "[holdout map](../pages/holdouts/index.html) can filter by family.")
    w("")
    w("Each family now also shows three things read from today's files:")
    w("")
    w("- **Routes**: the `route` of each machine's halting odds in `status.json` ([HALTING_ODDS.md](HALTING_ODDS.md)): "
      "`verify` (certify a halt found), `hunt` (a halt hunt pays), `neither` (probably halts, out of reach), "
      "`proof` (a proof is the only route), `model` (work out the random model) and `decode` (decode the run first).")
    w("- **Board**: the machine's tier on the [one-lemma board](ONE_LEMMA_AWAY.md): `lemma` (one structural lemma "
      "decides it), `pair` (one condition merges two questions), `orbit` (a proved halts-iff for a Collatz-like "
      "orbit) and `nearly` (one named piece missing). Machines not on the board have no reduction to one condition.")
    w(f"- **Threads**: the project threads working on the family's machines at {out['threads_asof']} "
      "([`threads_active.json`](threads_active.json), a snapshot), as \"threads on machines\".")
    w("")
    w("## How the families were made")
    w("")
    w("- **Table distance.** For every pair of the 608 machines, `regroup.py` counts the transitions that differ "
      "between the two tables, minimised over the 720 renamings of the states and the mirror image. Distance 0 is the "
      "same table started elsewhere (" + str(out["distance_pairs"].get("0", 0)) + " pairs), distance 1 one changed "
      "transition (" + str(out["distance_pairs"].get("1", 0)) + " pairs). Joining machines at distance 1 or less "
      "gives the *table sets*. Machines in one table set share most of their macro rules, so a Lean library written "
      "for one usually proves on the others (as `Family.lean` did for all 40 of F05).")
    w("- **Mechanism.** Table sets with the same mechanism, read from each machine's own description and the "
      "community tracker's class, were joined into one family, and machines with the same mechanism on unrelated "
      "tables were added by a pattern on their descriptions (the rules are in `regroup.py`).")
    w("- **Ranking.** By the number of machines one argument would settle, weighed by how likely the argument is to "
      "work, judged from what is already proved. These are judgements, not results. The ranks and the mechanism, "
      "technique and odds text are those of " + FIRST + "; the counts, routes, board tiers and threads are of " + ASOF
      + ". Each machine's README has its current state.")
    w("- Machines that fit none of the families keep their 13 November family (listed at the end), and Collatz-like "
      "machines and cryptids form one parked family.")
    w("")
    w("## Ranking")
    w("")
    w("| rank | family | machines | routes | board | threads | technique | odds |")
    w("|---|---|---|---|---|---|---|---|")
    for f in fams:
        if f["id"] in ("R00", "R15"):
            continue
        ms = f["machines"]
        w(f"| {f['rank']} | **[{f['id']}](#{anchor(f)})** {f['name']} | {len(ms)} | {counts(ms, 'route', ROUTES)} | "
          f"{counts(ms, 'tier', TIERS)} | {thread_cell(ms)} | {SHORT[f['id']]} | "
          f"{f['odds'].split(':')[0].split(';')[0].split(' (')[0].rstrip('.')} |")
    c = [f for f in fams if f["id"] == "R15"][0]
    w(f"| parked | **[{c['id']}](#{anchor(c)})** {c['name']} | {len(c['machines'])} | "
      f"{counts(c['machines'], 'route', ROUTES)} | {counts(c['machines'], 'tier', TIERS)} | "
      f"{thread_cell(c['machines'])} | halt hunts on proved maps only | very low |")
    for r in out["residual"]:
        ms = r["machines"]
        w(f"| - | **[{r['id']}](#{anchor(r)})** {r['name']} | {len(ms)} | {counts(ms, 'route', ROUTES)} | "
          f"{counts(ms, 'tier', TIERS)} | {thread_cell(ms)} | no shared technique found | |")
    pend = [f for f in fams if f["id"] == "R00"][0]
    w("")
    w(f"R00, the outside proofs awaiting compilation, is empty: {pend['technique']}")
    w("")
    tot = collections.Counter(m["route"] or "" for m in allm)
    tt = collections.Counter(m["tier"] for m in allm if m["tier"])
    w(f"In all: routes {' · '.join(f'{k} {tot[k]}' for k in ROUTES if tot[k])}"
      + (f" · none {tot['']}" if tot[""] else "") + f"; on the board {sum(tt.values())} "
      f"({' · '.join(f'{k} {tt[k]}' for k in TIERS if tt[k])}); {sum(1 for m in allm if m['threads'])} machines "
      f"have a thread.")
    w("")
    w("## Recommended next attacks")
    w("")
    nothr = [f for f in fams if f["id"] != "R00" and f["machines"] and not threads_of(f["machines"])]
    fam_of = {m["m"]: f["id"] for f in fams for m in f["machines"]} | {m["m"]: r["id"] for r in out["residual"]
                                                                     for m in r["machines"]}
    cheap = sorted((m for m in allm if not m["threads"] and (m["tier"] in ("lemma", "pair") or
                                                              m["route"] in ("verify", "hunt"))),
                   key=lambda m: (fam_of[m["m"]], m["m"]))
    hunts = [m for m in allm if m["route"] in ("verify", "hunt")]
    lem = [m for m in allm if m["tier"] == "lemma"]
    cf = collections.Counter(fam_of[m["m"]] for m in cheap)
    w("Read from the columns above (" + ASOF + "); these point at gaps, they are not results.")
    w("")
    w("- **Families with no thread:** " + (", ".join(f"{f['id']} ({len(f['machines'])} machines)" for f in nothr)
      or "none") + ".")
    w(f"- **Cheap machines with no thread:** {len(cheap)} machines are on the `lemma` or `pair` tier of the board or "
      f"on route `verify` or `hunt` and have no thread ("
      + ", ".join(f"{k} {cf[k]}" for k in sorted(cf)) + "); they are listed in the next section.")
    w(f"- **Halt hunts:** {len(hunts)} machines are on route `verify` or `hunt`; "
      f"{sum(1 for m in hunts if m['threads'])} of them have a thread.")
    w(f"- **Structural lemmas:** {len(lem)} machines are on the `lemma` tier; "
      f"{sum(1 for m in lem if m['threads'])} of them have a thread.")
    w(f"- **Decode first:** {sum(1 for m in allm if m['route'] == 'decode')} machines have no random model yet "
      f"(route `decode`), {sum(1 for m in allm if m['route'] == 'decode' and m['threads'])} of them with a thread; "
      "the residual F families hold most of them.")
    w("")
    w("## Cheap machines with no thread")
    w("")
    w("On the `lemma` or `pair` tier of the board, or on route `verify` or `hunt`, and no thread working on them at "
      + out["threads_asof"] + ".")
    w("")
    if cheap:
        w("| machine | family | route | board |")
        w("|---|---|---|---|")
        for m in cheap:
            w(f"| [`{m['m']}`]({link(m)}/README.md) | {fam_of[m['m']]} | {m['route'] or '-'} | {m['tier'] or '-'} |")
    else:
        w("None.")
    w("")
    w("## The families")
    for f in fams:
        if f["id"] == "R00":
            continue
        w("")
        w(f"### {f['id']}. {f['name']} ({len(f['machines'])} machines)")
        w("")
        w(f"**Mechanism.** {f['mechanism']}")
        w("")
        if f["known"]:
            w(f"**Known ({FIRST}).** {f['known']}")
            w("")
        w(f"**Technique.** {f['technique']}")
        w("")
        w(f"**Odds.** {f['odds']}")
        w("")
        family_now(w, f["machines"])
        w(table(f["machines"]))
    w("")
    w("## The rest, by their 13 November family")
    w("")
    w("No technique shared by several of these is in sight; they are listed so that every undecided machine has a "
      "place.")
    for r in out["residual"]:
        w("")
        w(f"### {r['id']} {r['name']} ({len(r['machines'])} machines)")
        w("")
        family_now(w, r["machines"])
        w(table(r["machines"]))
    w("")
    w(f"## Decided since {FIRST}")
    w("")
    w(f"Machines undecided in the {FIRST} ranking that are decided now, by the family they were in.")
    w("")
    w("| machine | family then | standing now |")
    w("|---|---|---|")
    for m in sorted(out["left_since_first"], key=lambda x: (x["family"], x["m"])):
        lk = f"[`{m['m']}`]({link(m)}/README.md)" if m["folder"] else f"`{m['m']}`"
        w(f"| {lk} | {m['family']} | {STAND.get(m['st'], m['st'])} |")
    w("")
    with open(os.path.join(HERE, "FAMILIES.md"), "w") as f:
        f.write("\n".join(L))


def anchor(f):
    t = (f"{f['id']}. {f['name']} ({len(f['machines'])} machines)" if f["id"].startswith("R") else
         f"{f['id']} {f['name']} ({len(f['machines'])} machines)").lower()
    return re.sub(r"[^a-z0-9 _-]", "", t).replace(" ", "-")


def family_now(w, ms):
    w(f"**Now ({ASOF}).** Routes: {counts(ms, 'route', ROUTES)}. Board: {counts(ms, 'tier', TIERS)}. Threads: "
      + ("; ".join(threads_of(ms)) if threads_of(ms) else "none") + ".")
    w("")


def link(m):
    return m["folder"][len("holdouts/"):] if m["folder"].startswith("holdouts/") else "../" + m["folder"]


def table(ms):
    L = ["| machine | standing | community class | table set | 13 Nov family | route | board | notes |",
         "|---|---|---|---|---|---|---|---|"]
    for m in sorted(ms, key=lambda x: (int(x["set"][1:]), x["m"])):
        notes = []
        if m["pr"]:
            notes.append("busycoq PR " + ", ".join(map(str, m["pr"])))
        if m["map"]:
            notes.append("halts-iff map in Lean")
        if m["dm"]:
            notes.append("DeepMind: " + m["dm"])
        if m["threads"]:
            notes.append("thread: " + ", ".join(m["threads"]))
        same = f"{m['set']} ({m['set_size']})" if m["set_size"] > 1 else "-"
        L.append(f"| [`{m['m']}`]({link(m)}/README.md) | {STAND[m['st']]} | {m['tc']} | {same} | {m['old'] or '-'} | "
                 f"{m['route'] or '-'} | {m['tier'] or '-'} | {'; '.join(notes)} |")
    return "\n".join(L)


if __name__ == "__main__":
    main()
