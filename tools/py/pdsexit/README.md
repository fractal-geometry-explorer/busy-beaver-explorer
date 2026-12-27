# pdsexit: exit states against a wall, for a whole family of starts

Exact pushdown reachability (post*, Schwoon's saturation) for a machine running next to a wall. The cells between
the wall and the head are kept exactly, as a stack; the cells on the other side are cut to the nearest `K`
(beyond them, anything). The reachable configurations of that pushdown system form a regular set, computed exactly,
so the answer over-approximates every run from every start of the family at once: an exit state that is not listed
is impossible, a listed one may be spurious (try a larger `K`).

Packaged from the eng3 work on `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` (project notes,
`localrun-termination/NOTES-eng3.md`), follow-up 2 of `holdouts/TECHNIQUES.md`.

| file | what it is |
|---|---|
| `pds.py` | the engine: `Machine`, the far side (`Far`: K cells then anything; `FarDFA`: K cells then a DFA state, from a regular expression; `lit=True` for the list semantics of the Zone simulators), `stack_nfa`, `poststar` (with hooks for wall contact and a stack DFA for regular tests on the whole stack), `check_closed` (an independent re-check from the automaton alone) |
| `regex.py` | small regular expressions over cells (`0 1 . | * + ? ( )`): prefixes of a family, stack languages, reversed DFAs |
| `pdsexit.py` | the command line: machine, start family, K in; exit states, halts and a Lean certificate out |
| `lean.py` | the certificate: epsilon-free, merged automaton, checked in Python the way Lean checks it, then written as one Lean file against `tools/lean/TM/PdsExit.lean` (chunked `decide +kernel`) |
| `zone.py` | the Zone simulators of `holdouts/*/lean/Zone.lean`: can `astep` answer `stuck` because the head meets the block in a way no rule covers? |
| `generic.py` | the same post* for any pushdown system given by a rule function, an independent re-check (`check_closed`), and a one-counter front end (`counter_wrap`: a counter kept exactly on the stack, exact steps below `G0`, a uniform step above). Used for the fronts of `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` (`decode/FRONTS-PUSHDOWN.md` there) |

Tests: `tools/tests/test_pdsexit.py` (under a second), `tools/tests/test_pdsexit_generic.py`. Lean: `tools/lean/TM/PdsExit.lean` (library),
`tools/lean/Test/PdsBB4.lean` (a generated example).

## The command line

    python3 pdsexit.py TM --state B --stack 110101010 --far '1(0(0|1)*)?' --K 8 --expect C --allow-halt \
        [--wall R] [--far-then .] [--lean DIR --ns NAME --machine-ns H103424 --import Machine]

* `--stack`: the cells from the head to the wall, head first (a regular expression; finite for `--lean`).
* `--far`: the cells after the head, nearest first, then blank tape (`--far-then 0`) or anything (`--far-then .`).
* `--wall R` mirrors the machine (the Lean certificate is then about `TM.PdsExit.mirror trans`).
* `--expect`: the allowed exit states; the automaton is re-checked independently, and with `--lean` the certificate
  is written. Without `--allow-halt` the certificate also proves that no halt is reachable.

Example: the eng3 result, regenerated (109 states, 405 edges, 1,098 control triples, 22 chunks; the kernel checks it
in 2 min 20 s at about 3.3 GB on a 4-core thread machine):

    $ python3 pdsexit.py 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- --state B --stack 110101010 \
          --far '1(0(0|1)*)?' --K 8 --expect C --allow-halt --lean OUT --ns WallPds --machine-ns H103424
    K=8 transitions=6557 controls=1098 exits=C halt=reachable
    independent check: 3877 checks, 0 failures

At K = 7 the same run lists exits A and C (A is spurious).

## What the Lean certificate proves

`TM.PdsExit.lrun_ok`: for the window simulator `TM.MR.lrun` (`tools/lean/TM/MacroRun.lean`), from any configuration
in the invariant, every answer is allowed: `exL` only into the listed states, `halt` only if allowed. The generated
file adds, per start word, `exits_of_start…` and `not_halt_of_start…`:

    theorem exits_of_start0_0 {fuel acc : Nat} {l r : List Bool} (hs : r.headD false :: l = [...])
        (hd : near 8 r ∈ ds0) {n : Nat} {r' : List Bool} {q' : St}
        (h : MR.lrun trans fuel acc l r .B = some (.exL n r' q')) : q' ∈ ([.C] : List St)

`hd` (the K cells after the head are one of the family's values) is left to the caller; for a far side that may be
anything it is discharged automatically (`List.range (2^K)`). Kernel only (`propext`, `Quot.sound`).

## Zone simulators (`zone.py`)

Each zone is one pushdown run with the block as the wall (the left zone mirrored). A crossing ends the run and
starts one in the other zone, tagged with what the zone left behind holds, so contents stay tied to the crossings
that go with them. The simulator's list semantics are kept (a rule's `u` must lie inside the list; `decode` tests
`a = []` literally), and its stop predicate is applied where it can be decided (a stack pattern by a stack DFA,
the far side certainly empty).

| machine | K | result |
|---|---|---|
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` (`roundMap`, from `ini c T`, every T, every block length) | 8 | **no uncovered meeting reachable**: 124 abstract zone entries; all 68,015 concrete zone entries of every T up to 11 cells are among them. At K = 6 one spurious meeting remains. |
| `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` (`stepMap`) | 8 | not closed: without `decodeJ`/`decodeS` as stops the run continues into the transfer loop, which the zone simulator never runs |

For 176107 there is now a Lean proof: `zonecert.py` turns the zone runs at K = 7 into one invariant on simulator
configurations, and the kernel checks it.

## Lean certificates for zone simulators (`zonecert.py`)

    python3 tools/py/pdsexit/zonecert.py 176107 --K 7 --lean holdouts/<machine>/lean

The invariant `Inv` (`ZoneSafeCore.lean`, next to the machine's `Zone.lean`) cuts a configuration to a *key*:

* the zone,
* the state,
* the block word,
* the K far cells of the head's zone as a base-3 window (2 = beyond the end of the list), plus the state of a far
  DFA reading the rest of that side from its end,
* the same for the other zone.

`Inv` also asks that the stack (the cells from the head to the block) is accepted by one automaton on labels. A
label is the cell, whether it is next to the block, and the state of a stop DFA below it. A finite map from keys
to automaton states completes the certificate.

* `check` is evaluated by the kernel, in chunks.
* `step_ok` (`ZoneSafeStep.lean`, generic) proves that from `Inv`, unless `stopC` holds, `astep` is not `stuck` and
  every next configuration is in `Inv`.
* The machine's own file proves the rest: `stopC` implies `decode`, and the starts are in `Inv`.

`Check` is the same check in Python, written from the Lean definitions. For 176107 at K = 7:

* 546 automaton states, 4,404 keys;
* `ZoneCert.lean` is 18 chunks;
* the whole `lean/check.sh` takes about 1.5 minutes.

The result is `zone_safe : ZoneSafe` and `halts_iff_uncond` in `lean/ZoneSafe.lean`. The axioms are `propext`,
`Classical.choice` and `Quot.sound`.
