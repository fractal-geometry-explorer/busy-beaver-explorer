# BECv1 and IndBEC on the Bell-eats-counter trio (5 December 2026)

The three holdouts below have one table, started in different states (one of them mirrored):

- `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`
- `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`
- `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`

`holdouts/BUSYCOQ_TEMPLATES.md` listed a BECv1 transplant onto the first one as "stopped at the time limit", so not
refuted. This folder reruns it without the limit, one goal at a time, and asks whether busycoq's ternary Bell
variant (`side_3ary_Pos_inc_rule` in `IndBECv1.v`) fits instead. Everything was compiled at busycoq BB6 `69c20cb`
with Coq 8.20.1.

## Result

**BECv1 cannot prove these machines, and it never finishes on them because of how its tactic is written.**
The timeout came from the start goal (`init`, `c0 -->* to_config 0`). The tactic proves it with `steps`, which
runs the machine forward from blank tape until the tape equals `to_config 0`. The machine never reaches that
tape, so with no time limit the run never ends. The rule goals before it are decided in about a second.
`probe.log` lists them for all three machines, with the neighbour's certificate moved over by the state renaming:

| BECv1 hypothesis | outcome |
|---|---|
| HL0, HL1, HL3, HL5, HR1-HR3, HE1-HE3, `k1+1=k0+a` | proved |
| **HL2, HL4** (the binary carry: `d1 <QL' d'` and `d QR'> d1'`) | false |
| **HE0** (start of the digit eating) | false |

So the counter rules break, not the overflow. `findbin.py` shows that no other certificate would help: it
searches every binary counter of the BECv1 shape (HL2, HL3 and HL4 together), with digits of 1 to 6 cells, a
near word `d'` of up to 2 cells, any pair of states and both orientations. It finds **none** for this table.
As a check, the same search finds the binary counter of the proved neighbour
`1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0LA---` (`B C`, digits `0`/`1`).

**The counter is ternary, as the READMEs say, and fits the first four parts of the IndBEC ternary rule.** In the
mirrored machine `1LB0LE_1RC1LD_1RD0RD_0LE0RC_1LA1LF_0LA---`, `find3ary.py` finds 12 versions of the four
digit rules of `side_3ary_Pos_inc_rule` (`d0 -> d1`, `d1 -> d2`, the carry `d2 -> d2'`, `d2' -> d0`). They are
listed in `ternary_digits.txt`. The smallest uses `QL=E`, `QR=D`, `qL=0`, `qR=1`, and the 4-cell digits
`1000`, `1100` and `0100`, with carry word `1110`, all in tape order.

**The rule fails at the top of the counter. The machine's counter wraps around instead of growing.** The rule's
two top-end clauses need top words `d1a` and `d2a` with `d1a -> d2a -> d1a d0`. In other words, the counter
value keeps growing by one. `find3aryov.py` tries every `d1a` up to 7 cells, for each of the 12 digit sets, and
finds none. What the machine does instead (by simulation, with `E D 0 1` as above): a top word `T = 100` takes
the carry and writes one more zero digit. That is, `T d2^k` plus one gives `T d0^(k+1)`. So the counter counts
from 0 to 3^k - 1, then starts again from 0 with one more digit, like an odometer that gains a wheel each time it
rolls over. busycoq's `side_3ary_Pos` counter (`Ternary.of_nat n`) has no such state.

## What a fix would take

1. **A new rule kind in `Inductive.v`.** It would describe a wrapping ternary side `T d^k` with a value below 3^k,
   which is two numbers per side, together with its fold and unfold and the soundness proofs. That is a change to
   busycoq's decider core, not to a certificate.
2. **A closed set past the reset.** Even with that rule, the decider has to cover what happens when the marker
   reaches the end of the sea. There the counter is swept into the sea, and the left part after a reset is
   irregular: `0 a^N 00 a^7 000 a^5 0100100010001001` and many more like it (`a = 10`, first 3·10^8 steps). This
   is the "chaotic digits" that the tracker mentions. The rule in step 1 only describes what happens between
   resets.

So these three stay open. A rerun of the BECv1 template without the limit is a run that never ends, not a proof
still to come.

## Reproduce

```sh
# busycoq BB6 at 69c20cb, Coq 8.20.1 (nix profile install nixpkgs#coqPackages_8_20.coq)
cd busycoq/verify && make && make -f Makefile.coq Individual62.vo && coqc -Q . BusyCoq BECv1.v
python3 mkprobe.py ProbeBEC.v && coqc -Q . BusyCoq ProbeBEC.v | grep -E 'proved|OPEN'    # ~2 s
python3 findbin.py 1LB0LE_1RC1LD_1RD0RD_0LE0RC_1LA1LF_0LA--- 6                          # found 0
python3 find3ary.py 1LB0LE_1RC1LD_1RD0RD_0LE0RC_1LA1LF_0LA--- 6 > t.txt                  # 12
python3 find3aryov.py 1LB0LE_1RC1LD_1RD0RD_0LE0RC_1LA1LF_0LA--- t.txt                    # none
```
