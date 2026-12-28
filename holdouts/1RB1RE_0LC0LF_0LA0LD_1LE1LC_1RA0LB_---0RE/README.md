# 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE

bbchallenge id 40254, one of the six-state holdouts. **Open; the table is decoded.** Four exact rules on two lists of numbers
describe every step (section "The table as rules on two lists"), and Lean proves that the machine halts exactly when they run out. It probably never
halts. An older view: the machine is a rewriting
system acting on the left end of a word made of blocks `a^n` and `x^n` (a = 10, x = 1000), with a slow counter
`y^K` (y = a^4 0) at the right end. The two basic left-end rules are proved in Lean for all values; the rules for
the deeper levels of the word were only observed; the lists below replace them.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 0LC | 0LF |
| C | 0LA | 0LD |
| D | 1LE | 1LC |
| E | 1RA | 0LB |
| F | --- | 0RE |

## The table as rules on two lists (25 December 2026)

Look at the tape when the head is in state B:

    ... 0 1^r3 0 1^r2 0 1^r1 [B] (10)^k1 0 (10)^k2 0 ...            S = [r1, r2, ...]     V = [k1, k2, ...]

Left of the head stand runs of 1s with one 0 between them, from the head on runs of `10` with one 0 behind each. Runs may be empty, and
behind the end of each list everything is 0, so lists never end. One round does this:

1. **Write.** If k1 > 0, it is used up: the run r1 becomes r1 - 1, and k1 - 1 runs of a single 1 and a run of two 1s are put in front of it.
2. **Read.** The head reads the 0 behind (10)^k1 and goes left over the first run r. What happens depends on r and on the run r' behind it (y is the one after that):

| r | r' | what the head leaves |
|---|---|---|
| even | 0 | y + 1 on the left; 0 and r/2 in front of V |
| even | 1 or more | r + r' + 2 on the left |
| odd | 0 | y + r + 3 on the left |
| odd | 1 | 0 and (r + 1)/2 in front of V, and the pass goes on with the next run |
| odd | **2** | **halt** |
| odd | 3 or more | 2 and r' - 3 on the left; (r + 1)/2 in front of V |

- **Lean, kernel** (`lean/Lists.lean`): `rule_some`, every rule for all lists; `rule_none`: where there is no rule, the machine halts. (Besides the row
  above that is only the case of `10` right of an empty run.) So the rules are exact in both directions: `halts_iff`. `halts_blank_iff`: **this machine
  halts from blank tape exactly when the rules run out from S = [1], V = []**. `halts_sister_iff`: the holdout
  [`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`](../1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA/README.md) has the same table, and halts exactly when they run out from S = [2], V = [].
- **Computed** (`py/lists.py`): 6,995 rules on 300 random tapes agree with the machine cell by cell; 36 of the tapes halt, all as the rules say.
  With big numbers (`run 60`, one minute each) neither run halts in more than 10^9,153 steps here and 10^8,725 for the sister. The longest runs of 1s then have
  more than 4,300 decimal digits, and the first list has only a few large runs. The big-number version is checked against the plain
  rules (`fast 60`), not proved.

**How far a halt is** (computed). In step 1 only runs that are 2 mod 3 are pushed down in both holdouts, apart from the first 16 rules and the
bottom of the list. So what lies deeper in the list is 1 mod 3 (0 mod 3 is possible at the bottom), and no run of two 1s
is ever met. This held in all rounds that were followed.

It is not an invariant of the rules. Of the 1,500 starts S = [s], V = [] with s up to 1,500, 332 get a run that is 2 mod 3 below the first run, and 136 of
these go on to meet it on a pass, for example s = 33. In all 332 the pattern breaks at most four moves after one and the same event, a *contact*: an even run stands directly on
the bottom run 3, with no single 1s left between them. A contact is an exact equality between two numbers. In the run of this holdout the last contact is
at move 382, in that of the sister at move 13, and they did no harm. None of the 1,500 starts halts in 20,000 moves (`starts 1500`). That a halt needs a contact is
seen here, not proved. (It is proved now, with an exact definition of a contact: see "A halt needs a contact, proved".)

**Odds** (heuristic). From move 10^6 on, more than 300,000 levels were pushed in each run, and the number of ones left below the pushed run had at least 2,791 binary digits every
time. The leftovers look like random numbers of the size of the runs, so a contact has a chance of about 2^-2800 per level by now, falling quickly as the
runs grow. That puts the chance of ever halting below 10^-800. A proof would have to exclude contacts, a question
about 3/2-like maps on several numbers of similar size. Closing the rules under local patterns (runs mod 6 or 12, repeat counts by parity, windows
of up to five entries) failed in each version tried.

DeepMind's file on this table (see `OUTSIDE.md`) proves an equivalent rewriting system on small tokens (`segmented_step_sound`), which does not sum
over whole runs. The rules here were found and proved separately. The earlier token view (a = 10, x = 1000) is worked out in
[`F10-clusters`](../F10-clusters/README.md); an x there is a 1 followed by a 0 in V.

## Many rules at once, and a far run in Lean (27 December 2026)

`lean/Leap.lean` keeps the first list in runs of equal entries and the second in runs of entries k or of pairs 0, k, and makes many rules at once. Five moves are enough for both holdouts.
Each is proved for all lists, with a lower bound for the steps of the machine (`move_sound`, kernel only):

| move | what it does |
|---|---|
| `plain` | the first k > 0 is used up in one go; then the head goes left, over a whole run of single 1s in one go |
| `eat` | an even run r with c single 1s behind it, and c pairs 0, 1 on the right: r becomes r + 6c |
| `grow` | an odd run r with nothing behind it, and c pairs 0, 1: r becomes r + 6c |
| `levels` | at the end 4, …, 4, 3 of the second list all levels are pushed and all but the first are taken back |
| `triple` | from S = [4], V = [k, 1, 0, 1, 0, 1, …]: k + 1 is multiplied by 3 and k pairs are used, j times at once (`triples`) |

They are the moves of `py/lists.py`, which were only checked against the plain rules. Now the far run is a theorem:

| | within how many steps there is no halt | |
|---|---|---|
| this machine | 2^68 (more than 10^20) | `blank_kernel`, kernel only |
| | **2^55,380 (more than 10^16,670)** | `blank_native`, `lean/Far.lean`, compiled evaluation |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | 2^68 | `sister_kernel` |
| | **2^55,870 (more than 10^16,818)** | `sister_native` |

These are 10,000 moves by the kernel and ten million by compiled code (`lean/check_far.sh`, about 4 minutes). The Lean bound was 10^7 steps before. The number of digits grows in proportion to the number of moves, about
1.7 digits for 1,000 moves. Whether the rules ever run out is still open.

## A halt needs a contact, proved (27 December 2026)

What the section on the two lists saw in 1,500 starts is now a theorem for all lists (`lean/Contact.lean`, kernel only). Call a run r of the first list *bad to stand on* if

- it is the bottom run and 3 mod 6, or
- it is not the bottom run, and even.

A **contact** is a stage B with k1 ≥ 2 in which the first run is longer than 2 and stands directly on such a run, with no single 1 between them. The first run is then about to be pushed down onto it.

**The pattern** (`Inv`): below the first run every run is 1 mod 3 (the bottom one 0 or 1 mod 3), and no run longer than 1 stands on a bad one; the first run is 2 mod 3, or 1 mod 6 with a 0 at the front of V (and a
few cases when it stands alone).

- `inv_step`: from a stage with the pattern there is always a rule, and the next stage has the pattern too, unless the stage is a contact. The reason is short: subtracting 3 keeps a run 1 mod 3, so it never becomes 2, and
  a run that is 2 mod 3 stays so when it swallows runs that are 1 mod 3.
- `halt_needs_contact`: **if the machine halts from any stage with the pattern, the rules come to a contact first.**
- Both real runs have early contacts (after 28 and 573 rules here, after 38 in the partner) and lose the pattern for a while (it is back after 673 and 55 rules). After ten million moves both have it (`invR`, checked on the lists in runs). So:

| | if it halts from blank tape, a contact comes after |
|---|---|
| this machine | 2^68 steps (`blank_contact_kernel`, kernel); **2^55,380 steps** (`blank_contact_native`, `lean/Far.lean`) |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | 2^68 steps (`sister_contact_kernel`); **2^55,870 steps** (`sister_contact_native`) |

A contact needs all the 1s between two long runs to be used up exactly, an equality of two numbers. From move 10^6 on the leftovers had at least 2,791 binary digits (see "Odds" above). It is needed for a halt but not enough: none of the starts [s] tried (s up to 1,500, not divisible by 3)
halts, although 107 contacts occur among them in 4,000 rules each (103 on the bottom run). So what is open is one question: does either run ever come to a contact again?
`py/contact.py` tests the pattern on random stages and lists the early contacts.

## The pattern alone cannot decide it (27 December 2026)

**Stages with the pattern do halt** (`lean/CanHalt.lean`, kernel only). `pattern_halts`: take

    S = 38, 1^8, 16, 1^4, 3        V = (0, 1)^4, 0, 3, (0, 1)^3, 0, 4, (0, 1)^3, 0, W

with any list W. This stage has the pattern of the last section and the shape met in both runs, and the machine halts from it, for every W. One contact, on the bottom run 3 after 140 rules, is enough; the halt
comes after 463. So no proof can use the pattern alone. It has to say something about the numbers in the two runs. Whether the runs ever come to such a stage is not known. Such stages are rare: 1 of 50,767 random ones with
small numbers halted within 1,500 moves, 3 of 50,083 in another sample (`py/near.py halts 80`).

**The two counts look unrelated** (computed, `py/near.py near 150000`). The usual way to a contact: an even run stands on a single 1s, b pairs 0, 1 come in, then a push. It is a contact exactly if a = b + 1 (and the run below is
bad to stand on). In the first 150,000 moves this was met 13,836 times by this machine and 13,860 times by its partner, after move 1,000 and never with a = b + 1. The difference a - b - 1 takes every remainder mod 2, 4, 5, 8 and 9,
those mod 2, 4, 5 and 8 about equally often. The number of leading binary digits in which a and b agree falls by about half per digit, as for random numbers (at most 14 agreed). So neither a remainder nor a comparison of sizes keeps
a and b + 1 apart; they just get longer. That is the picture behind the odds above, and it makes this a question of the Collatz kind.

## What it does (older view)

Words: `a = 10`, `x = 1000`, `y = a^4 0 = 101010100`. Every time the head stands at the left end in state E,
the tape is

    0^inf E> 0 a^p 0 x^q a^r 0 x^s ... a^t y^K a^3 0 0^inf

a list of blocks, with a counter y^K at the right end (K = 46 at step 4.3·10^8, 51 at 9·10^8; the right side of the
tape grows like the logarithm of time). The head sweeps over the first blocks only; the long blocks, all swept,
make the left side grow like the square root of time. Proved for all values (`lean/Rules.lean`, generated by
`py/gen_rules.py`):

    ra:  0^inf E> 0 a^(p+1) 0 x^(q+1) R   ->  0^inf E> 0 a^(p+4) 0 x^q R      (4p + 26 steps)
    ri:  L a 1 E> 0 a^k 0 x^(q+1) R       ->  L 1 E> 0 a^(k+3) 0 x^q R        (4k + 24 steps)

`ra` turns one x into three a per sweep; `ri` is the same sweep when a stack of a's lies to the left of the head,
which loses one a per sweep. Observed (by simulation, `c/events.c`) on top of these, with first blocks
a^p 0 a^m 0 x^q:

- if m ≤ q: (p, m, q) → (1, 3m + p + 1, q − m)  — the m pairs are moved to a stack and `ri` runs m times;
  examples: (1, 11, 4023) → (1, 35, 4012) → (1, 107, 3977) → (1, 323, 3870) → (1, 971, 3547) → (1, 2915, 2576),
  and (714, 1491, 6138) → (1, 5188, 4647);
- if m > q the next level of the word is rewritten, e.g.
  `E> 0 a 0 a^2915 0 x^2576 a^2088 0 x^1110 y^46` → `E> 0 a^3 0 x^167 a^7732 0 x^487 a^3330 y^47`, and
  `E> 0 a^4611 0 a^9072 0 x^200 y^47` → `E> 0 a^4612 0 0 x^4434 a^600 y^48`: a block x^q next to the counter
  becomes a^(3q) and the counter y^K gains one.

**Halting.** The only halting transition is F reading 0; F is entered only from B reading 1, and B reads a 1 only
after E reads 1 (E1 → 0LB). So the machine halts exactly when the head in state E reads a 1 with `0 1` to its
left. None of the rules above does that.

## For later

The map that was asked for here is found (section "The table as rules on two lists"). What is open is whether the rules ever run out.

## Status

Open. Lean: the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel and in 10,000,000
by `native_decide` (`lean/Blank.lean`); the rules `ra` and `ri` for all values (`lean/Rules.lean`); the exact rules on two lists and the halting condition (`lean/Lists.lean`); no halt within 2^55,380 steps (`lean/Leap.lean`, `lean/Far.lean`). C
(`tools/c/triage.c`): no halt in 1,000,000,000 steps.

## Pages

- [`pages/holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/explainer.html`](../../pages/holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/explainer.html)
- [`pages/holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/proof-status.html`](../../pages/holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/lean/check.sh
PYTHONPATH=tools/py python3 holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/py/gen_rules.py | diff - holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/lean/Rules.lean
python3 holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/py/lists.py check 300    # also: fast 60, run 60, starts 1500
gcc -O2 -o events holdouts/1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/c/events.c && ./events 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE 1000000000 L 1 a=10 x=1000 | grep "E> 0 a"   # y shows as a^4 0
```

## Accelerated run

Trusted computation: `python3 tools/py/bbtools/rleaccel.py 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE 4 171200000` runs 171,200,000 macro steps from blank tape without a halt, more than 1.96·10^281
machine steps (tape: about 6.17·10<sup>140</sup> cells). The simulator codes the tape in runs, crosses a run in one step and jumps cycles whose
one-cycle rule it has first proved symbolically; it is tested cell for cell against direct runs
(`tools/tests/test_rleaccel.py`).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`](../1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E

<!-- end of related machines -->

## A long run by Lean's kernel alone (27 December 2026)

No halt in the first 10^31 steps (`long_run`, `lean/LongKernel.lean`, kernel). `tools/py/ruletable/ruletable.py` finds a table of
2676 rules, each rewriting a stretch of tape around the head (words and runs with open counts), whatever lies beyond it.
One more digit of the counter takes one more rule, a chain of two earlier ones.
The kernel checks every rule against the machine and then runs the table for 7,168 uses of rules from the blank tape
(`tools/lean/TM/RuleTable.lean`). There are longer runs with compiled code (`native_decide`); this one trusts only the kernel.
