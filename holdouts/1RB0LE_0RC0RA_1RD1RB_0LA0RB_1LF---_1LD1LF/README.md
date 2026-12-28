# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF

bbchallenge id 72026, group G08 (two-sided sqrt growth). Whether it halts from blank tape is **open**. Pages:
[`explainer.html`](../../pages/holdouts/1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/explainer.html), [`proof-status.html`](../../pages/holdouts/1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/proof-status.html), both built from
[`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 0RC | 0RA |
| C | 1RD | 1RB |
| D | 0LA | 0RB |
| E | 1LF | --- |
| F | 1LD | 1LF |

## What it does

A bouncer: both ends grow like the square root of the step count, and each side is a sequence of a few kinds of
unit in an order with no visible period.

**Where it can halt.** Only in E reading a 1. E is entered only from `A>1` (0LE), so the machine halts exactly when
`1 A>1` occurs. In the first 10^8 steps E is entered 12,501,222 times, always onto a 0 (`c/haltwatch.c`).

**Right side** (`py/snapshots.py 2e7 R 100`): runs `(01)^k` each followed by a single 0,

    (10)^5 (01)^21 0 (01)^12 0 (01)^12 0 (01)^12 0 (01)^12 0 (01)^12 0 (01)^12 0 (01)^3 0 (01)^12 0 ...

with k = 12 most of the time, 3 or 21 now and then; near the right end (the youngest part) also 9, 15, 18, and the
end is one long growing run, `... (01)^3 0 (01)^126 (10)^16 1 D>0` at step 2·10^7.

**Left side**: units `000 (110100)^k 110 (010011)^j 01` with k in {3, 6}, j in {4, 7}, e.g.

    A>0 0110011010011 000 1101 000 (110100)^3 110 (010011)^4 01 000 (110100)^6 110 (010011)^4 01 ...

## What is proved (Lean)

The generated `lean/Blank.lean` (the halting configurations, no halt in 10^4 steps by the kernel and 10^7 by
`native_decide`); the sweep rule on lists of units (`lean/SweepRule.lean`); that a halt needs the long unit to be used
up (`lean/Closed.lean`); no halt in the first 10^17 steps (`lean/FarBound.lean`, `native_decide`); that
the machine follows the chain of units sweep for sweep (`lean/Chain.lean`); and that it follows the chain of groups
round for round, so that a halt needs the groups to get stuck (`lean/Groups.lean`), and that they get stuck only when
the long unit is used up or an r gets past the last group (`lean/Streams.lean`). See the sections of 24, 27 and
28 December below.

## Computed / observed

- No halt in 10^9 steps (`tools/c/triage.c`).
- The halt-entry counts (`c/haltwatch.c`) and the unit sequences (`py/snapshots.py`).

## Open, and next steps

- Find the rule by which the long run at the right end is cut into runs of 3, 12, 21 (and the matching rule on the
  left). If it is a substitution, the tape is described for all time by a fixed point, and non-halting reduces to
  checking that no unit boundary produces `1 A>1` when the head passes it.
- Once the units are known, prove the single-unit crossings with symtm and the end behaviour as rules.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 11 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 1 two left, 1 left, 0 under the head.


## Sweep rules (24 December 2026)

`TRANSDUCERS.md` (written by `tools/sweep-transducer/report.py`) cuts the run into sweeps and gives each direction
as a finite transducer over crossing sequences; `lean/Transducers.lean` (written by `leangen.py`, checked by
`lean/check.sh`) proves every transition, every path and the block rewrites of every cycle. These are the first
proved sweep rules of this machine. Not done: reading the units `(01)^k 0` and `(110100)^k 110 (010011)^j` as words of these transducers. Most turns (145,000 of 145,400 in 3e7 steps) are inside the tape, so the next step is the list of turn walls in `TRANSDUCERS.md`, not the ends.

## The tape as a list of units (24 December 2026, evening)

`py/trail.py` takes a snapshot each time the head reaches a new cell on the right in state D. Half of these (69
of 137 in 4e6 steps) are exactly `1 (01)^k1 0 (01)^k2 0 ...`, a list of numbers k. Between two such snapshots
2 to 9 new units appear on the left, the last 4 to 44 units change, and the others (110 of 155 at the end) stay:
they are k = 12 (86 times), 3 and 21 (12 times each), in the order `12 12 12 12 21 12 12 12 12 3 ...`. The units
that still change have other sizes (9, 11, 15, 6, 18, 8, 14, 54, ...). Measured, not proved; the rule that makes the
order of 3, 12 and 21 is not decoded.

### The units that still change come in pairs (24 December 2026, night)

Read from the right end, the last unit of every snapshot is 15 and the one before it is a multiple of 3 that
goes down by 3 from one snapshot to the next (57, 54, 51, 48, 45, 42) and is set back up when it takes in the pair
on its left. Left of it the units pair up as (b + 9, b) with b = 3, 6, 9, 12 or as (b, b) with b = 3, 6, 9:
`... 18 9 6 6 18 9 9 9 9 9 15 6 18 9 57 15`. Between two snapshots one or two pairs carry a unit that is 1 short
(`17 6`, `14 3`, `9 8`, `5 3`, `21 11`): a defect that moves left through the pairs and lowers them by 3 as it
passes, `18 9` to `17 6` to `14 3`, `9 9` to `8 6` to `5 3`, after which the pair is gone. The part that stays
is made of the largest sizes, 12 and 21. This is a description of 49 snapshots, not a rule: what sends
a defect, and whether the last unit can run out, is not decoded.

### The rule at the very end, exact on the run (24 December 2026, late)

A snapshot that is a list of units ends `... a b x 15`. From one such snapshot to the next (`py/last_pair.py`,
126 of 126 over 2e7 steps):

- x goes down by 3;
- if b is more than 3, the pair (a, b) becomes (a - 1, b - 3) when a is a multiple of 3 and (a - 3, b - 3)
  otherwise: `18 9`, `17 6`, `14 3`; `9 9`, `8 6`, `5 3`;
- if b is 3, the pair is taken in and x gains a - 3 (a a multiple of 3) or a - 5 (otherwise): `12 3` and `14 3`
  give 9, `21 3` and `23 3` give 18, `3 3` and `5 3` give nothing.

So x is a budget: a pair that arrives as (b, b) costs it b in all, a pair (b + 9, b) changes it by 9 - b, and
`12 3` or `21 3` add 6 or 15. On the run x went from 27 to 135 in 2e7 steps and the last unit was always 15.

Further left the same thing happens more slowly and with more cases: a pair first loses 1 from its second unit
(`9 9` to `9 8`, `18 9` to `18 8`, `21 12` to `21 11`), then becomes the pair 3 lower (`6 6`, `15 6`, `18 9`),
sometimes both in one round; and a pair whose second unit has run out joins the next one, which is where the
pairs (b + 9, b) come from (`12 2` and `9 9` become `18 9`). These are read off 40 snapshots and not checked
by a script. Not decoded: which pairs are hit in a given round (it looks like a counter: the further left, the
less often), and therefore what arrives at the end. Halting is not decided: the question is whether x can run
out, and that depends on the supply of pairs.

### One sweep as a finite rule, and where a halt would come from (24 December 2026, evening)

Take the tape each time the head comes back to the left end, and write it as a list of marks: `|` for a boundary
between two units, `S` and `T` for the places where the next right sweep would stop (A on a 1, D on a 0). The last
mark is the `T` at the right end. The head goes right to the leftmost `S` or `T`, then back. On the way back each
mark moves by 6, 4, 3 or 1 cells, chosen by a small finite automaton that reads only the distance to the next mark mod 6
(tables `NEXT`, `MOVE`, `LEFT` in `py/sweep_rule.py`). Nothing right of the stop changes. This includes the hits
further left: a pair is hit whenever a sweep stops or turns a boundary into an `S` there.

- Run freely from step 20,520 to step 2*10^7, the rule and the machine agree on every mark at all 2,044 arrivals
  (`python3 py/sweep_rule.py 20000000`). Alone it runs 40,000 sweeps and always has a rule; the last long unit is
  then 2,833 long (`--far 40000`).
- It also holds on tapes that are not in the run: 429 of 429 with one unit removed near the left end
  (`py/edited_tapes.py`).
- **The danger.** If a boundary sits 4 cells after an `S`, the next marks are `T S S` followed by a halt when the
  boundary left of the `T` is 1 mod 6 away. Tapes edited to have such a boundary halt in 32 of 33 cases.
- **What it takes.** `py/unit_closure.py` collects all triples of neighbouring marks that sweeps can produce
  (distances above 10 only mod 6). If the last long unit never gets as short as 4, the set closes at 449 triples and
  every case has a rule. Without that assumption it closes at 488 triples and the only case without a rule is the
  boundary 4 cells after an `S`.

So, by this closed set (now replaced by a Lean proof, `lean/Closed.lean`, see below), the machine can halt only after the last long unit has shrunk to
4 or less. That unit is the budget x of the section above: it loses 3 per round and is fed by the units arriving
from the left.

**Not found yet:** a proof that x stays large. What was tried and measured (`py/unit_balance.py`):

- *Short patterns are not enough.* In 60 of 60 random tapes with x near 150 in which every four neighbouring marks
  occur in the run, x is used up and the sweep reaches the dangerous case. With pieces of 11 or 21 marks it is still
  11 of 60. So no argument that looks only at a few neighbouring units can work, and a linear program for
  a weight on triples to quintuples of marks (unit sizes exact up to 9) indeed has no solution. With sizes exact up to
  21 it did not finish.
- *What keeps x up is a long-range order.* In the settled part 3 and 21 strictly alternate, with an even number of 12s
  between them, so the units average 12 (1,142 units of 12, 169 of 3, 169 of 21).
- *x follows a balance.* x plus the sum of (unit - 12) over the units to its left rises by about 1 per visit to the
  right end (25 to 1,123 for x over 1,051 visits). The difference between x and this balance stayed between -33 and 179.

The next step is therefore to prove the alternation of 3 and 21 at the left end, and then to bound the
difference between x and the balance.

### The machine as a chain of units, and what the alternation rests on (24 December 2026, night)

A sweep reaches a boundary only by passing everything right of the stop first, so the sweep rule can be sorted by
unit instead of by sweep. Each unit then reads a stream of letters P, Q, R, T from its right neighbour and sends one
to its left neighbour (`py/unit_chain.py`):

| unit u | P | Q | R | T |
|---|---|---|---|---|
| 0 mod 3 | send Q | send P | send P, u - 1 | - |
| 2 mod 3 | send P R, u - 2 | send R, u + 1 | - | send P, u + w - 2 |

A unit of size 2 that reads P sends P R T and vanishes, together with its right neighbour w, into its left neighbour.
The long unit x loses 3 per round and sends R P. The left end reads P and Q and writes the units 3, 12 and 21.
Checked: 375 of 375 single rounds, and a free run over 375 rounds that ends with all 932 units equal; 1,500 more
rounds then run without a missing case (x = 2,136 at the end, never below 417).

- **Alternation follows from pairing.** Suppose the letters that reach a settled boundary come in pairs PQ or QP. A
  settled unit swaps P and Q, so all settled boundaries then have paired letters. Going through the states of the
  left end with both kinds of pair, a 3 can only be followed (after 12s) by a 21, and a 21 by a 3.
- **The pairing is measured, not proved.** It held at all 63 sampled boundaries that read P/Q letters, followed for
  up to about 3,000 letters (11 more sampled marks were short-lived stop marks that read none). In the runs above the left end never
  met a letter that breaks the alternation.
- **Short letter words are not enough here either.** The words of up to 6 letters that units can produce close, but
  the closed set contains nearly all P/Q words, because it lets a unit vanish at a moment its size does not allow. A
  proof must tie the letters a unit reads to the units that the left end wrote from earlier letters.
- **How x is used up.** An R travels left through the units. At each unit it takes 3 if the next letter is P and
  nothing if it is Q, until a unit of size 3 vanishes and absorbs it. This is what a bound on x has to count; no
  bound is proved.

### Groups of two units: the pairing proved for the chain (24 December 2026, late night)

Left of the long unit, taken from right to left, the units group in twos of sizes (3b, 3b + 9d) with b >= 1, d >= 0.
Write a = PQ, b = QP, r = PR for the letters between groups (`py/unit_groups.py`):

| the group | reads a | reads b | reads r |
|---|---|---|---|
| holds no r | sends a | sends b | sends a, now holds r |
| holds an r | sends b r, size b - 1 | sends r | sends b r, size b - 1 (only next to the long unit) |

When b would reach 0 the group vanishes: it sends b a (or b, and the new r moves on), and its d goes to the group on
its right, or 9d to the long unit. The table follows from the unit table by working through the cases by hand; it
agrees with the unit chain in 375 of 375 rounds and in a free run of 330 rounds.

**Pairing.** The table only ever sends whole letters a, b, r, so P and Q always come in pairs. What has to be shown is
that the grouping itself survives:

1. Between groups the words `bb` and `aaa` never occur, and `rr` only as the source next to the long unit. The set
   of 4-letter words closes under the table at 29 words, with no `bb` and no `aaa` (`words()` in the script).
2. The left end writes one unit per letter: a 12 when the letter changes, a 3 or a 21 in turn when it repeats. With
   no `bb`, repeats are only `aa`, so an even number of 12s lies between two of them. So 3 always falls on the first
   unit of a group and 21 on the second, and every new group is (12,12), (3,12), (12,21) or (3,21): d >= 0.
3. A vanishing group only adds its d to another, so d >= 0 stays true, and the right unit of a group is always the
   first to run out.

So, starting from a tape of this form, letters stay paired and **3 and 21 alternate for ever, as long as no r reaches
the left end** and x does not run out. The start (step 20,520 and the snapshots after it) has this form. This is a proof about the chain,
by hand plus a small closure; the chain itself rests on the sweep rule (since proved in Lean, see below); the step from sweeps to the chain is now proved too (`lean/Chain.lean`, 27 December; see the last section).

**What is left.**

- *No r reaches the left end.* Measured: in 11,250 rounds an r was held at most 24 groups from the right (looked at
  every 25th round), while the number of groups grew to 13,063. Not proved.
- *x does not run out.* Each r removes exactly one group before it disappears, so one group is used up per round
  (1,500 rounds: 1,501 groups gone, one r fewer on the tape). In threes, x loses 1 per round and gains 3d for every d that reaches it. So x grows if the groups
  have d above 1/3 on average and the groups in motion stay few. Measured average: 0.46. In letters, `aa` must make up more than 1/6 of all
  neighbouring letters at the left end; the closed set alone does not give this, since it allows long runs `abab...`.

### An exact count for the supply (24 December 2026, late night)

`py/unit_supply.py` writes down the letters each r reads. Let n be the number of rounds, A and B the letters a and b
read by all r's so far, and E the number of times an r reads `aa`. No r reads `bb`, so A = B + E up to the ends of the
words. Each step of an r writes a fixed number of letters, so the left end has received exactly

    n + B letters a   and   n + A - B letters b        (5,000 rounds: 13,250 and 8,329, both exact)

and the condition "`aa` above 1/6 of all letters" becomes **5B - 7E > 2n** (measured: 3.59 n; `aa` is 0.228 of the letters).
In 5,000 rounds every r read R, then blocks `ba` and `baa`; `aaa` never came. If about every block were `baa`, the
supply would be zero, so what is needed is a bound on how often `baa` comes.

**Local patterns do not give that bound.** A linear program over all steps of the r's, with the balance of every
pattern of c + 1 letters as constraints and c letters of context on each side, still allows no supply at all for
c = 1, 2, 3 and 4 (c = 5 did not finish in the time limit). The program leaves out where the groups of size b = 1 are. (Scratch program,
not kept.)

**The start matters.** With 1,499 groups of d = 0 put on the tape (letters `abab...`), x loses 1 in every round and an r was
held 1,270 groups deep. So neither open point holds for every tape of this form; a proof has to use what the machine
itself writes. In the five starts tried, the newest groups at the left end had d of 0.41 to 0.53 on average.

### Can the incoming tape starve the long unit? (24 December 2026)

Measurements on the chain of groups; nothing in this section is proved except where it says so. Only the group sizes b
steer the letters, so a tape is given by the gaps between its groups of size 1. Because neither `aaa` nor `bb` is written,
these gaps are at least 3. The supply (average d of the groups written) has to stay above 1/3.

- **Some tapes starve it.** If the gaps 7, 4, 6, 3, 4, 3 repeat and the r's enter at the right moment, the chain locks into a
  cycle that writes a supply of 0.324. So "every tape with gaps of at least 3 gives enough" is false. With gaps of at
  most 6 the same search found nothing below 0.34. (`py/unit_hostile.py`, `c/unit_adversary.cpp`)
- **One generation later the effect is gone.** The tape written during that cycle gives 0.464 when it is read in turn, the
  next ones 0.454 and 0.453. In a search from about 20,000 start
  positions, no written tape followed the bad gaps for more than 17 rounds. (Scratch program, not kept.)
- **Two and three generations.** An adversary that chooses the first tape freely (gaps up to 7), but must let the chain write
  the second tape itself, got the supply down to 0.37 at worst; with one more generation in between, to 0.39. These are
  beam searches of up to 700 rounds, not lower bounds.
- **The run itself.** In 20 million rounds the chain has supply 0.4534, never below 0.4408 in a stretch of 2,000 rounds. The
  long unit is at 7,198,334 threes and was never below 12. The deepest r was 56 groups from the long unit, and no r reached the left end.
  (`c/unit_groups_run.c`)
- **Short patterns do not exclude the bad gaps.** The run contains every piece of the bad gap sequence up to 7 gaps
  long, and new pieces keep appearing. It contains none of 10 gaps.
- **Linear programs still fail** with the group sizes put in: one group with up to 12 letters of context, or up to 4
  neighbouring groups with 4 letters, allow no supply at all. (Scratch program, not kept.)

**A formula for the tape.** Let T_i be the letters written by the r's number i, i + 1, ... Then T_i = b s(W_i) a U_i, where
T_(i+1) = W_i U_i, W_i is what r number i reads after its R, and s(a) = ab, s(b) = a (the Fibonacci substitution). It gives the
letters written in 20 of 20 random tapes. Consequence, by hand: s(W) a contains `aa` exactly once for each b in W. Since W has no
`aaa` and no `bb`, the letters of a long rewritten piece are at least 1/5 `aa`, more than the 1/6 that is needed. The supply can only fail
where many letters are never rewritten, that is where many r's in a row die at the first group.

**So the property to prove** is about two generations: a tape that the chain has written from any tape with gaps of
at least 3 gives a supply above 1/3 when it is read. The searches leave a clear margin. A proof must also bound how deep an r goes.

### Cutting the run into stretches, and the first halting odds (24 December 2026)

Still about the chain of groups; measurements, except for the first point, which follows from the rules by hand.

- **Stretches.** A letter is rewritten by the first held r it meets. So a round's own two letters stay as they are
  exactly when no older r is left on the tape. Cut the run at those rounds: apart from one letter at the cut, letters of
  different stretches never mix, and the gain (6 times the number of `aa`, minus the number of letters) is the sum over the stretches.
- **In the run** 3 million rounds fall into 197,783 stretches. A stretch gains 23.6 on average. The plain losses, stretches of one
  round (gain -2), are 74,065, or 2.5% of the rounds. The bad tape above has half of its stretches of that kind and loses 0.5
  per stretch. (`c/unit_stretches.cpp`)
- **No rule for a single stretch.** With group sizes 1 to 4 chosen freely, a stretch of 60 rounds can have a gain of -69.
  So "a long stretch gains" is false for free sizes, and a proof has to use which sizes earlier r's leave behind. (Scratch
  program, not kept.)
- **The gains look like independent steps.** Over blocks of 1 to 50,000 gaps the variance per gap stays between 1.17 and 1.21,
  with mean gain 1.588. No memory is visible at any scale. (`py/unit_walk.py`)
- **Halting odds.** If the steps were random with that mean and variance, a long unit of 7,198,334 threes would ever run out
  with chance about 10^-8,000,000. This is a heuristic: it assumes the chain describes the machine beyond the rounds
  that were compared.

This points to a drift that is real but looks random, with no exact rule found that pays for every loss. No proof was found, and the
two-generation property stays open.

### The sweep rule proved in Lean (24 December 2026)

`lean/SweepRule.lean` proves the sweep rule for the machine itself, for tapes with any number of units of any size
(kernel-checked, standard axioms only). A tape is a list of units (m, u): the text `(10)^u` and an end mark, written
as the next right sweep would leave it. `py/unit_rule.py` is the same rule in Python.

- **The rule in one line.** On the way back every mark is in one of the states P, Q, R, F, and a unit u becomes
  u + g(right mark) - g(left mark), with g = 3 for P and Q, 2 for R, 1 for a P that turns the boundary into an `S`,
  and 0 for F.
- `sweep_ok`: if the rule sends the list `its` to `its'`, the machine goes from a tape that reads `its` to one that
  reads `its'` in finitely many steps, without halting.
- `start_ok`: at step 18,219 the run from blank tape has such a tape (15 units).
- `halt_needs_missing_case`: if the machine halts, then the rule, started there, reaches a list for which it has no
  case. `not_halts_of_invariant`: a property of lists that holds at the start and that every sweep keeps would prove
  that the machine never halts.

How the proof goes: cut the tape two cells after every mark. There the way back always crosses with the same list
of states, and the next right sweep always passes in the same state, so each unit is a tile, and tiles of size u and
u + 3 differ by one turn of a loop.

**Checked against the script.** The rule in Lean and `py/sweep_rule.py` agree after 3,000 sweeps from step 18,219, and the
Python form agrees at each of 9,000 sweeps. On random unit lists they never gave different answers, and the Lean rule
covers every list that the script covers (and more). On 61,894 random lists the machine itself did what the Lean
rule says.

### The chain against the Lean sweep rule (27 December 2026)

`py/chain_vs_rule.py` compares the chain of units (`py/unit_chain.py`) with `py/unit_rule.py`, the sweep rule as
`lean/SweepRule.lean` proves it, run with sweeps that take linear time. Still measured, not proved, but now against
the proved rule and much further than the 375 rounds checked against the machine.

- **On the run.** From the 21st list with only boundaries after step 20,000, a free-running chain and the rule agree
  on every unit at all 12,000 rounds (181,737 sweeps; 27,858 units at the end, long unit x = 13,260):
  `python3 py/chain_vs_rule.py run 12000 2000` (about 18 minutes; `run 3000` takes one).
- **Off the run.** On 200,000 random lists (a long unit, then 3 to 30 units of 3 to 24 that are 0 or 2 mod 3), the
  chain has a case for one round in 27,505. In all 27,505 the rule, run to its next list with only boundaries,
  gives the same units except the two oldest, which the chain does not follow (656 more were too short to compare):
  `python3 py/chain_vs_rule.py random 200000 7`. So the chain looks like a correct local rule wherever it applies,
  not only on the tapes of the run.

Why it should hold in general: the way back of a sweep is a right-to-left transducer over units (each unit reads the
state of the mark on its right, looks at the residue of its left neighbour, and sends a state to the left), and a sweep
never changes anything right of its stop. Each unit therefore sees the letters from its right neighbour in the same
order whichever way the sweeps are cut, which is what the chain uses. Writing this down in Lean would make the chain,
and with it the alternation of 3 and 21, a theorem; what would still be open is that x never runs out.

### A halt needs the long unit to be used up: proved in Lean (24 December 2026)

`lean/Closed.lean`, theorem `halt_needs_short`: if the machine halts from blank tape, then after some number of sweeps
from step 18,219 the tape is *short*: it has only boundaries up to its right end, and either at most two units, or a last
unit before the end one of size 3 or less. This replaces the claim above that rested on `unit_closure.py`, and it no
longer rests on anything measured.

- **The pattern.** Look at any three neighbouring units, with their marks and their sizes (exact up to 3, from 4 on
  only mod 3). In the lists of the run only 836 triples can occur. `sweep_inv`: if a list has this pattern and is not
  short, the rule has a next list, and that has the pattern too.
- **The check.** The way back over a list is a finite automaton that carries the unit it stands on, its left
  neighbour and the last two finished units. A search found the triples and the 4,229 states; Lean's kernel checks that they
  are closed (about 2 minutes).
- **The extra case** (a unit of size 2 next to the first unit) needed no new idea, only more tiles in the rule. The other added tiles are
  for state R, for a `T` with one pair before it, and for a stop at a `T` in the first unit.

**What is left** for this machine is one statement: the long unit never shrinks to 3 or less. It loses 1 per round and
is fed by the units that arrive from the left; see "An exact count for the supply" and "Can the incoming tape
starve the long unit?".

### No halt in the first 9.8·10^10 steps: proved from the sweep rule (Lean, 27 December 2026; now 10^17, see the end)

`lean/SweepRule.lean` now also counts steps: `sweep_steps` says that a sweep takes at least as many steps as the cells
it crosses on its way right through the leading units that end with a boundary (`idist`; the proof threads the exact
count of `right_sweep` through `go_ok`). `lean/SweepBound.lean` runs the rule `k` times from `start` (step 18,219)
and adds these counts (`runB`, `runs_of_runB`). `lean/Bound.lean` evaluates 300,000 sweeps with `native_decide`: the
sum is 98,984,918,465, so

    theorem runs_bound : ∃ c, steps (98 * 10 ^ 9) init = some c

This rests on Lean with the `native_decide` axiom only (no simulator outside Lean), and it is above the trusted
accelerated run of 2.89·10^10 steps. The count is a floor: it leaves out the way back and the cells past the first
unit that is not a boundary. The run takes 161 s with compiled code: `lean/check_long.sh` (it needed one line in
`tools/lean/check_native.sh`, to compile `TM.Tiling` when a module imports it). The Python rule `py/unit_rule.py`
gives the same sum after 10,000 sweeps (110,964,026).

Check: `lean/check.sh` (includes `SweepBound.lean`), `lean/check_long.sh` (about 3 minutes).

### The chain of units, proved sweep for sweep (Lean, 27 December 2026)

`lean/Chain.lean` makes the chain of units a rule of its own and proves that the machine follows it. A state of the
chain (`CS`) is the item at the left end, the units from left to right with the letters each has still to send to
its left neighbour, and the letters waiting at the right end. `cstep` is one step: the leftmost letter in transit
travels left through the units (`wave`) by the table of `py/unit_chain.py`, and a unit that has to send two letters
keeps the second back. `cenc` writes a state as a list of units of the sweep rule.

- **The marks are the letters in transit.** A unit that keeps an R back carries the mark `S`, and its right
  neighbour is 2 longer; the long unit that keeps its P back is `S` and one longer, with the end unit 16 instead of
  14; a merge under way is the pair `S0, w+2` (letters R and T still to come) or a mark `T` on the left neighbour
  (only T to come). The left end is a small automaton with the five sizes 5, 9, 10, 14 and 19.
- **`cstep_ok`**: `sweep (cenc s) = some (cenc s')` whenever `cstep s = some s'`. So one step of the chain is one
  sweep of the proved rule, for chains of any length and units of any size. The proof follows a letter unit by unit;
  the state of the way back says whether the next unit will keep an R back (`P3`) or not (`P6`).
- **`halt_needs_chain_case`**: 18 sweeps after `start` the tape is the chain state `chainStart` (only boundaries,
  nothing in transit; checked by the kernel), so if the machine halts from blank tape, the chain run from
  `chainStart` comes to a state for which it has no rule. Lean's kernel only, no `native_decide`.
- **Where the chain has no rule.** `cstep` leaves out what the run never meets: a unit that is 2 mod 3 reading R, a
  merge next to a unit that has letters of its own, and the like. Run from `chainStart` with compiled code it takes
  300,000 steps without a missing case (46,010 units at the end). `py/chain_step.py` has the same definitions in
  Python: `python3 py/chain_step.py run 3000` compares each step with a sweep of `py/unit_rule.py`, and
  `python3 py/chain_step.py random 100000 1` checks random states (about 30,000 of them have a case, and all agree).

So the chain is no longer a measured description: it is the machine, step for step, as long as it has a case. What
is still not proved is the pairing of letters and the alternation of 3 and 21 (a statement about the chain, proved
by hand above under the assumption that no r reaches the left end), and that the long unit never runs out.

Check: `lean/check.sh` (includes `Chain.lean`).

### The alternation as one finite closure (27 December 2026)

`py/group_streams.py` replaces the hand steps 1 to 3 of "Groups of two units" by one closure that a script computes.
In the chain of groups (`py/unit_groups.py`) a group acts only through its b and whether it holds an r, and b never
grows, so each group is one of finitely many states (b from 1 to 4, holds or not, or gone). d and x are left out;
nothing else is abstracted. For every boundary the script keeps the last 3 letters that crossed it and collects,
letter by letter, the 4-letter words that cross boundaries, the triples (letters into a group, its state, letters out),
and the pairs (letters into the left end, state of the left end). A group may read any letter that keeps its input
among the words found, so the closure covers every input, not only the run's. An input `r r` means that every group to
its right is gone, so the group is now the first.

- Started from rounds 30 to 400 of the run from step 20,520, it closes at **29 words, 118 triples and 8 left-end
  pairs**. No word has `bb` or `aaa`; the units waiting at the left end for a partner are 3 or 12, so every new group
  is (3, 12), (3, 21), (12, 12) or (12, 21); and **no case fails except an r reaching the left end** (no `r r` away from
  the long unit, no group with d < 0). Rounds 400 to 3,000 stay inside the closed set. 12 seconds.
- So in the chain of groups 3 and 21 alternate for ever unless an r reaches the left end.

What this does not cover. (That the chain of groups describes the proved chain of units is proved since, see the next
section.) That no r reaches the left end is open: an r passes one group per letter behind it and dies
at a group with b = 1 when that letter is a; whether that always happens before the left end compares the letters now
with the groups written from the letters thousands of rounds ago, and no closed pattern of neighbouring units or groups
captures that (states stitched from windows of up to 12 units of the run break the left end in 23 to 55% of trials).

### The chain of groups, proved round for round (Lean, 27 December 2026)

`lean/Groups.lean` proves the table of "Groups of two units" for the machine, for any number of groups with any b and d.
A state (`GS`) is the long unit x in threes, the groups (b, d, holds an r) and one of five states of the left end.
`Send` is the table: a letter a, b or r travels left through the groups. `First` is the long unit sending its r, and
`Round` is one round, which needs x > 0 and takes 1 from it.

- **`round_ok`**: a round of the groups is a run of at least one step of the chain of units, from the units that the one
  state stands for to those of the other. By `cstep_ok` each of these steps is a sweep of the machine.
- **`halt_needs_stuck_groups`**: 58 sweeps after step 18,219 the tape is the state `groupStart` (x = 12 and eight
  groups; checked by the kernel). If the machine halts from blank tape, then after some number of rounds from there the groups come to
  a state that has no next round. Kernel only, no `native_decide`.
- **The start matters.** A few rounds earlier an `r` still meets the left end, which `Send` leaves out. From `groupStart` on
  the rule runs freely (20 million rounds in C from step 20,520, 1,000 rounds with the definitions of the Lean file).
- **When there is no next round.** By the definition of `Send`: x is used up, an r reaches the left end, the last group vanishes, or a
  letter arrives that the table leaves out (r at a group that holds one, b twice in a row at the left end).
  `py/group_streams.py` rules out the letters of the last kind by a closure; since 28 December this is in Lean too
  (`lean/Streams.lean`, see the last section). So the question is down to a
  deterministic rule on a list of small numbers: does x run out, or does an r get past all groups?

How the proof goes: a letter between groups is two letters between units, and a unit deals with the first one completely
before the second one comes. So for every letter there is a list of units "in the middle", and `Sends` says that the
first half leads to it and the second half from it, whatever stands to the right. The only thing on the right that
matters is the unit that a vanishing one merges into (`Tl`).

### Is there a score that every generation keeps positive? (27 December 2026)

A search, no proof. It is one way to state the two-generation property as a finite problem.

- **What an r does, in blocks.** Write 0 for `ba` and 1 for `baa`. An r that reads p blocks 0 and q blocks 1 rewrites each 0 to 1 and each
  1 to 10 and adds one 0 where it dies. By the count 5B - 7E > 2n above, its share of the gain is 5p - 2q - 2. So a fresh 0 that is
  rewritten once pays, an r that dies at once costs 2, and one that runs
  very far gains little for the size it takes from the groups.
- **The question.** Give a weight to every word of neighbouring gaps (between groups of size 1). A score H of tapes would
  settle the supply if, up to constants, H(tape written) >= mu H(tape read) + d n and gain(tape written) >= H(tape read) + d n
  for some mu, d > 0 and every tape. `py/gap_score.py` looks for H: a linear program proposes the weights, and a beam search over all
  tapes (`c/gap_beam.cpp`) looks for one that breaks the two lines.
- **Weights on pairs of gaps do not seem to do it.** For mu = 0.4, 0.6 and 0.8 the program ends without a solution after 300 to 800 bad
  pieces of tape; for 0.1 and 0.25 a margin of 0.016 per round was left when the time ran out. In every case scores that a narrow search
  could not break were broken by a wider one, so the margins seen with narrow searches mean nothing. The pieces are 300
  rounds long and their ends are not accounted for, so "no solution" is itself a measurement. Weights on single gaps
  fail at once (mu = 0.8).
- **Triples of gaps** (217 weights, mu = 0.8) are not settled: after about 45 minutes the program still allowed a margin of
  0.013 per round, falling, and each score it proposed was broken.
- Even a score that no search breaks would need a proof for tapes of any depth, since an r can go arbitrarily far.

Check: `lean/check.sh` (includes `Groups.lean`, 5 seconds).

### No halt in the first 10^17 steps: proved from the groups (Lean, 27 December 2026)

`lean/GroupBound.lean` runs the chain of groups fast and counts steps; `lean/FarBound.lean` evaluates 60,100,000 rounds
with `native_decide`. The sum is 100,557,445,671,708,615, so

    theorem runs_far : ∃ c, steps (10 ^ 17) init = some c

- **The count.** The first sweep of a round crosses every group, so a round takes at least twice as many steps as all units left of
  the long one are long (`idist_enc`, `round_steps`). The tape grows by about 28 cells per round, so n rounds give about
  28 n^2 steps. The other sweeps of the round are left out.
- **The speed.** No letter changes a group behind the last one that holds an `r`. So `frun` keeps the groups up to that
  one as a list and the rest as a queue, whose total length it carries along. A round takes 1.7 microseconds and the whole
  run 2 minutes; the queue takes 44 bytes per round, which is what limits the bound. `fsend_ok` and
  `ffirst_ok` prove that these rounds are the rounds of `Groups.lean`.

Check: `lean/check.sh` (includes `GroupBound.lean`), `lean/check_far.sh` (about 3 minutes, 3 GB).

### The groups get stuck only when an r gets past them (Lean, 28 December 2026)

`lean/Streams.lean` puts the closure of `py/group_streams.py` into Lean for the group rule of `lean/Groups.lean`:

    theorem halt_needs_rleft (h : HaltsFromBlank) :
        ∃ s, Rounds startK s ∧ (s.x = 0 ∨ pround s = .error .rleft)

If the machine halts from blank tape, then some number of rounds after `startK` either the long unit is used up, or in
the next round an r gets past the last group that was there when the round began (or that last group vanishes, or the
first group is also the last). The letters that the group table leaves out (an r at a group that already holds one,
`b` twice in a row at the left end) never come. Lean's kernel only, 7 seconds.

- **The ghost histories.** Every boundary between groups gets the last three letters that crossed it. The tables
  (`tW`: 25 four-letter words, `tR`: 111 triples letters in / group / letters out, `tB`: 26 pairs of histories on the
  two sides of a boundary, which differ once a group between them has vanished, `tV`: 5 vanishings, `tE`: 8 states of
  the left end) are closed under every letter (`chkR_ok` to `chkE_ok`, by `decide`). They come from
  `py/stream_tables.py`, which prints them. No word has `bb` or `rr`.
- **The invariant** (`Inv`): the groups and the left end fit the tables for some histories. Every round keeps it, by
  induction on the derivation of `Send` and `First` (`send_inv`, `first_inv`).
- **A round as a function.** `pround` runs a round letter by letter and names its failure. `pfirst_ok`: whenever it
  succeeds, the result is a round of `Groups.lean`. `pfirst_prog`: on a state with the invariant it fails only with
  `rleft`. Groups that the left end writes during a round are kept apart; only `a` and `b` reach them.
- **The start.** `groupStart` has eight groups, and in its second round an r already gets past all of them. So the
  theorem starts at `startK`, 100 rounds later by the proved fast rounds of `GroupBound.lean` (`rounds_startK`,
  127 groups, x = 29 in threes), with histories found by the script (`inv_startK`). From there `pround` runs 3,000
  rounds without a failure.

So a halt now needs one of two things, both about a list of small numbers with no letters left out: the long unit runs
out, or an r gets past all groups. Neither is proved not to happen.

