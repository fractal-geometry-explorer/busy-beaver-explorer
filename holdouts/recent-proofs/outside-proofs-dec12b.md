# What the outside proofs of 12 December 2026 (second batch) teach

This note covers what arrived after the study of busycoq #150 to #155
([`upstream-prs-150-155-dec12.md`](upstream-prs-150-155-dec12.md)):

| source | machines | lines | status |
|---|---|---|---|
| busycoq BB6 `b9846f0`, `verify/Long49.v` (maintainer, no PR) | `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` | 2,872 | merged |
| busycoq #156, `verify/M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA.v` (Dennis Koshta, credits GPT-6 Astra) | `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` | 1,171 | open |
| busycoq BB6 `00d1ef0`, `verify/Long56.v` (maintainer's merge of #152 to #155) | the four #152 to #155 machines | 1,223 (was 4,143) | merged |
| busycoq BB6 `2c891f3`, `verify/Sk1Class1_M5_Binary.v` (maintainer's rewrite of #146 to #151) | six machines, TM96 to TM101 | 2,697 (was about 80,000) | merged |
| DeepMind cryptids #105 (Alex Gu, open) | the four #152 to #155 machines, in Lean 4 | 1,088 to 1,549 each | open |

All busycoq files compile here (Coq 8.20.1) except `Sk1Class1_M5_Binary.v`, whose entry checks use
`native_check_eq` and did not finish on the VM fallback within 50 minutes. Logs are in the project's
`upstream-watch/busycoq-prs/`. The Lean files were not compiled here (no Mathlib build in these containers).

## Summary

1. **Long49 is a "price" proof.** It assigns a rational number to every possible right half-tape, by a grammar that
   reads the tape word by word, and shows that one round never raises the price above 32. This replaces the hard part
   of a counter proof (when do carries overflow?) by one inequality per grammar rule.
2. **#156 never proves that a call returns.** It defines what a return *would* look like as an inductive relation, and
   shows that a halting run produces a finite derivation of a "bad" return. Then it shows by infinite descent that every
   bad derivation contains a strictly smaller one. So there is none.
3. **The maintainer's two consolidations** (Long56, Sk1Class1) are 3x and 30x shorter than the PRs, by the same rule as
   before: state the machine contact as a few local hypotheses, and prove everything else once for all machines.
4. **Only one open holdout is close to any of these proofs:** `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`, the Long49
   sibling. With its states renamed, **all but 5 of Long49's lemmas compile unchanged on it.** The 5 that fail are the
   seed, one nested-call rule and three rules at the right end. The sibling has one extra local behaviour (below), so a
   port needs new grammar cases and new price bounds, not just new constants. It is the best port target of the batch.
5. DeepMind's #105 is a Lean 4 translation of the #152 to #155 proofs, one file per machine. It adds no new method.
   When it is merged, those four machines count as decided by DeepMind too.

## 1. Long49: a weighted price on the whole right half-tape

**The machine contact.** Long49 uses busycoq's general *side calls* (`sideRLs` and `segRLs` in `Individual.v`, with
laws in `Longitudinal.v`). `run k x y` means: k calls, each entering half-tape x from the left and returning,
turn x into y. `seg k j u v` means: k calls into the segment u pass j calls on to whatever is right of it, and
leave v behind. One round of the machine is one call on `10 x` (`round`). With

```
t = 1010   d0 = 01010   d1 = 11010   a0 = 01001010   a1 = 11001010
```

the letter t doubles calls (`twice k : seg k (2k) t t`), d is a binary digit (`digit`), and a is a "relay". Each
law is proved for every k by one tactic, `flow`: check a small base case and a fixed point with
`BoundedConfig.segRLs_c_spec` (a bounded run by `vm_compute`), then `segRLs_addmul_v2` gives all k. There are ten
rules, P (insert `10`, then call) and Q (insert `010`, then call) for each kind of letter, for example

```
P0 : run 2 x y -> insP (k/2) y z -> insP (1+k) (d0 *> x) (dig k *> z)
Qb : insP (k/2*2) x y -> insQ (4+k) (a1 *> x) (dig k *> t *> y)
```

The right end of the tape is a binary number with a level structure (`Num i n x`, `cap i`), and only its values 1 to
5 need to be looked at (`bottom`, `below6`).

**The invariant.** `Fit s u h x b a` says the right half-tape x parses in the grammar and has price a. Each letter
changes the price affinely: a t halves it, a digit maps it to `4 + bump i + 2a`, a relay to `21/2 + bump i + a + extra`.
The ends have fixed prices. A height h (number of t's minus number of d's seen so far) and a 4-valued "previous
letter" flag u are carried along. `Good r` means r = t t x with `Fit ... x ... a` and a ≤ 32. The closing theorem is
proved by induction on the parse of the old tape, not on the number of calls: a round's call passes through the
letters one at a time, and at each letter the price lemma (`pass_T`, `pass_D`, `pass_N`, `pass_X`, ...) bounds the
new price from the old one. Prices are rationals (`QArith`, `lra`).

**What carries over.**
- *Price the whole suffix with an affine weight per letter.* This is the same shape as #152 to #155 (a register
  automaton read through the word), but with rational weights and a single bound instead of a fixed suffix. It is the
  natural invariant whenever each letter scales the number of calls passed on by a constant factor (here 2 for t and
  1/2 for d).
- *Prove each letter law by `flow`.* One small run plus `segRLs_addmul_v2` gives the law for every k. We should use
  this instead of writing our own induction for each word law.
- *Induct on the parse, not on time.* The closure proof has one case per grammar rule.

## 2. busycoq #156: halting gives a finite derivation, and descent shows there is none

**The machine contact.** The tape left of the head is a word of run lengths: `lefts [a; b; ...]` is
`1^a 0 1^b 0 ...`. About fifteen short lemmas (`pull`, `put`, `zero_ret`, `even2`, `odd3`, ...) say how the machine
acts on the first few runs.

**The calculus.** Two mutually inductive relations describe a call on a word x: `hit x h k` (the first contact
returns answer h, with k derivation nodes) and `ret x p w k` (the call returns the word w with flag p ∈ {0, 1}). For
example `h_even` says: if the second run b and the flag p of the inner return add up to an even number, the call
returns at once with head 4. Nothing here says a call *does* return.

**The trick.** `finite_returns` shows, by strong induction on the halting time, that if the machine halts from a
configuration then the relevant call has a finite derivation. So `blank_loss` turns "the machine halts" into "some
reachable word has a return with flag 1". Then `core_safe` shows, by strong induction on the number of derivation
nodes, that a flagged return on a word of shape `11 x` (x in a class `core`) always contains a flagged return on a
smaller word of the same shape. So no flagged return exists, and the machine never halts. Shape predicates (`good`,
`regular`, `level`, `suitable`, `paired`, `layer`, `core`) carry what the descent needs.

**What carries over.**
- *Do not prove termination of recursive calls.* Prove "if it halts, then a finite certificate of a bad event exists",
  by induction on the halting time, and then rule out bad events by descent. This removes the hardest part of many of
  our stalled "visit" and "return" proofs, where the recursion depth is not obviously bounded.
- The same reversal appeared in the maintainer's SOC23 rewrite (`agreement` by strong induction on halting time). It is
  now a standard tool.

## 3. Long56 and Sk1Class1: how the maintainer consolidates

**Long56** (#152 to #155). The seven visit rules become hypotheses `r1` to `r7` of a `Section`, with a variable
`Visit` relation and a `round_top` hypothesis. Everything (the word map, the evaluator, the invariant) is proved once
inside the section, and each machine only instantiates the hypotheses. A `certify` tactic derives the fixed prefix,
the suffix and the balance parameters from the computed orbit: "No word is supplied as data". The two pairs differ
only in the initial carry (4 and 256,002).

**Sk1Class1** (#146 to #151, six machines). Three ideas.
- *One checker, two number domains.* A `Record Ops A` (constants, add, multiply by an integer, checked subtract,
  equality) and a `Record Model o v` (the laws that a valuation v respects) let the same replay function run on plain
  integers and on linear forms with symbolic gaps (`lin`). So one computation proves a return for every value of the
  gap lengths.
- *Untrusted proposals.* A search proposes a cut or an exponent book. The proof only checks the proposal ("No
  correctness theorem about finding the best cut ... is necessary").
- *Sparse powers of 3 modulo 45·2^192* replace numbers of tower size, and lemmas are stated with the large terms frozen
  (`freeze; lia`), so the solver sees variables, not towers.

**DeepMind #105** translates the four FireflySentinel proofs to Lean 4 (one file each, with the same layers: visit
rules, word map, integer state (q, p, x), invariant). For us it is a worked example of a busycoq proof carried into
Lean with Mathlib tactics.

## 4. Which open holdouts these apply to

**Long49's letter laws.** [`tools/long49-port/screen49.py`](tools/long49-port/screen49.py) checks five of Long49's
side-call laws (the end words x3 → x4 → x5 → d0 x3, t passing one call as two, and a digit increment) for every open
machine, every entry and exit state and both directions. Results:

| machine | laws | Long49 lemmas that fail with its table (of 222) |
|---|---|---|
| `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` (Long49 itself) | 5/5 | 0 |
| `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` (sibling, B in, D out) | 5/5 | **5**: `init`, `nested`, `add_O3`, `osc_add`, `small_OQ` |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` and six sweeper siblings (mirrored) | 4/5 | 23 (tested on one) |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`, `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | 4/5 | 23 (tested on one) |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` | 4/5 | 23 |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | 4/5 | 23 |

The lemma counts come from compiling `Long49.v` with the machine's table put in (states renamed so the call enters
in B and returns in C, and mirrored where needed), and admitting each lemma that fails until the file compiles
([`tools/long49-port/admit_loop.py`](tools/long49-port/admit_loop.py),
[`xform.py`](tools/long49-port/xform.py)). For the 4/5 machines the core digit and relay laws fail, so they are
not Long49 machines.

**The sibling.** Renamed to `1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---`, it differs from Long49 in two transitions,
B0 and D1. Every interior law holds except `nested`, the two-call rule used by `Qa`. So do `round`, `twice`, all of
`Num` and `cap`, and all the price lemmas that do not touch the right end. The difference is one local behaviour: a call reaching `1100 1`
not followed by `010` turns it into `0100 0` and returns quickly in the sibling, while in Long49 it makes a nested call
that writes `01010 1010`. For example one call on the end word `11001` gives `01000101` in the sibling and
`0101010100101` in Long49. So the sibling's tapes contain a word `1100 0 ...` that Long49's grammar does not have.
A port needs: a new seed, a replacement for `nested` and `Qa`, new end words for the `Osc` family, a grammar case for
the new word, and a price for it that keeps the bound. That is a few hundred lines of new proof inside an otherwise
reusable 2,872-line file. Worth a thread of its own.

**#156's calculus.** The other open machine whose page describes "two binary counters back to back",
`1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`, was tried by putting its table into #156's file: the first 12 machine-contact lemmas
all fail (the run was stopped there), so the calculus does not carry over directly. The method (derivation from halting, descent on derivation
size) is general, but each machine needs its own `hit`/`ret` rules.

**Long56 and Sk1Class1.** The earlier screens still apply: no other open machine has the #152 to #155 visit rules,
and `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` remains the best target for the Sk1/#146 engine, now in the
much shorter `Sk1Class1_M5_Binary.v` form.

## Follow-ups worth a thread

1. Port Long49 to `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`, starting from the 5 failing lemmas listed above. *Done upstream on 13 December: busycoq's `SOC_Long49b.v`, 6,593 lines, far more than our estimate; see [`outside-proofs-dec13.md`](outside-proofs-dec13.md).*
2. Retry our stalled visit/return proofs (the 7 visit-carry machines with letter schemes {11, 1010, 1011} / {00, 01})
   with #156's reversal: derive a finite certificate from a halt, then rule it out by descent, instead of proving
   that calls return. *Tried on 14 December: on these machines the calls are already handled for every word, and the
   open part is an orbit question. On the T20 four, deaths of the round map happen only in the first two rounds from any
   start word tested, which gives a descent-shaped conjecture; see [`descent-156-visit-carry-dec14.md`](descent-156-visit-carry-dec14.md).*
3. Write the Sk1 engine port for `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` against `Sk1Class1_M5_Binary.v`
   rather than #146.
