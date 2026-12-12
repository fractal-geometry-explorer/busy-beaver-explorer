# What the newest upstream proofs teach (12 December 2026)

This note covers what arrived after the study of busycoq #143 to #149
([`upstream-prs-143-146-dec10.md`](upstream-prs-143-146-dec10.md)):

- busycoq **#152 to #155** (FireflySentinel, opened 11 December, not merged yet): four holdouts never halt, by one method.
- busycoq **#150 and #151** (Alex Havrilla, 10 December, open): two more machines on the #146 engine.
- Five **maintainer rewrites** merged into BB6 between 10 and 11 December: `SOC199.v` (#132 to #135), `PR143_145BEC.v`,
  `PR136Radix.v`, `PR64Counter.v` and `PR144Loop4Mono.v`.
- DeepMind cryptids **#96** (halts-iff map for `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`) and **#101** (the "Mapping the
  BB(6) Frontier" blog and its `bb6_frontier.json`).

All busycoq files named here compile here (Coq 8.20.1, closed under the global context; logs in the project's
`upstream-watch/busycoq-prs/`), except `PR144Loop4Mono.v`, whose last step needs `native_compute`.

## Summary

1. **#152 to #155 is the most useful method for us.** It decides the two G11 twins we had stalled on, plus two G12
   machines. Our "window" notes on `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` had found the same letters and the same
   2047-visit packets. They tried to close a regular (finite-state) abstraction of the word and never closed. The PRs
   instead carry **one integer through the word** and close with a **fixed prefix, a fixed suffix and one linear
   inequality**.
2. **No other open holdout has the same visit rules.** An exact screen of all 602 machine folders finds only the four
   PR machines (tool below). The family is two pairs: one visit engine and two different top levels.
3. **The maintainer's rewrites compress proofs 3x to 30x.** Each one replaces simulation with a small abstraction that
   *cannot look at* the part of the tape it does not need. Our own upstream PRs should be written this way from the start.
4. **#150 and #151 are the #146 engine** with new encodings and constants (about 3,800 of 13,700 lines differ). DeepMind
   calls this family "2nd-Order Stride-k Digit-Stack". One member of it is open here and big:
   `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`, at about 10^2596 accelerated steps. It is the natural next port target.

## 1. busycoq #152 to #155: nested visits, an integer carry, and a linear invariant

| PR | machine | lines |
|---|---|---|
| 152 | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | 865 |
| 153 | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | 1,008 |
| 154 | `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | 1,136 |
| 155 | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | 1,134 |

Each file compiles in under 20 s. They are short because the method has three layers, and each layer is small.

**Layer 1: a visit relation with seven local rules.** `Visit X Y` means: the head starts in state F (state B in #152
and #153) on the first cell of half-tape X, and ends one cell outside it in state B (state C), with X rewritten as Y. Each
rule is proved by `execute` between recursive calls:

```
V(01 X) = 00 X          V(000 X) = 011 X           V(0010 X) = 0110 V(X)
V(1100 X) = 1100 V(V(X))                           V(00110 X) = 01100 V(X)
V(0011100 X) = 0110110 V(X)                        V(1101100 X) = 1100 V(110 V(X))
```

With the letters D = 1100, o = 0110 and i = 0010, a visit is a binary increment on words over {o, i}. The letter D
doubles: it calls the visit twice on the rest of the tape. So the machine is a counter whose digits are nested
counters. In the FireflySentinel files this is `Inductive VisitN`, plus the rules `r1` to `r7`.

**Layer 2: the word map.** A half-tape is represented by a word over {D, o, i}. Each D also stores one pending visit of
the rest of the word. Running V^a over a word is computed by reading the word with one integer counter:

```
carry a D = 2a - 2      carry a o = 2a      carry a i = floor((a-1)/2)
mark  a i = o if a is odd, else i;   mark a _ = D
```

`advance T = paint a0 T ++ bits (lastA a0 T)`, with a0 = 256002 for the G11 twins (the 2047 front visits plus 253,952
counter visits of one epoch) and a = 4 for the G12 pair. The only condition is `safeb`: the counter stays at least 7 at
every cut of the word. A smaller counter would reach a halting context or an unproved rule.

**Layer 3: the invariant.** The first few words (T12 to T16 for the G11 twins, 25 words for the G12 pair) are checked
by `vm_compute`. Every later word satisfies `Inv`:

- a fixed prefix (80 letters for the twins, 1,296 for #153);
- a fixed suffix (32 letters, the binary digits of 8,388,378,848, for the twins; 384 for #153);
- one linear condition. The word is read by a 3-register integer automaton `run (q, p, x)`: D maps to (q, 2p, 2x),
  o to (q, 2p, 2x - 2q), and i to (2q, p, x - 4q). The condition is that p/q is a power of two and 4q ≤ x.

`closure : Inv T -> safeb a0 T /\ Inv (advance T)` is proved by hand in about 75 lines. The lemmas `lower`, `upper` and
`amplify` bound the counter at each cut by the automaton's registers. The suffix contributes three "turns" (odd
counters at an i), and each turn doubles a margin.

**What carries over.**
- *When a regular abstraction of a growing word does not close, try one integer read through the word.* The integer is
  the number of pending operations at each cut. The invariant becomes "the counter stays above a small constant at every
  cut", and that can be implied by an affine functional of the word (a weighted automaton with 3 registers here),
  together with a fixed prefix and suffix. This fits our other stalled "window" or closure attempts on token words,
  such as the jc9 to jc14 abstract-interpretation runs, whose spurious windows came from losing counts.
- *Prove visit rules once, as an inductive relation over half-tapes, not as a step count.* The rules only say "call V
  on the rest". That is why 7 `execute` lemmas cover all the machine contact.
- *Batch the long but finite parts with an evaluator over the same rules* (`ev`, `evRn`, with `strip_ok` for
  soundness), not with a raw simulator.
- Style point for upstream: #154 and #155 are nearly the same file (the same 90-cell front `Fc`, a0 and `bconst`), and
  so are #152 and #153. The maintainer will probably merge each pair into one shared file, as with SOC199. Our own
  PRs for twins should be shared from the start.

**Screen.** [`tools/visit-rules/visit_exact.py`](tools/visit-rules/visit_exact.py) checks the six call-on-X rules,
with these exact letters, for every entry state, exit state and side of every machine folder. Exactly the four PR
machines pass. [`tools/visit-rules/visit_screen.py`](tools/visit-rules/visit_screen.py) is the loose version: any
4-cell "doubling letter" with V(c X) = c V(V(X)) plus an increment rule. It flags 36 machines, mostly with small,
incomplete rule sets. A machine-by-machine check that those visits actually happen in the run from blank tape has not
been done. That check is the follow-up if someone wants to extend the method.

**For our pages.** The four machines move to "decided outside, pending merge" when busycoq merges the PRs. The
upstream-watch thread records that. Our G11 "window" closure job on
`1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` is now superseded.

## 2. The maintainer's rewrites: how proofs get 3x to 30x shorter

| merged file | from | submitted | merged | the key move |
|---|---|---|---|---|
| `PR64Counter.v` | #64 (Dennis Koshta) | 15,177 lines | 480 | the scan is a 3-state transducer `act` over 2 letters; identical relay blocks; delays kept symbolic with `NatMod` |
| `PR143_145BEC.v` | #143 + #145 | 40,539 | 2,040 | a frozen column is summarized by a "fee" and two local laws; the event machine acts only at the exposed end, so wall length and suffixes are arbitrary |
| `SOC199.v` | #132 to #135 | 111,966 | 20,580 | one shared engine with two sweep variants; four tables and theorems at the end |
| `PR136Radix.v` | #136 | 7,840 | 1,323 | no tape oracle or jump certificate; a memoized low-bit walk is reused with any high part until it would overshoot the right counter |
| `PR144Loop4Mono.v` | #144 | 8,287 | 2,377 | a digit pair (u, v) moves to (u-2, v+2) on each crossing; store the insertion time and the earliest deadline, not every shift; raw RLE steps as fallback |

The common lesson, added to `notes/busycoq-upstream-style.md` in the project files: **abstract by what the next step
cannot inspect.** If a proof's macro step reads only the exposed end of a structure, state the lemma for an arbitrary
rest of the structure (`forall lb rb : side`). Then one lemma replaces a computed cycle. If a pattern repeats, prove one
block law (`block_law`, by induction on the block count), not a long concrete run. Keep counts symbolic (`NatMod`,
`Nexpr`) instead of evaluating them.

For #64 the whole halting argument is: 14 inputs make a relay block emit three signals, and each 4 more emit one more
(`block_law`). So a stack of q blocks fed `delay q j = ((3j+11)·4^q - 2)/3` signals emits 3 + j (`emit`). A 30x saving
came from seeing one transducer where the PR had simulated.

## 3. busycoq #150 and #151

| PR | machine | lines | compile here |
|---|---|---|---|
| 150 | `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` | 13,691 | 238 s |
| 151 | `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` | 13,779 | 252 s |

Both reuse the #146 token engine (`VZ0 | VD2 | VP20 k`, a symbolic tower engine, and an `InvM`-style invariant with
small-parameter case runs). Against #146, about 3,800 lines differ: the encodings, the entry runs (523,399 and 631,912
symbolic steps) and the constants. See section 1 of the 143 to 146 note for the engine. DeepMind's frontier data puts
both in the family "2nd-Order Stride-k Digit-Stack". It has six members:

| machine | here | log10 accelerated steps |
|---|---|---|
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` | decided (#150) | 10,094 |
| `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` | decided (#151) | 9,747 |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | open | 2,596 |
| `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` | open | 8.7 |
| `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` | open | 8.2 |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | open | (none given) |

`1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` is the best candidate for a fourth port of the #146 engine. Our
"half-digit" notes on it (project files, `notes/1rb0le-halfdigit/`) already describe stage maps.

## 4. DeepMind #96 and #101

- **#96** reduces `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` to a 13-rule prefix-rewriting system on two binary
  stacks. Grouped into words, it is a **mixed-radix bi-stack**. The left side has binary blocks and ÷3 gates. The right
  side has ×2 gates and shifted balanced-ternary digits. Halting happens when the head meets 010 at a boundary with
  zero capacity. It is a halts-iff map, not a verdict. The transferable idea: when both sides carry a counter, write the
  13 bit-level rules first, then look for fixed-width words that turn them into 7 unconditional "gate laws" (Section 2
  of their README). The same steps would help our two-sided segmented machines.
- **#101** classifies the 497 machines open on 7 December into 15 families. The largest are "Segmented Multi-Region
  Half-Tape" (233), "Bidirectional Multi-Bit Word-Stack Transducer" (90) and "Interleaved Multi-Separator Pair-Stack"
  (46). All four #152 to #155 machines are in the Pair-Stack family. The other 42 Pair-Stack machines fail the exact
  visit screen. Of the 36 loose-screen hits, 9 are Pair-Stack machines (the four PR machines and five others) and 9 are
  in "Mixed-Radix & Base-2 Odometer-Word". Those 10 open machines are the first place to look for variants of the method.

## Follow-ups worth a thread

1. Port the #146/#150 engine to `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`.
2. For the loose visit-screen hits in the Pair-Stack family, check from the blank tape whether the visits really form a
   closed rule system. Where they do, try the integer-carry invariant of section 1.
3. Revisit our stalled closure attempts on token words with an integer-carry invariant in place of the finite
   abstraction.
