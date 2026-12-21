# busycoq PRs #110–#112 (Alex Havrilla / DeepMind, opened 23 Nov 2026): compile check and technique notes

Upstream: ccz181078/busycoq. Files copied to `busycoq-prs/110/`, `111/`, `112/`; compile logs in `busycoq-prs/110-112-compile/`.

## Compile check, 24 Nov 2026 (UTC)

The BB6 branch is at 33209bc (unchanged). Coq 8.20.1 from nixpkgs. Each file was compiled on its own against freshly built `Individual62.vo`, with `Print Assumptions` appended. `coqchk` was then run on all four `.vo` files ("Modules were successfully checked").

| PR | machine | claim | coqc | Print Assumptions |
|---|---|---|---|---|
| #110 | `1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF` | never halts | 9 s | Closed under the global context |
| #110 | `1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC` | never halts | 9 s | Closed under the global context |
| #111 | `1RB0RC_1RC1LB_1LD1RA_1LE0LB_---1LF_0LF0LC` | halts (about 1.87e54 steps) | 8 s | Closed under the global context |
| #112 | `1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` | never halts | 2 s | Closed under the global context |

Checks on the statements:
- `tm` is `TM_from_str "<the machine>"` in each file and matches the file name.
- `Locate halts` and `Locate c0` resolve to busycoq's `TM.halts` and `TM.c0`, so nothing is redefined.
- No Axiom, Parameter or Admitted.
- The PRs also name two TNF siblings that `Eqv_v2.v` (already on BB6) makes equivalent: `Module TM1815` for #110 and `Module TM792` for #112. Neither sibling is in our 608 list.

## What each proof does that we had not done

### #112, `1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` (our G08 two-sided bouncer)
Our status: halts only via `B>1 0 1` (Lean). All of these failed: window CTL K ≤ 7, n-gram CPS up to width 15 with every history variant, mod-p tags, run-length windows, and a two-sided SAT DFA with n ≤ 8. Our README said "no regular words in the tape".

Their proof makes three changes:
1. **Re-tokenize the tape.** The left half is read as a word over the two tokens `1` (false) and `1 0` (true) (`encBits`). The right half is a buffer of unary blocks `1^(d+1) 0` (`encBuf`) and is left completely unconstrained.
2. **Use a DFA on aligned pairs of tokens.** A 10-state DFA (`Q10`) reads the left token word two tokens at a time, from the head outward. In raw cells this language is far beyond the DFA sizes we searched.
3. **Replace a closed tape set with assume-guarantee summaries (CPS contracts).** `SafeB P Q` says: from a B turnaround whose left word is in P, if every return with a left word in Q is safe, then this configuration is safe. The 18 contracts pair one DFA state with another, and together they are proved by strong induction on a step budget. In effect this is a summary of how one turnaround rewrites the left word's DFA state, nested like procedure calls. That is a pushdown-style argument, not a single closed regular set, which explains why every flat CTL and n-gram search failed.

### #110, `1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF` and `1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC`
Our status for the first machine: a unary counter of `110` blocks with a "messy right end" (658 tail shapes in 667 returns). We found no closed tape language, no FAR certificate, and no conserved linear quantity. Our `related.py` note says the two runs are different and "settling one does not settle another".

Their proof:
1. **Decouple the counter from the right end.** `eraCfg m r = A> w1^m x wE r`. Each era (`era_step`) asks the right stream for a fixed event word, `EvB EvS EvB^(m/3)`. Here EvB is a sweep that F makes into r and returns from as A, and EvS consumes a 0. So the right end is a separate system driven by a known, deterministic input: era N feeds the gap `g_N = (6+N)/3 + 1`.
2. **View it vertically, not spatially.** The proof does not describe the right tape as a word. It peels the tape one column at a time. A 7-state 1-cell transducer (`St1`) and a 23-state 2-cell transducer (`St2`) turn the gap sequence seen by one column into the gap sequence seen by the columns behind it, which is a shorter sequence.
3. **Bound it with a rational potential.** `AdjGoodFrom` requires `2p ≤ 3g + 3` at each gap, with `p' = p/3 + g` (an exponential moving average of past gaps, factor 1/3). Both transducers preserve this condition (proved with `lra` over Q), and nested strong induction on length and total gap weight closes `main_stream`. The halting cell is reached only if the stream ever presents `wE` badly, which Good rules out.
4. **Same template for both machines.** The second machine reaches `conjCfg (eraCfg 18 (w2 0inf))` after 6,937 steps (the first reaches `eraCfg 6 0inf` after 594) under the state permutation A→C, B→D, C→E, D→F, E→B, F→A. So the runs differ, but both enter the same configuration family, and one proof core covers both. Our related-machines note was right that neither result implies the other, but missed that a single argument handles both.

### #111, `1RB0RC_1RC1LB_1LD1RA_1LE0LB_---1LF_0LF0LC` (halts)
Our status: reduced in Lean to a halt at the left end (E on 0 with blank tape to the left). We simulated to 1e10 steps (no halt) and saw layered periodic blocks growing about 2.8× per epoch (F01-like).

Their proof:
- **A binary-N RLE stack simulator.** It has 7 left token kinds and 5 right token kinds, with counts in `BinNat.N` up to 2^85. The token kinds are motif repeats such as `ML8`, `M2L` to `M4L`, `MR11` and `M2R`. Soundness is proved through a window simulator.
- **44 symbolic rules plus 7 closed-form quadratic countdown eras.** Each era is skipped in O(1) macro steps by induction on the right counter.
- **`Pos.iter stepNext Init0 467147` is evaluated by `vm_compute`** and reaches `Halt` (E0 → ---) after about 1.87e54 raw steps.

This matches our reduction: the halt does come from the left end. What we lacked was an accelerated simulator able to skip whole epochs. Our rsim runs at about 100 s per decade near 1e15.

## Reusable ideas for our open machines
- Re-encode the tape over run tokens (for example {1, 10}) before searching for DFAs or CTL. Search DFAs over aligned token pairs.
- Assume-guarantee or CPS summaries with a step-indexed `Safe k` closed by strong induction. These work where flat closed-language searches fail. Candidates are the chaotic bouncers in G08 and similar groups.
- For "counter plus messy end" machines: factor out the counter as a clock that feeds a known input stream to the messy part. Then analyze that part column by column with transducers and a potential function (exponential moving average) instead of a spatial language. Candidate families: G13 and other "counter with disordered right end" machines.
- For suspected halters with epoch growth: an RLE stack simulator over binary counts plus symbolic era-skip rules. Then a single `vm_compute` run of the macro trajectory serves as the certificate.
