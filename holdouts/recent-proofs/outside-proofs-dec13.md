# What the outside proofs of 13 December 2026 teach

Two files by busycoq's maintainer arrived on the BB6 branch on 13 December, with no pull request:

| commit | file | result | lines | compiled here |
|---|---|---|---|---|
| `38e75fb` | `verify/SOC_Long49b.v` (module `SOC20`) | `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` never halts | 6,593 | 167 s, closed; `coqchk` timed out at 900 s |
| `1db1e73` | `verify/Eqv_Long45.v` | `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` halts iff `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` does | 69 | 7 s, closed, `coqchk` OK |

Logs: the project's `upstream-watch/busycoq-prs/bb6-1db1e73/`. Previous note:
[`outside-proofs-dec12b.md`](outside-proofs-dec12b.md).

## Summary

1. **SOC_Long49b is the Long49 port we named as the best target yesterday.** Our test found that 217 of Long49's 222
   lemmas compile unchanged on this machine and that one extra local behaviour puts a new word on its tapes. The
   maintainer's proof keeps Long49's frame (the same letters, the same `round`, `Num`, `cap`), but the new word needed
   a new kind of digit and a new price system: 6,593 lines, 2.3 times Long49. We had guessed "a few hundred new lines".
   The lesson for estimates: one failing local rule can change the invariant, not only add a case.
2. **The new tool in SOC_Long49b is the gear:** a word family that behaves like a digit of any radix, proved from
   one checked step per phase, and composed into mixed-radix towers by one lemma. It is general and worth reusing.
3. **Eqv_Long45 is a 69-line equivalence.** Both machines run one 12-rule stack machine `f` on (list of numbers,
   right side). The two tapes store the stack with complementary frames. We had only a one-way, conditional Lean link between these two
   (`lean/Link.lean`); the common-model style gives both directions with no condition.
4. **No other open machine runs Eqv_Long45's stack machine** (screen below), and yesterday's Long49 screen found no
   third Long49-type machine. So neither proof decides another holdout directly.

## 1. SOC_Long49b: gears, ports and affine certificates

**Same frame as Long49.** The tape is read right of the hub with the same calls (`run`, `seg`) and letters
(`t = 1010`, digits `d0`/`d1`, relays `a0`/`a1`), the same round `run 1 (bp *> r) r'`, the same binary right end
(`Num`, `cap`, `last3` to `last5`).

**What is new.**
- *A second call type.* Calls entering in state A (`ha`) as well as B. The machine's extra behaviour (a call that
  meets `1100 1` not followed by `010`, which we found yesterday) is a 4-phase box `X` (words `xb0` to `xb3`, e.g.
  `0100010`) whose output calls enter in A, followed by a chain of 2-phase A-digits `e0 = 0010`, `e1 = 0110`.
- *Gears.* `gear u v n b w` says: the words `w 0 .. w (n-1)` are the n phases of a digit; p incoming calls of type u
  move phase i to phase j and send `q*b` calls of type v onward, where `i + p = j + q*n`. `gear_one` proves a gear
  from one checked step per phase (`check_gear` runs `small` on each). `gear_pair` composes a gear of radix n with
  one of radix m into a gear of radix n*m (a two-letter mixed-radix digit). So the box-then-chain word `M m b` is
  proved to be a single digit of radix 4·2^m in three lines (`gM`).
- *Normal tape plus a port.* `Good` summarizes the tape as a list of "normal" letters followed by a port, the place
  where an insertion is still being absorbed. Closure is reduced to a contract at the port (`PortClosure`, `reduce`).
  A small parser with five states (`Parse`, `Stage`) turns each letter's action into a recipe (`Code`) whose budget,
  structure, price and phase are bounded separately (modules `Budget`, `Prices`, `Structure`, `Phase`).
- *Affine certificates.* For small widths the contract is checked by computation. For larger widths the checker
  carries every quantity as an affine form `base + dx·x + dy·y` in the two free inputs and checks inequalities on the
  coefficients, not on sampled values (`Affine`, `Cert`). This is the same idea as Sk1Class1's symbolic linear forms.

**What carries over.**
- Use `gear` and `gear_pair` for any digit-like word, of any radix, and for towers of digits. It replaces one hand
  induction per letter, and it covers mixed radices, which several of our "counter with odd blocks" machines have.
- Two call types in one tape (B-calls and A-calls) are handled by indexing the gear by the call head.
- When a near-port fails in only a few lemmas, check first whether the failing rule creates a new letter with its own
  radix. That predicts how much new invariant is needed.

## 2. Eqv_Long45: one stack machine, complementary frames

The model is

```coq
Inductive Config := call (l:list nat) (r:side) | scan (n:nat) (l:list nat) (r:side)
                  | test (n:nat) (l:list nat) (r:side) | ret (l:list nat) (r:side).
```

and `f` has 12 cases (for example `scan n l (1>>r) => scan (S n) l r`, `ret (S (S n)::l) r => call (O::n::l) r`,
and `test _ _ (1>>_) => None`, the halt). The stack l is on the left of the head: `left false` writes each entry n
as `0 1^(n+1)`, `left true` (the mirrored second machine) as `1 0^(n+1)`. The right side r is the same raw tape for
both. `f_spec` is proved for both machines at once by `destruct b; esx` in every case, and `halts_iff` gives
`halts <-> iter_halts f (call [] 0inf)` for each, so the equivalence is two rewrites.

**What carries over.**
- This is the 20f5933 template in its smallest form. For twins whose tapes differ by a re-encoding of one side,
  write the shared machine on (stack, raw side) and decode it twice. No simulation relation between the machines.
- `f` is also a compact exact model of each machine: a 12-rule recursive stack machine. For our analysis of the
  pair, it replaces the token rules on our pages (the pair stays open: the link says nothing about halting).

**Screen.** [`tools/long45-model/screen45.py`](tools/long45-model/screen45.py) checks, for every machine in the
608 list, both directions, both frame encodings and every assignment of machine states to `call`, `scan`, `test` and
`ret`, whether one-step `f_spec` holds on 60 random configurations (a direct simulation of up to 400 steps per
case). Only the two machines of the pair pass (107 s on 4 cores).

## Follow-ups

1. Re-read our open machines whose pages describe digits with more than two phases or odd-length blocks with the
   `gear` lens: a word family with a one-step phase cycle is a gear, and `gear_pair` gives the tower for free.
2. For our remaining Lean-only twin links (`notes/equivalences-not-in-busycoq.md` in the project files), try writing
   the shared stack machine first, as in Eqv_Long45, before porting the Lean proof.
3. Done 13 December: [`gear-screen-dec13.md`](gear-screen-dec13.md) screens the 608 for gears and doublers (Long49
   architecture) and for complement-invariant tape matches (Eqv_Long45 frames). No new pair and no third Long49
   machine; best new lead `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`.
