# Plan: a machine-checked certificate of the halt (started 23 December 2026)

**Done, 23 December 2026:** `theorem halts : HaltsFromBlank` was accepted by Lean (`data/cert_final.log`); all 16
segment theorems and the last stretch evaluated (`data/cert_segments.txt`). The README section "The halt as a Lean
theorem" is the summary; this file keeps the design and the layers as built.

Goal: a Lean theorem `HaltsFromBlank` for 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF whose only non-kernel step is
`native_decide` on a Lean program (level "native"), replacing the two trusted C++ computations of the README.
By `lean/HaltCert.lean` (`halts_of_list_run`) it is enough to evaluate, inside Lean,
(1) `arun 245194932 start = some S` and (2) `Halts trans (cfg S)`.

## Why not run `c/pv.cpp`'s method in Lean

It needs about 7.6·10^13 word operations in one process. `native_decide` cannot checkpoint, and a chunk here lasts
at most 2 hours. So the Lean evaluator needs a closed form for many sweeps, like `c/jump.cpp`, and the run must be
cut into segments whose boundary states are Lean literals (big `Nat`s made by an elaborator with `mkRawNatLit`,
about 23 MB each; one module per segment, each under 90 minutes).

## The evaluator (no Lucas theorem needed)

State: the far list as `il U ++ window` (far end first; `il` puts `a` at every even position), `U` held as one big
`Nat`; window, near part and frozen word as lists (the frozen word packed in a `Nat` at segment boundaries).

- **Layer 1, done (`lean/FarFirst.lean`, kernel):** `sx_reverse` (the swept input read far end first is the causal
  map `qs`), `rswL_append`, `bulk_sweep` (over `il U` the sweep never stops and maps `U` by `qs`), `split_sweep`.
- **Layer 2 (idea):** streams `Nat → Bool` as power series over GF(2). `D f = f + y f`. One sweep: `D (Q c f) = y f + c`.
  After sweeps `c_0 .. c_{J-1}`: `D^J R_J = y^J f + C_J`, `C_{j+1} = y C_j + c_j (1+y)^j`. For `J = 2^t`,
  `D^J g = g + y^J g` (Frobenius), and `D^J` is injective on prefixes. So Lean computes a candidate `Y` for
  `R_J mod y^(m+J)` by doubling shifts (not proved) and *checks* `Y xor (Y <<< J) = (u <<< J) xor C_J` (proved to
  pin `Y`). The parities the window needs are read off afterwards: `parity_m(R_j) = c_j xor R_(j+1)[m]`, and
  `R_j[i] = R_(j+1)[i+1] xor R_(j+1)[i]` unrolls the `J` bits of `Y` above `m` back to every `R_(j+1)[m]`.
  As in `c/pv.cpp`, the window is run first with hinted parities (a `Nat` literal, one bit per list step) and
  every hint is then checked; by induction over the sweeps the block is exactly `J` sweeps of `astep`.
- **Layer 2, done (`lean/Series.lean`, `lean/Bits.lean`, kernel):** `bulk_block`: for `2^t` sweeps with constants
  `cs`, a candidate `Y` with `(Y xor Y<<J) mod 2^(m+J) = ((u<<J) xor CsN cs) mod 2^(m+J)` is the bulk after the
  sweeps (`rnL cs (bitsL m u) = bitsL m Y`) and `parsL cs (bitsL m u) = backA J (Y >>> m) []`.
- **Layer 3a, done (`lean/Trunc.lean`, `lean/Block.lean`, kernel):** no window machine is needed. The left sweep
  starts at the near end, so `astep` on the full state is `astep` itself on the state without the bulk, the prefix
  bit XORed with the bulk parity (`coreP_B`, `coreO_B`, `astep_B`); a tail `S` of the frozen word that the sweep does
  not reach is carried along (`astep_S`). `wrun kz n ns st hl` runs at most `n` list steps / `ns` bulk sweeps on the
  truncated state, taking the parity of the whole far list at each sweep from the hint list `hl` (one bit per list
  step, the format of `c/jump.cpp`'s HINT file), and stops early instead of failing. `wrun_sound`: if
  `parsL cs U = pws` then `arun cnt (addS S (addB (il U).reverse st)) = some (addS S (addB (il (rnL cs U)).reverse sf))`.
- **Layer 3b, done (`lean/Pack.lean`, `lean/Retile.lean`, `lean/Seg.lean`, kernel):** packed state
  `PS = (st, m, u, k, sN)`, `absP ps = addS (bitsL k sN) (addB (il (bitsL m u)).reverse st)`.
  * `bulk_blockG` / `bulkN`: any number `J` of sweeps in one check. Since `(1+y)^(2^T) = 1` modulo `y^M` for
    `2^T >= M`, the candidate is `A (1+y)^(2^T - J)` (a product over the binary digits of the exponent, untrusted)
    and the check is `(1+y)^J Y = (u << J) xor C` modulo `y^(m+J)` (`DpN`, proved to pin `Y`, `agree_of_Dn`).
  * Two-level bulk (`PS3`): a far part `(m0, u0)` whose sweeps are put off (`pc`, with the parities `pp` claimed
    for them) and a middle part `(m1, u1)` kept current. `block3` runs `wrun` on the window and takes only the
    middle part through the sweeps; `flush3` takes the far part through all sweeps put off and compares the
    parities (`Good`). For this a second hint stream gives, per list step, the parity of the letters beyond the far
    cut (`c/pv.cpp`, HINT2). `sched3`: every `per` list steps flush and put the far cut `D` pairs from the near end.
    Wrong hints can only make a check fail.
  * Retile operations with `absP ps' = absP ps` (`toBulk`, `fromBulk`, `refillS`, `stashS`, `farToMid`, `midToFar`).
  * `segRun P N H H2 ps`: exactly `N` list steps, then the canonical packing. `segRun_sound`: the result is the
    list state after `N` steps of `arun`, up to the normal form of crossing states (`nfA`: `c/jump.cpp` stores the
    far part without leading `a`s; the tape is the same, `cfg_nf`).
  * `lean/Chain.lean`: `Reach` (a run up to the normal form), `Reach.trans`, `halts_of_chain`.
  * Segment theorems `segRun par N H_A H2_A B_A = some B_B` with literal boundary states (big `Nat`s read from files
    by the elaborator `nat_file%` of `lean/CertLit.lean`), proved by `native_decide` on precompiled code
    (`cert/gen.py`, `cert/job.sh`). 16 segments: 15 of 15,728,640 list steps and the last one to 245,194,932.
- **Native code (tested):** `lean -c X.c X.lean`, `leanc -shared -O3 -DLEAN_EXPORTING -o libcert.so *.c` for every
  module in the import chain, then `lean --load-dynlib=libcert.so Seg.lean`. `native_decide` then runs the
  precompiled code: 10,000 list steps from the start take 1.2 s instead of 8.1 s interpreted. Measured cost is
  about 0.025 microseconds per window letter per step natively; a big-number operation on 10^8 bits is a few ms.
  Estimate about 10 hours of Lean native code in all, in 2-hour segments.
- **Layer 4, done (`lean/Tail.lean`, kernel; the evaluation native):** the last 6,630,055,723 machine steps. The
  blocked even bounce leaves the machine in A on the lone 1 with a word behind it. From there each pass is: A turns
  on the 1, the left sweep from C over the whole word, the left end, the right sweep back (`passG`, from the sweep
  lemmas of the list program), then a few steps among the cells right of the turning point (`loc`, a plain simulator
  on a finite list of cells, `loc_sound`). On the packed tape the bulk goes through a pass by one `bulkN` check
  (`passN`). `tailRun` repeats this until `loc` meets D reading 1: nine passes after the blocked bounce.
  `tail_halts : firstRun ps = true -> Halts trans (cfg (absP ps))`. The evaluation takes 8 s.
- **Final theorem (`cert/gen.py ... final`, `cert/final.sh`):** `Final.lean` chains the 16 `reach_A` theorems and
  applies `halts_of_chain` with `tail_halts`: `theorem halts : HaltsFromBlank`.
- **Run:** four `longrun` jobs (`cert/job.sh J`, segments `J` mod 4). Each segment: second hints with `c/pv.cpp`
  (which also compares the end state with the `c/jump.cpp` checkpoint), packed boundary states (`cert/canon.py`),
  the Lean theorem. Results (`S<A>.olean`, `S<A>.log` with the sha256 of the module texts and hint files) in the
  jobs' checkpoint folders.

## Cost and risk

Layers 2 and 3 are the bulk of the proof work (estimated 2,000 to 3,000 lines without Mathlib, several days).
Risks: Lean's memory for lists of 10^8 letters (the frozen word must stay packed), the speed of big-`Nat` shifts,
and layer 4. If layer 4 stalls, the certificate can still be stated as "the machine reaches `cfg S`" (native) plus
the trusted last stretch.
