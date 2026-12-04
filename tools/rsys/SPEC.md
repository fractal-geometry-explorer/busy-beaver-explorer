# rsys: a shared JSON format for reduced systems (draft 0.1, 4 December 2026)

Every thread that decodes a holdout ends up with a *reduced system*: a rule `T` on configurations made of a mode,
a few natural-number counters and a few stacks of numbers (DeepMind's `C(a, L, R)`, our Lean event maps, era maps,
Collatz-like maps, level maps). Until now each one lived in its own script. `rsys` is one JSON format for all of
them, with one runner (`tools/rsys/rsys.py`) and screens that work on any file in the format:

| command | what it does |
|---|---|
| `check FILE` | schema and expression check; lists halt doors and modes without rules |
| `run FILE [-n N]` | runs `T` from `init` with exact big integers; stops at a halt, at a configuration no rule matches (a *gap* in the model), or after N rules; sums `steps` |
| `validate FILE [-n N]` | runs `T` and the Turing machine side by side through the `tape` encoding: after each rule the machine, run for exactly the rule's `steps`, must show the encoded tape (or, without `steps`, must reach it within a budget) |
| `cycles FILE` | N1 screen: finds translated cycles `C(k) -> C(k + d)` in the orbit and proves them for all k by running the rule sequence on counts that are linear in k |
| `absint FILE [-T 12 -m 12 -k 2]` | N3 / N2-lite screen: sound abstract interpretation (counts exact below T, else known mod m; each stack is its top k abstract elements plus the *set* of abstract values below). If no abstract state reaches a halt door, the halt is unreachable (trusted, a certificate is written) |
| `canon FILE` | canonical form for equivalence screening (item 1): modes renamed, stacks and counters permuted, sorted rules |

The halting-basin search of small initial configurations is written by the thread "Map halting basins of reduced
systems" against this format.

Status: the format is a draft. Sibling threads (equivalence screen, fuzzing, halting preimage, small basins) please
write to this version, and send changes you need to the thread "Define a shared reduced-system format". Version 0.x
files will keep loading in later versions.

## 1. File layout

One file per reduced system, named `<name>.rsys.json`. A hand-written system lives in `holdouts/<MACHINE>/rsys/`;
generated ones live next to their generator (`tools/rsys/leanmaps/`, made from the Lean-proved maps of
`tools/sweep/maps/`); `tools/rsys/examples/` keeps small reference files.

```json
{
  "format": "rsys/0.1",
  "name": "short id, unique within the machine",
  "machine": "1RB0LC_1LC0RE_... full TNF name, or null for an abstract system",
  "description": "one paragraph: what a configuration means on the tape",
  "source": {"kind": "lean | deepmind | empirical | hand", "ref": "path:theorem or URL", "level": "kernel | native | trusted | heuristic"},
  "counters": ["a", "b"],
  "stacks": {"L": {"default": 0}, "R": {"default": null, "fields": ["x", "y"]}},
  "modes": ["A", "B"],
  "init": {"mode": "A", "counters": {"a": 0, "b": 1}, "stacks": {"L": [], "R": [[1, 2]]}},
  "init_steps": 62,
  "mode_counters": {"A": ["a", "b"], "B": ["a"]},
  "order": "first",
  "rules": [ ... ],
  "tape": { ... },
  "notes": "free text"
}
```

- **counters**: natural numbers (arbitrary size). A rule that would make one negative is a *model error*, reported
  as such; it is never clamped.
- **stacks**: each stack is a list of elements, written **top first** everywhere in this format (`init`, traces,
  certificates). An element is a natural number, or a tuple of naturals when `fields` is given (then written as a
  JSON array, `[x, y]`).
  `default`: if a number (usually 0), the stack sits on an endless supply of that element (blank tape): popping an
  empty stack yields `default`, and `default` elements at the bottom may be dropped (`run` drops them). If `null`,
  a pop from an empty stack fails, so the rule does not match. Tuple stacks may use a tuple default.
- **modes**: names of the control states of `T`. `HALT` and `GAP` are reserved.
- **init_steps** (optional): the number of machine steps from blank tape to `init`. `validate` checks it and `run`
  adds it to its step count.
- **mode_counters** (optional): the counters that mean something in each mode. On entering a mode, the other
  counters are set to 0, so equal configurations compare equal (Lean maps whose constructors have different
  arities use this).
- **order**: `"first"` (default): in a mode, the first rule whose match succeeds fires; later rules are an
  "otherwise". `"unique"`: the author claims at most one rule matches; `run` checks this on every step and reports
  overlaps.
- **source.level** is the strength of the claim that `T` simulates the machine (the same levels as status.json):
  `kernel`/`native` when a Lean theorem proves each rule, `trusted` when a program validated it, `heuristic`
  when observed only. Screens never raise a result above this level.

## 2. Rules

```json
{"name": "drain", "mode": "A",
 "pop":   {"R": ["x", "y"]},
 "guard": "a >= 2 and x % 2 == 1",
 "let":   {"h": "a // 2"},
 "set":   {"a": "3*h + 1", "b": "b + x"},
 "push":  {"L": ["x + 1", "0"], "R": ["[y, 0]"]},
 "to":    "B",
 "steps": "2*a*a + 5*x + 7",
 "lean":  "Holdout.M123.drain_rule",
 "note":  "the head crosses the block x and ..."}
```

Evaluation order, all on the configuration *before* the rule:
1. `pop`: for each stack, bind the listed names to the top elements, top first. An entry may be a name, an
   integer literal (the element must equal it), or for tuple stacks an array of names/literals. Popping more
   elements than the stack has uses `default`, or fails the match when `default` is null.
2. `guard` (optional, default true): a boolean expression over counters, popped names and `len(S)` (the length of
   stack S *after* the pops).
3. `let` (optional): local names, evaluated in the listed order, each may use the previous ones.
4. `set`: new counter values. Counters not listed keep their value. All right-hand sides use the old values
   (simultaneous assignment).
5. `push`: elements pushed on each stack, written top first: `"push": {"L": ["p", "q"]}` leaves `p` on top and `q`
   under it. Elements not popped stay where they were. A tuple element is written `"[e1, e2]"`.
6. `to`: next mode, `"HALT"` for a halt door, or `"GAP"` for "outside the domain where the reduction is proved"
   (the explicit form of a gap; for example a Lean map's `Stuck` case).
7. `steps` (optional): the number of machine steps the rule stands for (for `HALT` rules: including the halting
   transition, bbchallenge convention). Omit when unknown; the runner then reports step totals as lower bounds
   (each rule counts as at least `min_steps`, default 1).

Optional fields:
- `"repeat": {"times": "n_expr", "set": {...}, "push": {...}, "steps": "..."}`: an *era skip* written in closed form.
  The rule fires as one step meaning "the plain rule applied `times` times"; inside `repeat`, the name `n` is the
  number of iterations. `run --no-repeat` runs the plain rule instead, so the two can be compared.
- `"transduce": {"S": "TRANSDUCER_NAME"}`: rewrites the whole of stack S (after the pops/pushes) with a transducer
  from the file's `transducers` section (section 4); this is how a sweep that touches every block is written
  (N2-type "EvalF" rules, running XOR, carries).
- `"accel": false`: forbid the runner's automatic acceleration for this rule (section 5).

A configuration where no rule of its mode matches is a **gap**: the model says nothing there. `run` stops and
reports it; `absint` counts reachable gaps separately from halts (a gap means the model, not the machine, is
incomplete).

## 3. Expressions

A small, language-neutral subset of Python expression syntax, so that C and Lean ports are easy:
- integer literals, names, parentheses;
- `+ - *`, `//` (floor division), `%` (remainder, non-negative for a positive modulus), `**` (power), unary `-`;
- comparisons `== != < <= > >=` (chains allowed), `x in (1, 2, 5)` and `not in` with a literal tuple,
  `and or not` (`&& || !` are accepted too), `True`/`False` (as 1/0; an integer used as a condition means `!= 0`);
- functions `min(a, b, ...)`, `max(...)`, `abs(x)`, `len(S)`, `bit(x, i)` (bit i of x), `log2(x)` (floor),
  `v2(x)` (2-adic valuation, x > 0), `nsub(a, b)` (truncated subtraction, Lean's `Nat` minus);
- conditional `a if c else b`;
- inside `push`, a tuple literal `[e1, e2]`.

Division and remainder by zero are model errors. Values are unbounded integers; intermediate values may be
negative, final counter and element values may not.

## 4. Transducers

```json
"transducers": {
  "xor": {"start": "s0", "dir": "top_to_bottom",
          "rules": [{"state": "s0", "guard": "e == 0", "out": [], "to": "s0"},
                    {"state": "s0", "guard": "e > 0",  "out": ["e - 1", "1"], "to": "s1"}],
          "end": {"s0": [], "s1": ["0"]}}
}
```
A transducer reads the stack one element `e` at a time (`dir`), keeps a finite state, and for each element emits a
list of elements (top first) through the first rule of its state whose guard holds. `end` emits a final list when
the stack runs out. Missing rule = gap. Rules may also read counters (read-only) and set a few transducer-local
registers is **not** allowed: a transducer is finite-state by design, so `absint` can handle it exactly.

## 5. What the runner does on its own

- **Translation-loop acceleration**: when a rule loops on its own mode, pops and pushes nothing (or pops and
  pushes back the same names), and adds constants to counters (`x + c`, `c` may depend on counters the rule does
  not change), and its guard and the guards of the rules before it in that mode are linear inequalities in those
  counters (no `%`, `//`), the runner applies it K times at once, where K is the exact largest count for which every
  intermediate step would still fire this rule. Steps are summed in closed form when `steps` is a polynomial in
  the changing counters of degree at most 2, otherwise that run's steps become a lower bound. `run --no-accel`
  turns this off; `"accel": false` turns it off for one rule.
- **Big counters**: exact Python integers. (Planned: a `--tower` mode on `towerres.TNum`, numbers known by
  residues and a size bound, for level maps whose counts are towers.)

## 6. Tape encoding (for `validate`)

Optional, but a file without it cannot be checked against the machine:

```json
"tape": {
  "A": ["0^inf", {"stack": "L", "elem": "1^(e+1) 0"}, "1^a", "A>", "0", {"stack": "R", "elem": "0 1^(e)"}, "0^inf"],
  "B": ["0^inf", "<B", "1^(a+2)", "0^inf"]
}
```
For each mode, a list of segments from left to right:
- a word of cells: `"0"`, `"1 0 1"`, `"1^(a+1)"`, `"(10)^(b)"`: exponents are expressions over counters (and, inside
  a stack element, over the element's names; a scalar element is called `e`);
- `"0^inf"` at each end: blank tape;
- the head: `"A>"` means the head is in state A reading the cell to its right, `"<A"` the cell to its left (the
  symtm convention). The head's state is a letter of the machine, which need not be the mode name;
- `{"stack": S, "elem": WORD}`: the elements of S written one after the other. A stack left of the head has its top
  next to the head (written last); a stack right of the head has its top first. Override with `"top": "left"` or
  `"top": "right"`. `"sep": WORD` is written between elements.

`validate` checks that the machine tape equals the encoding cell for cell (blank ends trimmed). A rule with
`steps` must reach the next configuration in exactly that many machine steps.

## 7. Results and certificates

Screens print a summary and, with `--out DIR`, write JSON next to the input:
- `cycles`: `{"kind": "translated_cycle", "proved": true, "start": ..., "delta": ..., "period_rules": [...],
  "steps_per_period": ...}`. `proved` means the period was run on counts that are polynomials in k, and every
  guard (and, under first-match order, the failure of every earlier rule) was checked for all k >= 0: from
  start + k·delta the rule sequence reaches start + (k+1)·delta. Drains must be single rules for this (write them
  with `repeat`, which the screen follows). A trusted result about `T`; it becomes a machine result at `T`'s level.
- `absint`: `{"closed": true, "proves_no_halt": ..., "states": N, "halt_doors": [...], "possible_gaps": G,
  "errors": [...]}`. `proves_no_halt` holds when the reachable abstract set is closed, enables no halt door, has no
  possible gap and no evaluation error. With `--out DIR` the full set is written for re-checking.

## 8. Conventions to keep things comparable

- Use the machine's full TNF name everywhere.
- Prefer counters for single numbers and stacks for lists; do not encode a list as a big integer.
- Put era skips in `repeat` rather than replacing the plain rule, so screens can see both.
- If a rule is proved in Lean, put the theorem name in `lean`; `check` lists which rules have one.
