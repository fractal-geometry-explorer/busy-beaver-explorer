# chain2: exact deep runs of two-counter shuttles

`chain2.py` runs a two-symbol machine exactly, far past plain simulation, when its run is a shuttle around a pivot
with one **active** side (whose cells answer the head in a way that depends on their contents, e.g. a counter that
signals a carry by the state it returns in) and one **passive** side (the state the head comes back in after leaving
outwards depends only on the state it left in).

* The active (left) side is memoised by region, hashlife style: region j = the core (cells b-cl .. b+cr) plus
  blocks 1..j of w cells; `oracle(j, contents, q)` runs the region from the head entering its outer edge in state q
  until it leaves there again, with the core's right edge reflecting through the learned responses and recording the
  states sent right as a rope (hash-consed concatenations). Every top-level return is a visit to blank tape at the
  left end (an event).
* The passive (right) side is a chain of finite transducers (`chain.Side`), one per block, each reading the rope of
  states arriving from inside and writing the rope it sends further out.
* Every response the engine assumes is checked. On a failure, the failing symbol is found by bisection, the left side
  is replayed exactly up to it, and that excursion is simulated directly while every boundary's response is learned;
  then the pivot is checked again and the engine continues.
* For a machine whose active side is on the right, run the mirror image (`--mirror`).

`check2.py` compares the tape at every event with `tools/c/tapeat.c`. `passive.py` shows, for every boundary, whether
the side beyond it is passive (from a plain run). `chain.py` is the first version (both sides as transducer chains),
kept because `chain2.py` uses its ropes and transducers; on its own it fails whenever a side signals carries by state.

Results (7 December 2026): see the READMEs of `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` and
`1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB`.

Limits: memory. The ropes the passive side writes are not compressed by powers when its input has no repetition, so a
long event in a late epoch can take gigabytes (the first version, before words were interned by content, stopped near 2.8·10^16 steps on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC; the mirror run of 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB stopped near 2.3·10^16 until words repeating one block were stored as powers and the left tables were keyed by the core's right-edge answers).
