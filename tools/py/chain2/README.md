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

## chain2x.cpp: the same engine in C++ (8 December 2026)

`chain2x.cpp` is a line-by-line port of `chain2.py` (with the parts of `chain.py` it uses and the longrun driver
`lrdeep.py`). Same algorithm, same rope hashes (content interning by polynomial hashes mod 2^61-1 and 2^89-1), same
decisions, so from the same state it produces the same events, cuts and failing-symbol searches; a search hint saved
by the Python engine is picked up by the C++ one. Memory: dense arrays and open-addressing tables instead of Python
dicts. Big numbers are fixed-width (`-DNW=6`: 384 bits, to about 3.9·10^115; overflow aborts, recompile larger).

    g++ -O2 -std=c++17 -o chain2x chain2x.cpp -lpthread
    ./chain2x MACHINE [--mirror] [--cl 4 --cr 4 --w 2] [--tmax T] [--ropecap N] [--memcap B] [--hardmem B] [--guess]
              [--events-out FILE] [--check-ckpt]

Checkpoints (`$LR_CKPT`, else `./ckpt`): `state.txt`, `events.txt`, `cuts.txt` (the last two in lrdeep's format).
`export_state.py SRC DST [--mirror]` converts an lrdeep `state.pkl` checkpoint.

Checks: from a blank tape on the mirror of 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB (`--cl 4 --cr 12`) the events
and cuts files are byte-identical to the Python engine's at 10^12, 10^16, 10^20, 10^26 and 10^36 (to 1.8·10^36:
23 s against 5 min; to 1.3·10^26: 8 s against 82 s), and so are the final tape, head and state. Every event tape
equals `tools/c/tapeat.c` (mirror of 1RB1LD...: 15 to 4·10^8 with cl=cr=4, 19 to 4·10^9 with cr=12;
1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC: 81 to 3·10^9).
