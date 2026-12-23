# Grammar compression of head-turn sequences

Reads the hierarchy of a machine's run off a grammar induced from the sequence of its head turns
(brainstorm-50 item 28; results for the F11 decode queue in `holdouts/F11_GRAMMAR.md`).

| file | what it does |
|---|---|
| `turnseq.c` | runs a machine and writes one 64-bit token per head turn: direction, state, and the jump of the turning cell (relative to the previous turn of that direction, or to the old end of the tape) |
| `repair.cpp` | plain Re-Pair with run-length rules, for the classical grammar size |
| `repair2.cpp` | Re-Pair modulo exponents: runs `Y^m` and long jumps become symbols with parameters; writes the skeleton grammar and the parameter tables as JSON |
| `levels.py` | metrics and the nested-loop read-out with a law per parameter (`a+bi` affine in the copy index, `c!k` constant with k exceptions, `?{…}` irregular); `--verify` checks the grammar regenerates the tokens |
| `coarse.py` | tolerant folding: the run as landmarks (long loops, long jumps) and glue (walls), folded again so that rounds differing only in their walls become one loop; `--phases` writes the counter loops in run order |
| `program.py` | the counter loops read as a program: instructions (loop bodies), registers, exits by exhaustion, registers carried from the previous loop |
| `run_one.sh` | the whole pipeline for one machine |
| `summarize.py` | collects the outputs for `machines.txt` into one JSON |
| `selftest.sh` | builds the tools and checks losslessness on three machines (10 s) |

    ./selftest.sh
    ./run_one.sh 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- /tmp/out 1000000000 100000000
    xargs -a machines.txt -P3 -I{} ./run_one.sh {} /tmp/out && python3 summarize.py /tmp/out out.json

A run of 10^8 turns needs about 3 GB and one to two minutes. Not built by CI. Token notation in the read-outs:
`<D+1` is a turn to the left into state D whose turning cell is 1 right of the previous left turn; `e` marks a turn
at a new end of the tape; `>A[602]` is a long jump kept as a parameter.
