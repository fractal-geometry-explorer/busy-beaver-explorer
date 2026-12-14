# Stream model of nested runs (scratch tools, heuristic)

    gcc -O2 -o nest nest.c          # cell simulator from `1^r digits D> T`, prints every left-pass start
    python3 val1.py 1 2000          # checks fact 1: each non-nest sweep changes the stream by E(S) (emap.py)
    python3 exh.py 5 1,3,5 3        # every depth-1 nested run, r = 6j+6 (j < 3), first digit 1, <= 5 more digits

`tm.py` (machine, tape builder), `lp.py` (reading a left-pass start), `emap.py` (`E`: one sweep on the stream),
`stok.py` (stream tokens `D_n`, `H_n`, `A_n`, `o`).  See "Toward the nested-run lemma" in the machine's README.

    gcc -O2 -o allodd allodd.c && python3 aocamp.py 2 2000 100000000   # kinds of head at every all-odd state
    python3 inner.py                # inner counter from 2j+1 zeros, all passed digits 1: its all-odd sweeps
`deep.c` prints every left-pass start with its digits and stream tokens (`./deep r digits T maxsteps`).
