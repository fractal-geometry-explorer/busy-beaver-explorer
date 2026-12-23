# Embedding screen tools

Used for `holdouts/EMBEDDING_SCREEN.md`.

    gcc -O2 -o rec rec.c && gcc -O2 -o runfrom runfrom.c
    # one fingerprint file per machine: rec <machine> <id> <steps> <max width> <out.bin>
    awk '{print $1, $2}' BB6_holdouts_608.txt | xargs -P4 -n2 sh -c './rec $1 $0 1000000000 30000 ev/$0.bin'
    python3 join.py ev out          # out_dec.json (encoded matches), out_raw.json (raw/mirror matches)
    python3 verify.py out_dec.json good.json BB6_holdouts_608.txt   # exact block-simulation check (emu.py)
    python3 synthpair.py MA tA MB tB seed N steps maxdig [L|R]      # perturbed-start test of a shared tape

- `rec.c`: at every new-cell step, hashes of the trimmed tape and head offset (raw and mirrored) and of the tape
  decoded under k-cell blocks (k = 2..8, blocks `0^k` or one word `w`, aligned at the head). Five-state machines
  can be run by appending `_------`.
- `emu.py`: `check(TM, TN, k, w, seed)`: does M simulate N with `h(0) = 0^k`, `h(1) = w`? Finite: every reachable
  (state of N, side of entry) and symbol, M run inside one block.
- `tdist.py`: table distance up to renaming and mirror.
- `runfrom.c`: run a machine from a given tape and state; hashes of the tapes at right records on stderr.
- `aff.c` + `affjoin.py`: the stretched (affine) fingerprint: 0-runs exact, 1-runs as (l_i - l_0)/gcd; `affjoin.py
  ev out.json` lists matching pairs. `affchk.py out.json BB6_holdouts_608.txt ids5.txt ./tapeat` rebuilds the tape
  at each pair's last match (`tapeat.c`: run a machine n steps, print the run-length tape) and counts repeated
  1-run lengths, which separates real stretches from `(10)^k` coincidences.
- `decided_pairs.py` + `decided_since_dec04.txt`: the 21 December rerun; keeps the raw (`join.py`) and stretched
  (`affjoin.py`) pairs of one open and one decided holdout, with statuses read from the `status.json` files.
