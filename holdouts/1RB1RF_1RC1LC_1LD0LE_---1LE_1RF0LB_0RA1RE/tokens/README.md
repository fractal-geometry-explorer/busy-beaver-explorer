# The tape as tokens and zones, at real checkpoints

Data for the "One level up" section of the explainer (`pages/holdouts/1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/tokens.json`).

- `leftsnap.c` (uses `tools/c/tm.h`): for each checkpoint T, runs to the first step >= T at which the head extends the
  visited cells on the left, and prints the whole visited tape.
- `tokens.py`: cuts each tape at `00` into tokens (maximal words with no `00`, named by their runs of 1s), groups runs
  of 5 or more copies of a token word (up to 10 tokens, covering at least 10 tokens) into zones, and writes the JSON.
- `section.html`: the section's HTML and script; `put_section.py` copies it into `../status.json`, then
  `python3 holdouts/build_pages.py 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` rebuilds the page.

```sh
gcc -O2 -I tools/c -o /tmp/leftsnap holdouts/1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/tokens/leftsnap.c
/tmp/leftsnap 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE $(python3 -c "print(' '.join(str(round(1e8*1.25**j)) for j in range(-41,22)))") > /tmp/snaps.txt
python3 holdouts/1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/tokens/tokens.py /tmp/snaps.txt pages/holdouts/1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/tokens.json
```

63 checkpoints from 10,831 to 10,857,839,467 steps (about one minute); no halt (trusted C, not a proof).
The zone of `(aaaac)^n` (41 cells per copy) is the last zone before the right end from about 10^5 steps on, with
n = 563 at 1.17·10^9 and n = 1,916 at 1.09·10^10 (slope about 0.53 on a log-log plot); at the last checkpoint it
covers about half the tape. Grouping is a display only.
