# Two-way G hunt for `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` (LEADS item 39): status at 22:00 UTC Dec 20, 2026

**Result so far: undecided.** The recursion n -> G(n) from n = 5 ran through round 95,279 with neither ending:
no argument with x+4 = 2^a (HALT) and none with x+4 = 5*2^a (the proved LOOP).

- Rounds completed: 95,279. n after round 95,279 has 35,094,711 bits. Total calls: 537,463,644.
- This thread resumed past round 5,960 (item 39 said 6,448) on Dec 7 and ran about 14 days as 2-hour longrun chunks.
- Largest rounds by calls: 5,794 (56.4M, before this thread), 44,231 (52.5M), 63,951 (40.3M), 75,241 (27M),
  76,430 (24.9M), 95,133 (24.8M). 48 rounds needed 1M calls or more.
- Fewest bits in the odd part of x+4 over even arguments (tracked from round 44,231): 16,188,064 (round 44,231),
  so no argument came anywhere near 2^a or 5*2^a.

## Why it stopped

Round 95,280 is another deep round. Its frame stack reached about 39GB at about 10.5M calls, and the kernel killed
the program for lack of memory at 21:58 UTC Dec 20 (15GB RAM plus a 24GB swap file). A mid-round save also needs
the state's size again on disk, so this machine tops out at a state of about 37GB.

## What is kept

- Durable checkpoint (start of round 95,280): `jobs/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB-ghunt/gen/` (newest generation).
- Mid-round save (34.1GB, round 95,280 at about 9.97M calls, depth 7,684) in `/var/tmp/ghunt-local-...` on this
  thread's machine only. It is lost if the machine is reclaimed; then a resume replays round 95,280 from its start.
- Source: `jobs/.../src/ghunt.c` (C/GMP, explicit frame stack). Dec 20 edits: save slack cut to 256MB after the unlink,
  so 35GB states still save.

## To go further

A machine with more RAM (64GB or more) would let round 95,280 finish. Without that, the stack could be backed by an
mmap'd disk file instead of swap (removes the double counting, about 55GB here), at the cost of losing the round
on a machine restart mid-save.
