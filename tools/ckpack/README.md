# ckpack: exact packers for big hunt checkpoints

Brainstorm item 23 of 23 December 2026 asked for "replay checkpoints": store a seed plus the log of jumps instead of
the full state, so that paused hunts fit under the 254 MB checkpoint limit. This folder is what came out of it.

## Why not a replay log

A checkpoint can be replaced by "start state + log" only if replaying the log is much cheaper than the run. For the
three hunts with the largest checkpoints on 23 December that is not the case:

| hunt | checkpoint | what the state is | replay from the start |
|---|---|---|---|
| Pascal list machine, start D (`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`), `jump.cpp` | 254 MB at list step 2.89e9 | the zone (871M letters) and the frozen word s (1164M letters) | the whole run again, about a day on 4 cores: the block jumps already are the fast path, and a log of which jumps were taken skips nothing |
| hunt queue (`gmpmap`, 19 orbit maps) | 133 MB | one integer of 4 to 40 million bits per map, written in hex | every map step again; knowing the branch at each step would allow a product tree, but the log has one entry per step and is as large as the number |
| GoodPair twin return count (`1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`) | 300 MB | a word of 310,000 tokens, 83,000 of them integers of up to 56,672 bits | the whole search again |

In each of them the state is the cheapest description we have of itself, short of redoing the work. What does
shrink a checkpoint is (1) not storing what the format wastes and (2) not storing twice what two consecutive
checkpoints share. The two packers here do (1); the long-run tool's block store (`store: blocks`, see
`/mnt/project-files/notes/long-runs.md`, "Big checkpoints") does (2) and runs the packers.

## The packers

Both are exact: `unpack(pack(x)) == x` byte for byte, with a hash of the original stored in the packed file and
checked on unpack. Both fall back to storing the input whole when it is not what they expect, so they cannot fail on
a file and cannot lose anything. The long-run tool also proves the round trip at every publish and stores the file
unpacked if it ever fails.

| tool | for | how | measured |
|---|---|---|---|
| `bvpack.cpp` | `state.bin` / `fail.bin` of the Pascal list machine programs (`bitlist.cpp`, `startlist.cpp`, `jump.cpp`) | below an even cut one parity class of the zone is all zero (the invariant the block jumps rest on), so those words are stored as half words; the frozen word s goes through an adaptive binary arithmetic coder with a 22-bit context, in independent segments of 2^25 letters from the far end | start D at list step 2.89e9: 254.4 MB to 117.1 MB (0.460) in 3.5 s, unpack 4.0 s; s costs 0.431 bits per letter (contexts of 16, 24 and 26 bits give 0.440, 0.431, 0.433) |
| `hexpack.py` | text checkpoints holding long hexadecimal or decimal numbers (`gmpmap`, `engine.py`) | every run of 64 or more characters from `0-9a-f` is stored as raw bytes | the hunt queue's 19 files: 132.8 MB to 66.4 MB in 1.7 s |

    g++ -O2 -march=native -fopenmp -o bvpack bvpack.cpp
    ./bvpack test state.bin                 # pack + unpack in memory, compare, print sizes and times
    ./bvpack pack state.bin state.bin.pbv ; ./bvpack unpack state.bin.pbv state.bin
    python3 hexpack.py test m_....json

`bvpack` writes s first and codes it in fixed segments from its far end, so while only the near end of s changes,
the packed bytes of every earlier segment stay the same and the block store keeps them once: between the two last
checkpoints of the start D run (5 minutes apart) all of s but its last 4 bytes was unchanged.

## Using them in a long-run job

    python3 $L set <job> --store blocks --src tools/ckpack/bvpack.cpp \
        --build "<old build command> && g++ -O2 -march=native -fopenmp -o bvpack bvpack.cpp" \
        --pack state.bin "./bvpack pack {in} {out}" "./bvpack unpack {in} {out}"
    python3 $L set orbit-board-huntq --store blocks --src tools/ckpack/hexpack.py \
        --pack "m_*.json" "python3 hexpack.py pack {in} {out}" "python3 hexpack.py unpack {in} {out}"

The program does not change: `$LR_CKPT` on the machine's own disk still holds the plain files. Only what goes to
the project folder is packed. Old generations stay readable.

Measured on private copies of the real jobs (23 December 2026):

| job | two generations before | after |
|---|---|---|
| hunt queue (generations 439 and 440 fed through a test job) | 270 MB | 83 MB (hex packing, and 15 of 17 files unchanged between generations) |
| Pascal start D (the real `jump` resumed from generation 278 and run for two checkpoints) | 507 MB | 175 MB (the second generation wrote 59 MB) |

The Pascal dry run's second checkpoint fell on list step 2,888,060,586, the step of the real job's last
generation, and the `state.bin` fetched back from the packed blocks on a third (simulated) machine is byte-identical
to the real one (sha256 `93c4285d0b7c4a74...`, the value in the real job's manifest).

## What is not solved

- The Pascal state grows by about 0.088 bytes per list step (0.041 packed), so packing moves the 254 MB line from
  2.9e9 to about 6.3e9 list steps and no further.
- The GoodPair twin's `state.pkl` does not shrink: its integers are not simple multiples of one another (tested:
  adjacent pairs with denominators up to 2^20, and all pairs for powers of 2 and 3), zlib gets 0.99, and two
  checkpoints 8 minutes apart share only the tail of the word (130,518 of 310,000 tokens, the small numbers, about
  a sixth of the bytes), which pickle's 64 KB frames then hide from the block store.
- A true replay checkpoint for the orbit maps would need the engine to log the branch taken at each step and a
  product-tree replayer. That is an engine change, and the residue-sieve work (item 25) is the better place for it.
