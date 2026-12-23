#!/bin/sh
# Sample 21 tapes (steps 1e7..2e7) of every open machine and every newly decided one, then compare 12-gram languages.
gcc -O2 -o samp samp.c
mkdir -p tapes
cat open460.txt newdec.txt | xargs -P 4 -I{} sh -c './samp {} 20000000 10000000 500000 > tapes/{}.txt'
python3 kg.py 12 | head -40
