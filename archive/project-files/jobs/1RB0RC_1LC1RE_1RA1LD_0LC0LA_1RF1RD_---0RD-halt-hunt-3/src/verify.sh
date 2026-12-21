#!/bin/bash
# the state file has 11 numbers and at least the passes of the seed (1.506e13, rebuilt seed after halt-hunt-2 lost its checkpoints)
[ "$(wc -w < "$LR_CKPT/state.txt")" = 11 ] && [ "$(cut -d' ' -f5 "$LR_CKPT/state.txt")" -ge 15060000000000 ]
