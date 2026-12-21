#!/bin/bash
# the state file has 11 numbers and at least the passes of the seed (6e12, end of the first halt-hunt job)
[ "$(wc -w < "$LR_CKPT/state.txt")" = 11 ] && [ "$(cut -d' ' -f5 "$LR_CKPT/state.txt")" -ge 6000000000000 ]
