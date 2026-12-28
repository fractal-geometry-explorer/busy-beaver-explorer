#!/bin/bash
# The saved words that lean/long.sh needs, from blank tape with omegafast.cpp (about 2 hours on 4 cores, 2.5 GB of files).
# usage: ./run_states.sh DIR
# omegafast stops at the first round, a multiple of 4, whose word is long enough; the lengths below give the rounds next to them.
set -e
mkdir -p "$1"; D="$(cd "$1" && pwd)"; cd "$(dirname "$0")"
g++ -O3 -march=native -w -pthread -o "$D/omegafast" omegafast.cpp
while read -r round cells; do
  LR_CKPT="$D" "$D/omegafast" run "$cells" 4
  [ "$(cat "$D/state")" = "$round" ] || { echo "expected round $round, not $(cat "$D/state")"; exit 1; }
  echo "$round" > "$D/$round"
  for f in "$D/state.$round".*; do cp "$f" "$D/$round.${f##*/state.}"; done
done <<W
1944 401327000
2116 1745172000
2340 7077998000
2468 11186766000
2560 15536688000
2640 21369348000
2688 24628866000
2720 26666672000
2752 29262599000
W
