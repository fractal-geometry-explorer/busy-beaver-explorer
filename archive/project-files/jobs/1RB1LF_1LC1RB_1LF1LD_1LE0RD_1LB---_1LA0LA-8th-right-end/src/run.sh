#!/bin/sh
# Deep run of 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA toward its 8th right-end event (state in $LR_CKPT).
cd "$(dirname "$0")" || exit 2
( while sleep 180; do p=$(grep -o 'PHASE [0-9]*' "$LR_CKPT/out.tmp" 2>/dev/null | tail -1); [ -n "$p" ] && echo "$p" > "$LR_CKPT/PROGRESS.tmp" && mv "$LR_CKPT/PROGRESS.tmp" "$LR_CKPT/PROGRESS"; done ) &
pw=$!
trap 'kill $pw 2>/dev/null' EXIT
LSA_LOG="$LR_CKPT/log.pkl" LSA_CKPT="$LR_CKPT/ck.pkl" LSA_EVERY=1 python3 -u lsa_run.py 2 3200 "$LR_CKPT/start2.pkl" > "$LR_CKPT/out.tmp" 2>&1
r=$?
tail -c 20000 "$LR_CKPT/out.tmp" > "$LR_CKPT/last_out.txt.tmp"; mv "$LR_CKPT/last_out.txt.tmp" "$LR_CKPT/last_out.txt"
grep -o 'PHASE [0-9]*' "$LR_CKPT/out.tmp" | tail -1 > "$LR_CKPT/PROGRESS.tmp"; mv "$LR_CKPT/PROGRESS.tmp" "$LR_CKPT/PROGRESS"
if [ $r -eq 0 ] && grep -qE "next right-end|^exact" "$LR_CKPT/out.tmp"; then
  grep -E "next right-end|^exact" "$LR_CKPT/out.tmp" > "$LR_CKPT/RESULT.txt.tmp"; mv "$LR_CKPT/RESULT.txt.tmp" "$LR_CKPT/RESULT.txt"
  [ -f lsa_frames_2.pkl ] && mv lsa_frames_2.pkl "$LR_CKPT/lsa_frames_2.pkl"
  exit 0
fi
[ $r -eq 0 ] && exit 3
exit $r
