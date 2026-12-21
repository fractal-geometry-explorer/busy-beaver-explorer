#!/bin/sh
# one-shot run of octl10 (no resume: a later chunk restarts from scratch)
[ -f "$LR_CKPT/RC" ] && exit 0
export SD=10 TG=2 NOFL=1 STOT=4 ETAIL=48 MAXCFG=80000000
M=1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD
./octl10 $M 24 > "$LR_CKPT/out.tmp" 2> "$LR_CKPT/err.tmp" &
P=$!
while kill -0 $P 2>/dev/null; do sleep 120; tail -1 "$LR_CKPT/err.tmp" > "$LR_CKPT/.p"; mv "$LR_CKPT/.p" "$LR_CKPT/PROGRESS"; done
wait $P; RC=$?
mv "$LR_CKPT/err.tmp" "$LR_CKPT/err.txt"; mv "$LR_CKPT/out.tmp" "$LR_CKPT/out.txt"; echo "rc $RC" > "$LR_CKPT/RC"
exit 0
