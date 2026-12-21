#!/bin/sh
# copy ck6.txt into keep/ whenever its step passes a new multiple of 2e11
cd /tmp/claude-0/s/r6
[ -s ck6.txt ] || exit 0
S=$(sed -n 3p ck6.txt); B=$(echo "$S/200000000000" | bc)
[ -e keep/b$B ] || { cp ck6.txt keep/ck_$S.txt && touch keep/b$B; }
