#!/bin/bash
# Full check.sh run of the 1RA machine's Lean files (resumable through the shared Lean build cache).
cd /home/user/bbe || exit 3
. /etc/profile.d/lean.sh
mkdir -p "$LR_CKPT"
echo "running check.sh $(date -u +%H:%M)" > "$LR_CKPT/PROGRESS.tmp"; mv "$LR_CKPT/PROGRESS.tmp" "$LR_CKPT/PROGRESS"
if holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean/check.sh > /tmp/lr_check.log 2>&1; then
  tail -5 /tmp/lr_check.log > "$LR_CKPT/result.tmp"; mv "$LR_CKPT/result.tmp" "$LR_CKPT/result.txt"
  echo "done: $(tail -1 /tmp/lr_check.log)" > "$LR_CKPT/PROGRESS.tmp"; mv "$LR_CKPT/PROGRESS.tmp" "$LR_CKPT/PROGRESS"
  exit 0
else
  tail -40 /tmp/lr_check.log > "$LR_CKPT/result.tmp"; mv "$LR_CKPT/result.tmp" "$LR_CKPT/result.txt"
  echo "check.sh failed" > "$LR_CKPT/PROGRESS.tmp"; mv "$LR_CKPT/PROGRESS.tmp" "$LR_CKPT/PROGRESS"
  exit 3
fi
