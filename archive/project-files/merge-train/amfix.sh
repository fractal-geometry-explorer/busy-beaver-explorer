#!/bin/bash
# apply one patch with git am -3; on conflict keep both sides of status.json claim lists, rebuild pages, continue.
P=$1
git am -3 -q $P >/dev/null 2>&1 && { echo "clean"; exit 0; }
for f in $(git diff --name-only --diff-filter=U); do
  case $f in
    holdouts/*/status.json) python3 /home/user/mt/both.py $f || { echo "MANUAL $f"; exit 1; } ;;
    pages/holdouts/*.html) git checkout --theirs -- $f ;;
    *) echo "MANUAL $f"; exit 1 ;;
  esac
done
for d in $(git diff --name-only --diff-filter=U | grep status.json | awk -F/ '{print $2}'); do python3 holdouts/build_pages.py $d >/dev/null 2>&1; done
for d in $(git diff --cached --name-only HEAD -- 'holdouts/*/status.json' ; git diff --name-only -- 'holdouts/*/status.json'); do :; done
git add -A holdouts pages && GIT_EDITOR=true git am --continue >/dev/null && echo "resolved"
