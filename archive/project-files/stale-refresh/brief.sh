#!/bin/bash
# usage: brief.sh FROM TO  -> condensed digests of machines FROM..TO (1-based) of machines.txt
for M in $(sed -n "$1,$2p" /mnt/project-files/stale-refresh/machines.txt); do
  grep -v -E '^(affine-sweep|globcycle|iqs|token-grammar|one-counter|backwindow|rleaccel-cpp|commit 2026-12-04 Two carry)' /mnt/project-files/stale-refresh/digest/$M.md | cut -c1-700 | sed 's/^claims: \(.\{0,500\}\).*/claims: \1/'
  echo
done
