#!/bin/bash
# Keep the Lean build cache (see check.sh) under a size limit by deleting the least recently used files.
# usage: tools/lean/cache_prune.sh [MAX_MB]   (default 300; the cache is LEAN_CACHE or /mnt/project-files/lean-cache)
# Deleting entries is always safe: a missing entry only means that module is compiled again.
set -e
C=${LEAN_CACHE:-/mnt/project-files/lean-cache}
MAX=$(( ${1:-300} * 1024 * 1024 ))
[ -d "$C" ] || { echo "no cache at $C"; exit 0; }
find "$C" -name '*.tmp.*' -mmin +60 -delete 2>/dev/null || true
total=0; n=0; kept=0
# newest first; once the running total passes the limit, delete the rest
while read -r t sz f; do
  total=$((total + sz))
  if [ $total -gt $MAX ]; then rm -f "$f"; n=$((n + 1)); else kept=$((kept + sz)); fi
done < <(find "$C" -type f -name '*.gz' -printf '%T@ %s %p\n' | sort -rn)
# the size left comes from the listing above: a second walk of the network folder (du) took 14 s
echo "lean cache $C: deleted $n files, $((kept / 1024 / 1024)) MB left"
