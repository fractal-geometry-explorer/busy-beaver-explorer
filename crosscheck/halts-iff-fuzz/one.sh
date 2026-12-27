#!/bin/bash
# one.sh SPEC   build what the spec imports (the folder's check.sh list, cut after the last module needed), then fuzz
cd "$(dirname "$0")"; mkdir -p results
. /etc/profile.d/lean.sh 2>/dev/null
s="$1"; b=$(basename "$s" .py)
python3 - "$s" > "results/build_$b.log" 2>&1 <<'PY' || { echo "BUILD FAILED $s"; tail -5 "results/build_$b.log"; exit 1; }
import importlib.util, os, re, subprocess, sys
sp = importlib.util.spec_from_file_location("s", sys.argv[1]); m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
root = os.path.abspath("../..")
d = os.path.join(root, m.DIR)
line = [l for l in open(os.path.join(d, "check.sh")).read().replace("\\\n", " ").splitlines() if "check.sh" in l and not l.startswith("#")][-1]
files = [w for w in line.split() if w.endswith(".lean")]
if getattr(m, "FULL_CHECK", False):  # a folder with its own build steps: run its check.sh whole
    sys.exit(subprocess.run(["bash", os.path.join(d, "check.sh")]).returncode)
need = max(files.index(i.replace(".", "/") + ".lean") for i in m.IMPORTS)
r = subprocess.run(["bash", os.path.join(root, "tools/lean/check.sh"), d] + files[:need + 1])
sys.exit(r.returncode)
PY
timeout ${SPEC_TIMEOUT:-1500} python3 fuzz.py "$s" --json "results/$b.json" ${FUZZ_ARGS} > "results/$b.txt" 2> "results/$b.err"
cat "results/$b.txt"
