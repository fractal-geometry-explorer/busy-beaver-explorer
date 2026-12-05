#!/bin/bash
# Build rleaccel_points: tools/c/rleaccel.cpp with two options added by a patch at build time (the source in tools/
# is not changed): --slice N runs in slices of N macro steps instead of 5,000,000, and --points prints the tape and
# the step count after every slice ("P tape Q D | sym:count ... | sym:count ... steps S").
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/../../tools/c/rleaccel.cpp"
OUT=${1:-$HERE/out/rleaccel_points}
mkdir -p "$(dirname "$OUT")"
python3 - "$SRC" "$OUT.cpp" <<'PY'
import sys
s = open(sys.argv[1]).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)
sub("    int npos = 0;\n", "    int npos = 0;\n    uint64_t slice = 5000000; bool pts = false;\n")
sub('        if (strcmp(argv[i], "--tape") == 0) dump = true;\n',
    '        if (strcmp(argv[i], "--tape") == 0) dump = true;\n'
    '        else if (strcmp(argv[i], "--slice") == 0 && i + 1 < argc) slice = strtoull(argv[++i], 0, 10);\n'
    '        else if (strcmp(argv[i], "--points") == 0) pts = true;\n')
sub("uint64_t nxt = s.nmacro + 5000000;", "uint64_t nxt = s.nmacro + slice;")
sub("        s.run(nxt);\n", '        s.run(nxt);\n        if (pts && s.live()) { printf("P %s steps %s macro %llu\\n", s.tape().c_str(), dec(s.steps).c_str(), (unsigned long long)s.nmacro); fflush(stdout); }\n')
open(sys.argv[2], "w").write(s)
PY
g++ -O2 -o "$OUT" "$OUT.cpp"
echo built "$OUT"
