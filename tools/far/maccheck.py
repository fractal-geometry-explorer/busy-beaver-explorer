#!/usr/bin/env python3
"""Semantic check of a macrepwl closure: every configuration of the real run must lie in the closed set.

    python3 maccheck.py MACHINE WORDS T M [STEPS=100000]

Runs macrepwl with DUMP, turns every abstract configuration into two regular expressions (left and right half) and
simulates the machine from the blank tape, testing each configuration for membership. This does not prove closure
(the closure is macrepwl's own computation); it catches a decider that reports NONHALT for a set the run leaves.
"""
import os, re, subprocess, sys, tempfile

def main():
    m, ws, T, M = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    steps = int(float(sys.argv[5])) if len(sys.argv) > 5 else 100000
    exe = os.path.join(os.environ.get("MACBIN", "/tmp"), "macrepwl")
    with tempfile.NamedTemporaryFile(suffix=".dump") as f:
        out = subprocess.run([exe, m, ws, str(T), str(M), "5000000"], env=dict(os.environ, DUMP=f.name),
                             capture_output=True, text=True).stdout
        if not out.startswith("NONHALT"):
            print("no closure:", out.strip()); return 1
        lines = open(f.name).read().splitlines()

    def rx(items):
        o = ""
        for it in items:
            if it[0] == "(":
                w, e = it[1:].split(")^")
                o += "(?:%s){%s}(?:(?:%s){%d})*" % (w, e[:-1], w, M) if e.endswith("+") else "(?:%s){%s}" % (w, e)
            else:
                o += it
        return o
    by = {}
    for ln in lines:
        l, r = re.split(r"<[A-H]> ?", ln)
        q = re.search(r"<([A-H])>", ln).group(1)
        by.setdefault(q, []).append((re.compile("0*" + rx(l.split()) + "$"), re.compile(rx(r.split()) + "0*$")))
    T_ = [[None if x[0] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, x[2]) for x in (s[:3], s[3:])] for s in m.split("_")]
    tape, p, q, lo, hi = {}, 0, "A", 0, 0
    warm = int(os.environ.get("WARM", "0"))        # with a warm start only the configurations from step WARM on are in the set
    for i in range(steps + 1):
        if i < warm:
            t = T_[ord(q) - 65][tape.get(p, 0)]
            if t is None:
                print("HALTS at step", i); return 2
            tape[p] = t[0]; p += t[1]; q = t[2]; lo = min(lo, p); hi = max(hi, p)
            continue
        L = "".join(str(tape.get(x, 0)) for x in range(lo, p)); R = "".join(str(tape.get(x, 0)) for x in range(p, hi + 1))
        if not any(a.match(L) and b.match(R) for a, b in by.get(q, [])):
            print("NOT COVERED at step %d: %s <%s> %s" % (i, L, q, R)); return 2
        t = T_[ord(q) - 65][tape.get(p, 0)]
        if t is None:
            print("HALTS at step", i); return 2
        tape[p] = t[0]; p += t[1]; q = t[2]; lo = min(lo, p); hi = max(hi, p)
    print("covered: %d steps, %d abstract configurations" % (steps, len(lines))); return 0

if __name__ == "__main__":
    sys.exit(main())
