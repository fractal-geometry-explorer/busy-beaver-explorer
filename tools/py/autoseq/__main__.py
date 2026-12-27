"""Command line for the automatic-sequence checker.

  python3 -m autoseq decide  'E n. A i < 3. T[n+i] = 1'  --seq T=thue_morse
  python3 -m autoseq eval    'n >= 1 & E i. A j < n. T[i+j] = T[i+j+n]'  --seq T=tm  [--members 100]
  python3 -m autoseq maxrun  S=seq.json  --letter 1
  python3 -m autoseq kernel  bits.txt  [--base 2] [--support 16]
  python3 -m autoseq guess   bits.txt  [--base 2] [--support 8]  [-o seq.json]

A sequence is NAME=SOURCE with SOURCE one of: a library name (thue_morse/tm, period_doubling/pd, rudin_shapiro/rs,
paperfolding/pf, pascal, ruler:CAP, rulermod:M), a .json file written by `guess` or `AutSeq.to_json`, or
data:FILE (guessed from the digits in a text file; a conjecture, see `guess`).  Run from tools/py.
"""
import argparse
import json
import sys

from . import AutSeq, Checker, kernel_profile, max_run, library


def read_data(path):
    return [int(c) for c in open(path).read() if c.isdigit()]


def load(src, k, support):
    if src.startswith("data:"):
        s, info = AutSeq.guess(read_data(src[5:]), k, support=support)
        print("guessed %s from %s: %s" % (s, src[5:], info), file=sys.stderr)
        return s
    if src.endswith(".json"):
        return AutSeq.from_json(json.load(open(src)))
    if src.startswith("ruler:"):
        return library.ruler(int(src[6:]), k)
    if src.startswith("rulermod:"):
        return library.ruler_mod(int(src[9:]), k)
    if src == "pascal":
        return library.pascal(k)
    if src in library.NAMED:
        return library.NAMED[src]()
    raise SystemExit("unknown sequence source %r" % src)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="autoseq", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["decide", "eval", "maxrun", "kernel", "guess"])
    ap.add_argument("arg")
    ap.add_argument("--seq", action="append", default=[], metavar="NAME=SOURCE")
    ap.add_argument("--base", type=int, default=2)
    ap.add_argument("--support", type=int, default=None)
    ap.add_argument("--letter", action="append", type=int, default=[])
    ap.add_argument("--members", type=int, default=0)
    ap.add_argument("-o", "--out")
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args(argv)
    k = a.base
    if a.cmd == "kernel":
        data = read_data(a.arg)
        print("depth  distinct  of  terms each   (%d terms, base %d)" % (len(data), k))
        for i, d, tot, m in kernel_profile(data, k, support=a.support or 16):
            print("%5d  %8d  %-6d %d" % (i, d, tot, m))
        return 0
    if a.cmd == "guess":
        s, info = AutSeq.guess(read_data(a.arg), k, support=a.support or 8)
        print(s, info)
        if a.out:
            json.dump(s.to_json(), open(a.out, "w"))
        return 0
    if a.cmd == "maxrun":
        name, src = a.arg.split("=", 1)
        s = load(src, k, a.support or 8)
        L, start = max_run(s, set(a.letter or [1]))
        print("longest run of %s in %s: %s%s" % (a.letter or [1], name, L, "" if start is None else " (first at n = %d)" % start))
        return 0
    ck = Checker(k, verbose=a.verbose)
    for item in a.seq:
        name, src = item.split("=", 1)
        ck.add_seq(name, load(src, k, a.support or 8))
    A = ck.compile(a.arg)
    if a.cmd == "decide":
        print("TRUE" if A.truth() else "FALSE")
        return 0
    print(A)
    if not A.vars:
        print("TRUE" if A.truth() else "FALSE")
    else:
        print("empty" if A.is_empty() else "finite" if A.is_finite() else "infinite", " witness:", A.witness())
        if len(A.vars) == 1:
            print("min", A.min(), " max", A.max())
            if a.members:
                print("members below %d: %s" % (a.members, A.members(a.members)))
    if a.out:
        json.dump(A.to_json(), open(a.out, "w"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
