#!/usr/bin/env python3
"""Check the theorems of Runs.lean, each in its own Lean process with compiled code loaded, several at a time.

usage: . /etc/profile.d/lean.sh; python3 tools/lean/far/check.py [--runs Runs.lean] [--jobs 4] [--limit SECONDS] [--redo] [MACHINE...]

Each theorem is checked exactly as it stands in Runs.lean, after the lines above the first theorem. The results go to results.csv
(machine, cells in a block or "tree B CAP" or "sym K MIRRORED ROUNDS" or "flat SIZE", exponent, seconds, ok); a theorem that is already there with "ok" is skipped unless --redo is given.
A theorem with no_halt_sym can need up to 8 GB of memory; use --jobs 2 for those on a machine with 16 GB.
(machine, cells in a block or "tree B CAP" or "sym K MIRRORED ROUNDS", exponent, seconds, ok); a theorem that is already there with "ok" is skipped unless --redo is given.
A theorem with no_halt_sym can need up to 6 GB of memory; use --jobs 2 for those on a machine with 16 GB.
`--runs Chunks.lean` does the same for the runs on chunks of 16 cells (no_halt_chunk) and writes chunks.csv; they take 5 to 20 minutes each, so give
--limit 3000 and --jobs 2 or 3.
Lean can also check Runs.lean in one go (tools/lean/check_native.sh tools/lean/far Far.lean Runs.lean), one theorem after the other.
"""
import argparse, csv, os, re, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "results.csv")
# "no_halt K", "no_halt_tree B CAP", "no_halt_sym K MIRRORED ROUNDS" or "no_halt_flat SIZE"
THM = re.compile(r'^theorem «(.+?)» : NoHalt "\1" (\d+) := no_halt( \d+|_tree \d+ \d+|_sym \d+ (?:true|false) \d+|_flat \d+) \(by native_decide\)$', re.M)
# "no_halt K", "no_halt_tree B CAP" or "no_halt_sym K MIRRORED ROUNDS"
THM = re.compile(r'^theorem «(.+?)» : NoHalt "\1" (\d+) := no_halt( \d+|_tree \d+ \d+|_sym \d+ (?:true|false) \d+|_chunk) \(by native_decide\)$', re.M)


def read_results():
    if not os.path.exists(OUT):
        return {}
    return {r["machine"]: r for r in csv.DictReader(open(OUT))}


def write_results(res, order):
    with open(OUT + ".tmp", "w", newline="") as f:
        w = csv.DictWriter(f, ["machine", "K", "e", "seconds", "result"], lineterminator="\n")
        w.writeheader()
        w.writerows(res[m] for m in order if m in res)
    os.replace(OUT + ".tmp", OUT)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", default="Runs.lean")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--limit", type=float, default=2400)
    ap.add_argument("--redo", action="store_true")
    ap.add_argument("machines", nargs="*")
    a = ap.parse_args()
    global OUT
    if a.runs == "Chunks.lean":
        OUT = os.path.join(HERE, "chunks.csv")
    text = open(os.path.join(HERE, a.runs)).read()
    head = text[:text.index("\ntheorem ")]
    todo = [(m.group(0), m.group(1), m.group(3).lstrip("_ "), m.group(2)) for m in THM.finditer(text)]
    assert len(todo) == text.count("\ntheorem "), "a theorem of the file does not have the expected form"
    order = [t[1] for t in todo]
    res = {} if a.redo and not a.machines else read_results()
    res = {m: r for m, r in res.items() if (m, r["K"], r["e"]) in {t[1:] for t in todo}}
    if a.machines:
        todo = [t for t in todo if t[1] in a.machines]
    if not a.redo:
        todo = [t for t in todo if res.get(t[1], {}).get("result") != "ok"]
    subprocess.run([os.path.join(HERE, "..", "check_native.sh"), HERE, "Far.lean"], check=True, stdout=subprocess.DEVNULL)
    lean = shutil.which("lean")
    lib = os.environ.get("LEANLIB") or os.path.join(subprocess.check_output([lean, "--print-prefix"], text=True).strip(), "lib", "lean")
    env = dict(os.environ, LEAN_PATH=":".join([lib, os.path.join(HERE, "..", "out"), os.path.join(HERE, "out")]))
    tmp = tempfile.mkdtemp()

    def one(t):
        thm, m, K, e = t
        f = os.path.join(tmp, m + ".lean")
        with open(f, "w") as h:
            h.write(head + "\n" + thm + "\n\nend Far\n")
        t0 = time.time()
        try:
            p = subprocess.run([lean, "--load-dynlib=" + os.path.join(HERE, "out", "native", "lib.so"), f], env=env,
                               capture_output=True, text=True, timeout=a.limit)
            r = "ok" if p.returncode == 0 and not p.stdout.strip() else "failed"
            if r == "failed":
                print(m, p.stdout[:500], p.stderr[:500], file=sys.stderr)
        except subprocess.TimeoutExpired:
            r = "timeout"
        return dict(machine=m, K=K, e=e, seconds=round(time.time() - t0, 1), result=r)

    with ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(one, todo):
            res[r["machine"]] = r
            write_results(res, order)
            print(*r.values(), flush=True)
    shutil.rmtree(tmp)
    bad = [m for m in order if res.get(m, {}).get("result") != "ok"]
    print(f"{len(order) - len(bad)} of {len(order)} theorems checked")
    sys.exit(bool(bad) and not a.machines)


if __name__ == "__main__":
    main()
