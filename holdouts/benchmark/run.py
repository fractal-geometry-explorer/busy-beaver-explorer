#!/usr/bin/env python3
"""Run a decider on the positive-control benchmark (decided.json) and score it per method class.

The decider is any command; {tm} is replaced by the machine (standard text format, '---' for the halting
transition) and {id} by its bbchallenge id (empty if it has none). Its output is read as follows: a line
"result X" wins; otherwise the last line that starts with one of the words below. Case does not matter.
    NONHALT..., INFINITE, NEVER_HALTS, DOES NOT HALT       -> the decider says: never halts
    HALT, HALTS, HALTED, HALTING                          -> the decider says: halts
    UNKNOWN, LIMIT, TIMEOUT, UNDECIDED, anything else     -> no verdict
A timeout or a crash counts as no verdict. A verdict that disagrees with the proved one is WRONG: the
run exits with status 2 and the tool must not be used on the open machines until that is explained.

Examples
  python3 holdouts/benchmark/run.py --cmd './ngramcps {tm} 4 -m 2000000' --timeout 60
  python3 holdouts/benchmark/run.py --cmd 'python3 mytool.py {tm}' --target N4 --jobs 8
  python3 holdouts/benchmark/run.py --selftest

--target CLASS[,CLASS] is the gate: the run passes only if the decider closes at least --need machines
(default 1) of those classes and has no wrong verdict. A sweep meant for a class of open machines should pass the
gate on that class first (see README.md).
"""
import argparse, json, os, re, shlex, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
NONH = re.compile(r"(non[-_ ]?halt\w*|infinite|never[-_ ]halts|does not halt)\b", re.I)
HALT = re.compile(r"(halt|halts|halted|halting)\b", re.I)
NONE = re.compile(r"(unknown|limit|timeout|undecided|overflow)\b", re.I)


def classify(word):
    if NONH.match(word):
        return "nonhalting"
    if HALT.match(word):
        return "halts"
    return None


def parse(out):
    """'result X' (or 'verdict X') anywhere wins; else the last line that starts with a verdict word."""
    lines = [l.strip() for l in out.splitlines() if l.strip()]
    for l in lines:
        m = re.match(r"(result|verdict)\s*[:=]?\s*(.+)", l, re.I)
        if m:
            return classify(m.group(2))
    for l in reversed(lines):
        if NONH.match(l) or HALT.match(l) or NONE.match(l):
            return classify(l)
    return None


def run_one(cmd, r, timeout):
    c = cmd.replace("{tm}", shlex.quote(r["machine"])).replace("{id}", str(r["id"] or ""))
    t0 = time.time()
    try:
        p = subprocess.run(c, shell=True, capture_output=True, text=True, timeout=timeout)
        out, status = p.stdout, ("ok" if p.returncode == 0 else f"exit {p.returncode}")
    except subprocess.TimeoutExpired as e:
        out, status = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), "timeout"
    said = parse(out) if status in ("ok",) or status.startswith("exit") else None
    if status == "timeout":
        said = None
    return dict(machine=r["machine"], method=r["method"], verdict=r["verdict"], said=said,
                outcome=("closed" if said == r["verdict"] else "WRONG" if said else "open"),
                status=status, seconds=round(time.time() - t0, 2))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cmd", help="decider command with {tm} (and optionally {id})")
    ap.add_argument("--timeout", type=float, default=60.0, help="seconds per machine (default 60)")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--method", help="only these classes, comma-separated (H1,N2,...)")
    ap.add_argument("--verdict", choices=["halts", "nonhalting"], help="only machines with this verdict")
    ap.add_argument("--on608", action="store_true", help="only machines on the 608 list")
    ap.add_argument("--machines", help="file with one machine per line to restrict to")
    ap.add_argument("--target", help="gate classes, comma-separated")
    ap.add_argument("--need", type=int, default=1, help="machines of the target classes that must close (default 1)")
    ap.add_argument("--save", help="write per-machine results to this JSON file")
    ap.add_argument("--bench", default=os.path.join(HERE, "decided.json"))
    ap.add_argument("--selftest", action="store_true", help="check the harness with an oracle and a liar")
    a = ap.parse_args()

    bench = json.load(open(a.bench))
    rows = bench["machines"]
    if a.method:
        keep = set(a.method.split(","))
        rows = [r for r in rows if r["method"] in keep]
    if a.verdict:
        rows = [r for r in rows if r["verdict"] == a.verdict]
    if a.on608:
        rows = [r for r in rows if r["on_608"]]
    if a.machines:
        keep = set(open(a.machines).read().split())
        rows = [r for r in rows if r["machine"] in keep]

    if a.selftest:
        return selftest(bench)
    if not a.cmd:
        ap.error("--cmd is required (or --selftest)")

    with ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(lambda r: run_one(a.cmd, r, a.timeout), rows))
    return report(res, a.target, a.need, a.save, a.cmd)


def report(res, target, need, save, cmd):
    by = {}
    for x in res:
        d = by.setdefault(x["method"], dict(n=0, closed=0, WRONG=0, open=0, timeout=0))
        d["n"] += 1
        d[x["outcome"]] += 1
        d["timeout"] += x["status"] == "timeout"
    print(f"{'class':6} {'machines':>8} {'closed':>7} {'WRONG':>6} {'open':>6} {'timeouts':>9}")
    for k in sorted(by):
        d = by[k]
        print(f"{k:6} {d['n']:8} {d['closed']:7} {d['WRONG']:6} {d['open']:6} {d['timeout']:9}")
    tot = {f: sum(d[f] for d in by.values()) for f in ("n", "closed", "WRONG", "open", "timeout")}
    print(f"{'all':6} {tot['n']:8} {tot['closed']:7} {tot['WRONG']:6} {tot['open']:6} {tot['timeout']:9}")
    for x in res:
        if x["outcome"] == "closed":
            print(f"  closed {x['method']} {x['verdict']:10} {x['machine']}")
    for x in res:
        if x["outcome"] == "WRONG":
            print(f"  WRONG  {x['method']} proved {x['verdict']}, decider said {x['said']}: {x['machine']}")
    if save:
        json.dump(dict(cmd=cmd, when=time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime()), summary=by, results=res),
                  open(save, "w"), indent=1)
    rc = 0
    if tot["WRONG"]:
        print("FAIL: the decider contradicts a proved verdict.")
        rc = 2
    if target:
        t = set(target.split(","))
        got = sum(1 for x in res if x["method"] in t and x["outcome"] == "closed")
        ok = got >= need and not tot["WRONG"]
        print(f"gate {target}: closed {got} (need {need}) -> {'PASS' if ok else 'FAIL'}")
        rc = rc or (0 if ok else 1)
    return rc


def selftest(bench):
    rows = bench["machines"]
    oracle = {r["machine"]: r["verdict"] for r in rows}
    tmp = "/tmp/bench_selftest.json"
    json.dump(oracle, open(tmp, "w"))
    py = sys.executable
    good = f"{py} -c \"import json,sys; print('result', {{'halts':'HALT','nonhalting':'NONHALT'}}[json.load(open('{tmp}'))[sys.argv[1]]])\" {{tm}}"
    liar = f"{py} -c \"import json,sys; print('HALTS' if json.load(open('{tmp}'))[sys.argv[1]]=='nonhalting' else 'unknown')\" {{tm}}"
    sub = rows[:12]
    r1 = [run_one(good, r, 30) for r in sub]
    r2 = [run_one(liar, r, 30) for r in sub]
    ok1 = all(x["outcome"] == "closed" for x in r1)
    ok2 = all((x["outcome"] == "WRONG") == (x["verdict"] == "nonhalting") for x in r2)
    for s, v in [("result NONHALT", "nonhalting"), ("configs 12\nresult UNKNOWN", None), ("foo\nHalts after 5 steps", "halts"), ("no halt in the first 10 steps", None),
                 ("HALTED after 7 steps", "halts"), ("DOES NOT HALT: cycle", "nonhalting"), ("OVERFLOW", None),
                 ("never_halts", "nonhalting"), ("", None), ("Non-halting (proved)", "nonhalting")]:
        assert parse(s) == v, (s, parse(s), v)
    print("oracle closes all:", ok1, "| liar flagged on every nonhalting machine:", ok2)
    return 0 if ok1 and ok2 else 1


if __name__ == "__main__":
    sys.exit(main())
