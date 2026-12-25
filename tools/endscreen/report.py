"""Write holdouts/END_SCREENS.md from the results of run.py.

usage: python3 tools/endscreen/report.py REPEAT.jsonl SHADOW.jsonl SEALED.txt > holdouts/END_SCREENS.md

SEALED.txt is the output of sealed.cpp for the machines of the two tables of halting ends.

Repeating end: a stretch of visits up to the last one in which state and cells next to the end have period P, at least 3 periods and 32
visits long, and at least a quarter of all logged visits. Trivial: the period is 1 (every visit sees the same cells);
these are listed only where the machine can halt at that end and nowhere else.
Shadowing pair: at some width of 64 cells or more the two runs agree in at least 80% of the later half of the compared visits, and
neither the best control run nor either run against itself comes within 20 points of that.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.join(HERE, "..", "..", "holdouts")


def load(f):
    return [json.loads(x) for x in open(f)]


def halt_sides():
    """machine -> the ends where it can halt, from HALT_SIDE.md"""
    rows = re.findall(r"^\| `(\S+)` \| ([LR, ]+) \|", open(os.path.join(HOLD, "HALT_SIDE.md")).read(), re.M)
    return {m: s.split(", ") for m, s in rows}


def repeats(rec):
    """(end, widest window with a stretch, all stretches, end record) for the ends that repeat"""
    out = []
    for e in rec["ends"]:
        w = [x for x in e["windows"] if x.get("held", 0) * 4 >= x["logged"]]
        if w:
            out.append((e["end"], w[-1], w, e))
    return out


def shadows(rec, margin=0.2, least=0.8):
    """pairs judged at the widest width where they agree"""
    pairs = {}
    for p in rec["pairs"]:
        if p["cells"] >= 64 and p["late"] >= least:
            k = p["a"], p["b"], p["end"]
            if k not in pairs or pairs[k]["cells"] < p["cells"]:
                pairs[k] = p
    return [(p, max(p["self"], p["control"]) < p["late"] - margin) for p in pairs.values()]


def control(p):
    return f"{p['control']:.1%}" if p.get("control_run") else "no control"


def power(n):
    e = len(str(int(n))) - 1
    return f"10^{e}" if n == 10 ** e else f"{n:,}"


def name(rec, state):
    return " and ".join(f"`{m}`" for m, _ in rec["members"][state])


def row(m, end, w, all_w, e, side):
    ladder = ", ".join(f"{x['cells']}: {x['period']}" for x in all_w)
    return (f"| `{m}` | {end} | {side} | {ladder} | {w['held']:,} of {e['visits']:,} | {w['distinct']} | {w['deep']} | {w['since']:.1e} |")


def sealed(f):
    """rows (machine, end, halts for each number of cells kept) and how many ends never halted at the largest"""
    by = {}
    for x in map(str.split, open(f)):
        by.setdefault((x[0], x[1]), []).append(int(x[8]))
    rows = [f"| `{m}` | {e} | " + " | ".join(f"{h:,}" for h in hs) + " |" for (m, e), hs in sorted(by.items(), key=lambda t: (t[1][::-1], t[0]))]
    return rows, sum(hs[-1] == 0 for hs in by.values())


def main():
    rep, sha, sides = load(sys.argv[1]), load(sys.argv[2]), halt_sides()
    trivial, same, rows = 0, [], []
    for r in rep:
        for end, w, all_w, e in repeats(r):
            here = sides.get(r["machine"]) == [end]
            if max(x["period"] for x in all_w) == 1:
                trivial += 1
                if here:
                    same.append((-w["cells"], f"| `{r['machine']}` | {end} | {w['cells']} | {w['held']:,} of {e['visits']:,} | {w['since']:.1e} |"))
            else:
                rows.append((not here, -w["cells"], r["machine"], row(r["machine"], end, w, all_w, e, "**yes**" if here else "")))
    rows.sort()
    seal, safe = sealed(sys.argv[3])
    hits, alike, npairs = [], 0, 0
    for r in sha:
        n = len(r["members"])
        npairs += n * (n - 1)
        for p, hit in shadows(r):
            if hit:
                hits.append(f"| {name(r, p['a'])} | {name(r, p['b'])} | {p['end']} | {p['cells']} | {p['late']:.1%} | {p['overlap']:,} "
                            f"| {p['self']:.1%} | {control(p)} |")
            else:
                alike += 1
    text = open(os.path.join(HERE, "report.md.in")).read()
    for k, v in {
        "OPEN": len(rep), "REPSTEPS": power(min(r["steps"] for r in rep)), "REPEATS": len(rows), "REPMACH": len({r[2] for r in rows}),
        "TRIVIAL": trivial, "SAME": len(same), "SAMEROWS": "\n".join(x for _, x in sorted(same)), "HALTEND": sum(not r[0] for r in rows), "ROWS": "\n".join(r[3] for r in rows),
        "SETS": len(sha), "MEMBERS": sum(len(r["members"]) for r in sha), "SHASTEPS": power(sha[0]["steps"]), "PAIRS": npairs,
        "SEALED": len(seal), "SAFE": safe, "UNSAFE": len(seal) - safe, "SEALROWS": "\n".join(seal), "HITS": len(hits), "ALIKE": alike, "HITROWS": "\n".join(hits),
    }.items():
        text = text.replace(f"@{k}@", str(v))
    print(text, end="")


if __name__ == "__main__":
    main()
