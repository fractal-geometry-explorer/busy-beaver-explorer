"""report.py: write the tables of README.md from least_touched.json, depth-1e12.tsv and bgwords.json.

usage: python3 holdouts/least-touched-audit/report.py      (rewrites the part of README.md between the two
                                                           "tables" marker lines)
"""
import csv
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
BEGIN, END = "<!-- tables: begin (written by report.py) -->", "<!-- tables: end -->"


def main():
    lt = json.load(open(os.path.join(HERE, "least_touched.json")))
    bg = json.load(open(os.path.join(HERE, "bgwords.json")))
    with open(os.path.join(HERE, "depth-1e12.tsv")) as f:
        depth = {r["machine"]: r for r in csv.DictReader(f, delimiter="\t")}
    out = [BEGIN, "", "### The 70 least-touched machines without a family", "",
           "Deepest run before: the largest step count found in `accel_runs.json`, the negative-results matrix and the "
           "machine's own no-halt claims (log10). After: with the direct runs of this audit.", "",
           "| machine | group | commits | README bytes | route | deepest run before | after |", "|---|---|---|---|---|---|---|"]
    for r in lt["no_family"]:
        d = depth.get(r["machine"])
        after = max(r["deepest_log10"], float(d["log10_steps"])) if d else r["deepest_log10"]
        out.append(f"| `{r['machine']}` | {r['family']} | {r['commits']} | {r['readme_bytes']:,} | {r['route'] or ''} | "
                   f"10^{r['deepest_log10']:.1f} | {'**10^%.1f**' % after if d else '10^%.1f' % after} |")
    out += ["", "### Direct runs to 10^12 steps", "",
            "| machine | steps run | result | 1s on the tape | cells visited (rounded up to 8) | seconds |", "|---|---|---|---|---|---|"]
    for m, d in depth.items():
        out.append(f"| `{m}` | {int(d['steps']):,} | {'no halt' if d['result'] == 'open' else d['result']} | "
                   f"{int(d['ones']):,} | {int(d['cells']):,} | {d['seconds']} |")
    out += ["", "### Background words shared with ranked families", "",
            "| words | machines without a family | ranked families with the same words |", "|---|---|---|"]
    for g in bg["join"]:
        fams = ", ".join(f"{k} ({v})" for k, v in sorted(g["families"].items()))
        out.append(f"| {' '.join('`%s`' % w for w in g['signature'])} | {'<br>'.join('`%s`' % m for m in g['no_family'])} | {fams} |")
    out += ["", "### Background words shared only by machines without a family", "",
            "| words | machines | table sets |", "|---|---|---|"]
    for g in bg["new"]:
        out.append(f"| {' '.join('`%s`' % w for w in g['signature'])} | {'<br>'.join('`%s`' % m for m in g['no_family'])} | "
                   f"{', '.join(str(t) for t in g['table_sets'])} |")
    out += ["", END]
    p = os.path.join(HERE, "README.md")
    t = open(p).read()
    a, b = t.index(BEGIN), t.index(END) + len(END)
    open(p, "w").write(t[:a] + "\n".join(out) + t[b:])


if __name__ == "__main__":
    main()
