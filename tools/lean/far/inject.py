#!/usr/bin/env python3
"""Write the bounds of results.csv, chunks.csv and shared.csv into the status.json of each machine: one claim, and the bound among the facts of the explainer.

usage: python3 tools/lean/far/inject.py          (from the root of the repository; then holdouts/build_pages.py MACHINE...)

Only theorems with result "ok" count, and only where no other claim proved in Lean reaches as far. Running it again changes nothing; it prints the machines it changed. If a status.json conflicts
in a merge, take the other side and run this again.
"""
import csv, json, math, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..", "..")
WHERE = "<code>tools/lean/far/Runs.lean</code>, <code>tools/lean/TM/CarryRun.lean</code>"
WHERE_TREE = "<code>tools/lean/far/Runs.lean</code>, <code>tools/lean/TM/Memo.lean</code>"
WHERE_SYM = "<code>tools/lean/far/Runs.lean</code>, <code>tools/lean/TM/SymFact.lean</code>, <code>tools/lean/TM/SymRun.lean</code>"
WHERE_FLAT = "<code>tools/lean/far/Runs.lean</code>, <code>tools/lean/TM/FlatRun.lean</code>"
WHERE_SHARED = "<code>tools/lean/far/SharedRuns.lean</code>, <code>tools/lean/TM/SharedTape.lean</code>"
WHERE_CHUNK = "<code>tools/lean/far/Chunks.lean</code>, <code>tools/lean/TM/ChunkRun.lean</code>"


def claim(r):
    if r["K"].startswith("shared"):
        return {
            "level": "native",
            "title": f"No halt in the first 10<sup>{r['e']}</sup> steps",
            "text": "A run that remembers every crossing. The tape is cut into blocks of "
                    f"{r['K'].split()[1]} cells, and the blocks are joined in pairs, pairs of pairs and so on; equal stretches are stored once. "
                    "When the head meets a stretch again in the same state, what happens there is looked up, so tape that hardly changes "
                    "costs almost nothing. The theorem holds for any machine. Evaluated by compiled code. It says nothing about later steps.",
            "where": WHERE_SHARED,
        }
    if r["K"] == "chunk":
        return {
            "level": "native",
            "title": f"No halt in the first 10<sup>{r['e']}</sup> steps",
            "text": "A run on chunks of 16 cells, each crossed by one look at a table of what the head does in every possible chunk. Lean makes "
                    "the table itself by following the machine cell by cell, and the theorem holds for any machine. Evaluated by compiled "
                    "code. It says nothing about later steps.",
            "where": WHERE_CHUNK,
        }
    if r["K"].startswith("sym"):
        return {
            "level": "native",
            "title": f"No halt in the first 10<sup>{r['e']}</sup> steps",
            "text": "A run that keeps the lengths of long runs of equal blocks as unknowns. What the head does between two visits of the same "
                    "place is worked out once, for all lengths that meet its conditions, and used again whenever they are met; a pattern that "
                    f"only changes the lengths by fixed amounts is taken as many times as it fits in one step. Blocks of {r['K'].split()[1]} cells. "
                    "Every such rule carries its proof, and the theorem holds for any machine. Evaluated by compiled code. It says nothing "
                    "about later steps.",
            "where": WHERE_SYM,
        }
    if r["K"].startswith("flat"):
        return {
            "level": "native",
            "title": f"No halt in the first 10<sup>{r['e']}</sup> steps",
            "text": "A run on blocks of 12 cells in one array, changed in place, about 10<sup>9</sup> steps a second. Every move comes from a table that "
                    "Lean checks, and the theorem that such a run stands for the machine's own steps holds for any machine. Evaluated by "
                    "compiled code. It says nothing about later steps.",
            "where": WHERE_FLAT,
        }
    if r["K"].startswith("tree"):
        return {
            "level": "native",
            "title": f"No halt in the first 10<sup>{r['e']}</sup> steps",
            "text": "A run that remembers what the head does in each part of the tape it has met before. The tape is a tree of blocks of "
                    f"{r['K'].split()[1]} cells, so counters inside counters are crossed one digit at a time. Every remembered run carries "
                    "its proof, and the theorem holds for any machine. Evaluated by compiled code. It says nothing about later steps.",
            "where": WHERE_TREE,
        }
    return {
        "level": "native",
        "title": f"No halt in the first 10<sup>{r['e']}</sup> steps",
        "text": f"A run on blocks of {r['K']} cells that takes the block behind the head along and crosses equal blocks in one move. "
                "Every move comes from a table that Lean checks, and the theorem that such a run stands for the machine's own steps holds "
                "for any machine. Evaluated by compiled code. It says nothing about later steps.",
        "where": WHERE,
    }


def reach(c):
    """The exponent x of a Lean claim "No halt in the first 10^x steps" (or 2^x, or a plain number), else 0."""
    if c["level"] not in ("native", "kernel") or "o halt in the first" not in c["title"]:
        return 0
    num = lambda s: float(s.replace(",", ""))
    t = c["title"]
    return max([num(x) for x in re.findall(r"10<sup>([\d,.]+)</sup> steps", t)] +
               [num(x) * math.log10(2) for x in re.findall(r"(?<!\d)2<sup>([\d,.]+)</sup> steps", t)] +
               [math.log10(num(x)) for x in re.findall(r"(\d[\d,]+) steps", t)] + [0])


def inject(j, r):
    c = [x for x in j["claims"] if x.get("where") not in (WHERE, WHERE_TREE, WHERE_SYM, WHERE_FLAT, WHERE_CHUNK, WHERE_SHARED)]
    if max(map(reach, c)) >= int(r["e"]):
        j["claims"] = c
        return
    i = next(k for k, x in enumerate(c) if x["level"] == "native" and x["title"] == "No halt in the first 10<sup>7</sup> steps")
    j["claims"] = c[:i + 1] + [claim(r)] + c[i + 1:]
    for f in j.get("explainer", {}).get("facts", []):
        if f["level"] == "native" and re.match(r"10<sup>\d+</sup>( steps)?$", f["value"]) and f["text"].startswith("No halt, proved in Lean"):
            f["value"] = f"10<sup>{r['e']}</sup> steps"


def main():
    rows = {r["machine"]: r for r in csv.DictReader(open(os.path.join(HERE, "results.csv")))}
    for r in [*csv.DictReader(open(os.path.join(HERE, "chunks.csv"))), *csv.DictReader(open(os.path.join(HERE, "shared.csv")))]:
        if r["result"] == "ok" and int(r["e"]) > int(rows.get(r["machine"], {"e": 0})["e"]):
            rows[r["machine"]] = r
    for r in rows.values():
        p = os.path.join(ROOT, "holdouts", r["machine"], "status.json")
        if r["result"] != "ok" or not os.path.exists(p):
            continue
        old = open(p, encoding="utf-8").read()
        j = json.loads(old)
        if j.get("decision") != "open":
            continue
        inject(j, r)
        new = json.dumps(j, ensure_ascii=old.isascii(), indent=1) + ("\n" if old.endswith("\n") else "")
        if new != old:
            open(p, "w", encoding="utf-8").write(new)
            print(r["machine"])


if __name__ == "__main__":
    main()
