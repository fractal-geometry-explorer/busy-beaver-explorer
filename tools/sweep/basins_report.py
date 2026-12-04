"""Summarise basins.py outputs into a Markdown table (BASINS.md) and one compact JSON.

usage: python3 tools/sweep/basins_report.py DIR [--md OUT.md] [--json OUT.json]
"""
import collections
import glob
import json
import os
import sys


def one(d):
    tot = collections.Counter()
    for s in d["shapes"]:
        tot.update(s["fates"])
    n = sum(tot.values())
    ss = d["shield_search"]
    refuted = [x for x in ss if x["result"].startswith("refuted")]
    rkeys = {(x["T"], x["q"], x.get("D", 0)) for x in refuted}
    cand = [x for x in ss if x["result"].startswith("candidate shield") and (x["T"], x["q"], x.get("D", 0)) not in rkeys]
    paths = [len(x["path"]) for x in ss if "path" in x]
    longest = max((x for x in ss if "path" in x), key=lambda x: len(x["path"]), default=None)
    empt = [(s["shape"], e) for s in d["shapes"] for e in s["empty_classes"]]
    avoided = [(sh, e) for sh, e in empt if e["start_orbit_enters"] == 0]
    smallest = [h for s in d["shapes"] for h in s["smallest_halting"][:2]]
    slow = max(((h, n2) for s in d["shapes"] for h, n2 in s["slowest_halting"]), key=lambda t: t[1], default=None)
    return {
        "machine": d["machine"], "kind": d["kind"], "halt": d["halt"], "start": d["start"],
        "shapes": len(d["shapes"]), "grid": n, "fates": dict(tot),
        "halt_pct": round(100.0 * tot.get("halt", 0) / n, 2) if n else 0,
        "cycle_pct": round(100.0 * tot.get("cycle", 0) / n, 2) if n else 0,
        "smallest_halting": smallest[:4], "slowest_halting": slow,
        "empty_classes": len(empt), "empty_avoided_by_start": [f"{sh} {e['slot']}={e['r']} mod {e['q']}" for sh, e in avoided][:6],
        "shield": [(x["T"], x["q"], x.get("D", 0), x["result"]) for x in cand],
        "refuted": len(refuted),
        "configs": len(ss), "doorway_path_lengths": paths,
        "longest_abstract_route": longest["path"] if longest else None,
        "longest_route_at": (longest["T"], longest["q"], longest.get("D", 0)) if longest else None,
    }


def main(a):
    src = a[0]
    md = json_out = None
    it = iter(a[1:])
    for x in it:
        if x == "--md":
            md = next(it)
        elif x == "--json":
            json_out = next(it)
    rows = [one(json.load(open(f))) for f in sorted(glob.glob(os.path.join(src, "m_*.json")))]
    lines = ["| machine | kind | halt case | grid | halt % | cycle % | smallest halting | slowest small halt (steps) | "
             "shield search | doorway route lengths |", "|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        sh = "; ".join(f"T={t} q={q} D={dd}: {res}" for t, q, dd, res in r["shield"]) or \
             f"none in {r['configs']} abstractions" + (f" ({r['refuted']} sampled candidate(s) refuted on recheck)" if r["refuted"] else "")
        slow = f"{r['slowest_halting'][0]} ({r['slowest_halting'][1]})" if r["slowest_halting"] else "-"
        pl = r["doorway_path_lengths"]
        lines.append(f"| `{r['machine']}` | {r['kind']} | {r['halt']} | {r['grid']} | {r['halt_pct']} | {r['cycle_pct']} | "
                     f"{', '.join('`%s`' % s for s in r['smallest_halting'][:2])} | {slow} | {sh} | "
                     f"{min(pl) if pl else '-'}..{max(pl) if pl else '-'} |")
    text = "\n".join(lines) + "\n"
    if md:
        open(md, "w").write(text)
    else:
        print(text)
    if json_out:
        json.dump(rows, open(json_out, "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1:])
