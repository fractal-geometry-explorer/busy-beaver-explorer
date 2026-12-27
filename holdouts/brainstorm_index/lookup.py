#!/usr/bin/env python3
"""Has this been tried? Look a machine or an idea up in the brainstorm index before starting work on it.

    python3 holdouts/brainstorm_index/lookup.py 1RB0LD_1LC1RE          # a machine name or its start
    python3 holdouts/brainstorm_index/lookup.py residue invariant F05  # words
    python3 holdouts/brainstorm_index/lookup.py dec14-10               # one item in full

Prints the brainstorm items that match (newest first) with what became of each, the result notes filed as
negative for the same machines, and the machine's row counts in the negative-results matrix.
"""
import json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import build  # noqa: E402


def show(r, full=False):
    flag = "  NEGATIVE" if r["negative"] else ""
    print(f"{r['id']}  [{r['state']}, {r['how']}]{flag}  {r['title']}")
    for e in r["evidence"]:
        where = ", ".join("#%d" % n for n in e["prs"]) or ("waiting" if e["waiting"] else "not in landed table")
        print(f"    patch {e['patch']} ({where}): {e['says']}")
    th = r.get("thread")
    if th:
        prs = " " + ", ".join("#%d" % n for n in th.get("prs", [])) if th.get("prs") else ""
        print(f"    thread \"{th['title']}\" ({th['state']}){prs}: {th.get('result', '')}")
    if not r["evidence"] or full:
        for s in r["similar"]:
            what = "patch " + s["patch"] if "patch" in s else s["date"] + " note " + s["note"]
            prs = ", ".join("#%d" % n for n in s["prs"])
            print(f"    similar {s['score']}: {what} ({prs}): {s['says'][:200]}")
    if r["decided_now"]:
        for m, v in r["decided_now"].items():
            print(f"    decided since: {m} {v}")
    if r["same_idea"]:
        print("    same idea: " + ", ".join(o["id"] for o in r["same_idea"]))
    if full:
        print("    machines: " + ", ".join(r["machines"] + r["machines_by_prefix"]))
        print("    list: " + r["file"] + ", item " + str(r["n"]))


def main():
    args = sys.argv[1:]
    if not args:
        print(__doc__); return 1
    out, patches, recent, prs = build.compute()
    if len(args) == 1 and re.fullmatch(r"[a-z]{3}\d\d[ab]?-\d\d", args[0]):
        hits = [r for r in out if r["id"] == args[0]]
        for r in hits:
            show(r, full=True)
        return 0 if hits else 1
    machine = len(args) == 1 and re.fullmatch(r"1R[A-F][01-][LR-][A-F-](_[01LRA-F-]*)*", args[0])
    if machine:
        pre = args[0]
        hits = [r for r in out if any(m.startswith(pre) for m in r["machines"] + r["machines_by_prefix"])]
        names = sorted({m for r in hits for m in r["machines"] + r["machines_by_prefix"] if m.startswith(pre)})
    else:
        words = [w.lower() for w in args]
        items = {i["id"]: i for i in json.load(open(os.path.join(build.HERE, "items.json")))}

        def text(r):
            return (items[r["id"]]["text"] + " " + " ".join(e["says"] for e in r["evidence"]) + " "
                    + (r.get("thread") or {}).get("title", "")).lower()
        hits = [r for r in out if all(w in text(r) for w in words)]
        names = []
    hits.sort(key=lambda r: (r["date"], r["n"]), reverse=True)
    print(f"{len(hits)} brainstorm items match\n")
    for r in hits:
        show(r)
    if machine:
        negs = [x for x in recent if x["negative"] and any(m.startswith(pre) for m in x["machines"])]
        if negs:
            print(f"\n{len(negs)} result notes that read as negative for these machines:")
            for x in negs:
                print(f"  {x['date']} [{x['kind']}] {x['title']}  ({', '.join('#%d' % n for n in x['prs'])})")
        neg = json.load(open(os.path.join(build.ROOT, "pages", "holdouts", "negative-results.json")))["machines"]
        for m in names:
            rows = neg.get(m, {}).get("r", {})
            if rows:
                by = {}
                for tech, (cls, _d) in rows.items():
                    by.setdefault(cls, []).append(tech)
                print(f"\nnegative-results matrix, {m}: " + "; ".join(f"{c}: {', '.join(sorted(t))}"
                                                                      for c, t in sorted(by.items())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
