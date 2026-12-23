#!/usr/bin/env python3
"""Parse every brainstorm / leads list in lists/ into items.json.

Each list is a copy of the note a brainstorm thread wrote (the originals are in the project's shared folder, see
README.md). An item is a numbered paragraph ("12. ...") or a table row ("| 12 | ... |").

Usage: python3 holdouts/brainstorm_index/extract.py
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LISTS = [  # id, file, label as threads and patches cite it, expected item count
    ("nov16", "2026-11-16-next-phase-plan.md", "next-phase-plan (16 Nov)", 8),
    ("nov22a", "2026-11-22-leads-30.md", "leads-30 (22 Nov)", 30),
    ("nov22b", "2026-11-22-leads-50.md", "leads-50 (22 Nov)", 50),
    ("nov24", "2026-11-24-next-30.md", "next-30 (24 Nov)", 30),
    ("dec04", "2026-12-04-next-30.md", "next-30 (4 Dec)", 30),
    ("dec05", "2026-12-05-leads-50.md", "leads-50 (5 Dec)", 50),
    ("dec06", "2026-12-06-leads-50.md", "leads-50 (6 Dec)", 50),
    ("dec07", "2026-12-07-leads-50.md", "leads-50 (7 Dec)", 50),
    ("dec08", "2026-12-08-brainstorm-20.md", "brainstorm-20 (8 Dec)", 20),
    ("dec09", "2026-12-09-brainstorm-20.md", "brainstorm-20 (9 Dec)", 20),
    ("dec14", "2026-12-14-brainstorm-50.md", "brainstorm-50 (14 Dec)", 50),
    ("dec21", "2026-12-21-brainstorm-30.md", "brainstorm-30 (21 Dec)", 30),
    ("dec23", "2026-12-23-brainstorm-50.md", "brainstorm-50 (23 Dec)", 50),
]
TNF = re.compile(r"(?:[01-][LR-][A-F-]){2}(?:_(?:[01-][LR-][A-F-]){2}){5}")
PREFIX = re.compile(r"(?<![0-9A-Za-z_-])1R[A-F][01-][LR-][A-F-](?:_(?:[01-][LR-][A-F-]){2}){0,4}(?![0-9A-Za-z-]|_[01-])")


def all_machines():
    with open(os.path.join(HERE, "..", "negative_results", "BB6_holdouts_608.txt")) as f:
        return [l.split()[-1] for l in f if TNF.search(l)]


def machines_in(text, names):
    """Full names written in the text, then the machines of the 608 list that a shortened prefix stands for."""
    full, seen = [], set()
    for m in TNF.findall(text):
        if m not in seen:
            seen.add(m); full.append(m)
    rest = TNF.sub(" ", text)
    by_prefix = []
    for p in dict.fromkeys(PREFIX.findall(rest)):
        if len(p) < 13:      # at least two rows, else the prefix names dozens of machines
            continue
        hits = [n for n in names if n.startswith(p)]
        if 1 <= len(hits) <= 4:
            by_prefix += [h for h in hits if h not in seen and h not in by_prefix]
    return full, by_prefix


def clean(s):
    s = re.sub(r"\s+", " ", s).strip()
    return s


def title_of(body, cell=None):
    b = (cell or body).lstrip("★ ").strip()
    m = re.search(r"\*\*(.+?)\*\*", b)
    parts = re.split(r"(?<=[a-z\)`0-9\]-])[.:·;] ", b.replace("**", ""))
    if m and m.start() < 160 and not (m.start() > 0 and len(m.group(1)) < 40):
        t = m.group(1)
    else:
        t = parts[0]
        k = 1
        while len(re.sub(r"[^a-z]", "", TNF.sub("", t))) < 25 and k < len(parts):   # a bare machine name is not a title
            t += ": " + parts[k]; k += 1
    t = TNF.sub(lambda m: "`" + m.group(0) + "`", t.replace("`", ""))
    t = clean(t).rstrip(".:")
    if len(t) > 170:
        t = t[:167].rsplit(" ", 1)[0] + "..."
    return t


def parse(path):
    items, section, cur, header = [], "", None, []
    for line in open(path, encoding="utf-8"):
        line = line.rstrip("\n")
        if line.startswith("#"):
            if cur: items.append(cur); cur = None
            section = clean(line.lstrip("# "))
            continue
        if re.match(r"^\|\s*#\s*\|", line):
            header = [clean(c).lower() for c in line.strip().strip("|").split("|")[1:]]
            continue
        m = re.match(r"^\|\s*(\d+)\s*\|(.*)\|\s*$", line)
        if m:
            if cur: items.append(cur); cur = None
            cells = [clean(c) for c in m.group(2).split("|")]
            idea = next((c for c, h in zip(cells, header) if h in ("idea", "what")), None)
            items.append({"n": int(m.group(1)), "section": section, "body": " · ".join(c for c in cells if c),
                          "cell": idea})
            continue
        m = re.match(r"^ {0,3}(\d+)\. +(.*)$", line)
        if m:
            if cur: items.append(cur)
            cur = {"n": int(m.group(1)), "section": section, "body": m.group(2)}
            continue
        if cur is not None:
            if line.strip() == "" or line.startswith("---"):
                items.append(cur); cur = None
            else:
                cur["body"] += " " + line.strip()
    if cur: items.append(cur)
    return items


def main():
    names = all_machines()
    out, bad = [], 0
    for lid, fn, label, expect in LISTS:
        raw = parse(os.path.join(HERE, "lists", fn))
        # a list's items are numbered 1..N once; later numbered paragraphs ("top picks", "suggested order") are not items
        seen, items = set(), []
        for it in raw:
            if it["n"] in seen or it["n"] != len(seen) + 1:
                continue
            seen.add(it["n"]); items.append(it)
        if len(items) != expect:
            print(f"!! {fn}: {len(items)} items, expected {expect}", file=sys.stderr); bad += 1
        for it in items:
            body = clean(it["body"])
            full, pre = machines_in(body, names)
            out.append({"id": f"{lid}-{it['n']:02d}", "list": lid, "list_label": label, "file": "lists/" + fn,
                        "date": fn[:10], "n": it["n"], "section": it["section"], "title": title_of(body, it.get("cell")),
                        "starred": "★" in body[:4], "machines": full, "machines_by_prefix": pre, "text": body})
    with open(os.path.join(HERE, "items.json"), "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False); f.write("\n")
    print(f"{len(out)} items from {len(LISTS)} lists -> items.json")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
