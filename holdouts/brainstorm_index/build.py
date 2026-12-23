#!/usr/bin/env python3
"""Join every past brainstorm item with what became of it.

Reads
  items.json                    the 468 items of the 13 lists (written by extract.py)
  merge_train_descriptions.md   one line per patch handed to the merge train (copy of merge-train/incoming/README.md)
  merge_train_landed.md         which patch landed in which pull request (copy of merge-train/LANDED.md)
  merge_train_waiting.txt       patches still waiting when the copies were taken
  pr_dates.json                 pull request -> merge date and title (from git log, see --refresh)
  threads.json                  hand-kept: item -> thread title and state, for lists whose threads are recent
  ../recent.d/*.json            dated result notes
  ../*/status.json              each machine's present decision
  ../../pages/holdouts/negative-results.json   machine x technique matrix
and writes
  index.json            one record per item (only with --json)
  BRAINSTORM_INDEX.md   the readable index (in holdouts/)

How an item gets its outcome (the "how" column says which applies):
  cited    a merge-train patch names the item ("leads-50-20261206 item 26", "brainstorm-50-dec14 item 6")
  cited?   a patch says only "lead 41" or "item 15" with no list; the list is the one whose item N reads most
           like the patch, among lists written before the patch landed
  thread   threads.json names the thread that took the item
  similar  nothing cites the item; later result notes or patches on the same machines read like it (a guess)
  none     no later work found
The text match is TF-IDF cosine plus a bonus for shared machines. It is a finder, not a proof: "similar" rows say
where to look before repeating the work, not that the item was done.

Usage: python3 holdouts/brainstorm_index/build.py [--refresh] [--json] [--check]
  --refresh  first re-read git log for merge dates and copy the merge train's logs from the shared folder
  --json     also write index.json (one record per item; not committed)
"""
import collections, glob, json, math, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(HERE)
ROOT = os.path.dirname(HOLD)
TNF = re.compile(r"(?:[01-][LR-][A-F-]){2}(?:_(?:[01-][LR-][A-F-]){2}){5}")
SNAPSHOT = "2026-12-23"
NEG_KINDS = {"negative", "refutation", "correction"}
NEG_WORDS = re.compile(
    r"negative (result|answer)|\bnegative\b[:;,.]|-negative\b|does not (close|fit|exist|hold|transfer)|"
    r"do not (close|fit|exist|hold|transfer)|not (a )?closed|cannot exist|ruled out|none closes|"
    r"\bno (certificate|invariant|residue|obstruction|closed|finite|single)|\b0 of \d|\brefut|was stale|"
    r"not finite-state|fails? to (close|build)|\bnot an? (residue|parity|finite|invariant)", re.I)


def is_negative(text):
    """Does a patch description report a negative result? Thread titles and other patches' names are not evidence."""
    t = re.sub(r"thread \"[^\"]*\"", " ", text)
    t = re.sub(r"(?<=\s)[A-Za-z0-9_.+-]+\.patch\b", " ", t)
    return bool(NEG_WORDS.search(t))


STOP = set("""the and for that with this from are was were not but its has have had one two all any can will each per
which their then than into only also when what where there been both more most such over same about after before
between does did his her our out own via use used using run runs ran item items lead leads thread threads patch
commit main new adds added add machine machines holdout holdouts readme status json pages page lean check test
passes pass busy beaver explorer rebuilt regenerated entry recent section claim claims first step steps""".split())

LIST_HINTS = [  # how patches name a list -> list id; longest hints first
    ("leads-50-20261122", "nov22b"), ("leads-30-20261122", "nov22a"), ("leads-30", "nov22a"),
    ("next-30-20261124", "nov24"), ("next-30-20261204", "dec04"), ("next-30 item", "dec04"), ("next-30", "dec04"),
    ("leads-50-20261205", "dec05"), ("leads-50-20261206", "dec06"), ("leads-50-20261207", "dec07"),
    ("leads-50 1205", "dec05"), ("leads-50 1206", "dec06"), ("leads-50 1207", "dec07"),
    ("brainstorm-20-dec08", "dec08"), ("brainstorm-20-dec09", "dec09"), ("brainstorm-50-dec14", "dec14"),
    ("brainstorm-30-dec21", "dec21"), ("brainstorm-50-dec23", "dec23"),
    ("dec08", "dec08"), ("dec09", "dec09"), ("dec14", "dec14"), ("dec21", "dec21"), ("dec23", "dec23"),
    ("8 dec", "dec08"), ("9 dec", "dec09"), ("14 dec", "dec14"), ("21 dec", "dec21"), ("23 dec", "dec23"),
    ("7 dec", "dec07"), ("6 dec", "dec06"), ("5 dec", "dec05"), ("4 dec", "dec04"),
]
REF = re.compile(r"\b(?:lead|item)s? (\d+)((?:(?:,| and|, and) \d+)*)", re.I)


def toks(text):
    text = TNF.sub(" ", text.lower())
    return [w for w in re.findall(r"[a-z][a-z0-9-]{2,}|\d{3,}", text) if w not in STOP]


def refresh_prs():
    out = subprocess.run(["git", "log", "origin/main", "--format=%ad\t%s", "--date=short"], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout
    prs = {}
    for line in out.splitlines():
        d, s = line.split("\t", 1)
        m = re.search(r"\(#(\d+)\)\s*$", s) or re.match(r"Merge pull request #(\d+)", s)
        if m:
            prs[m.group(1)] = [d, re.sub(r"\s*\(#\d+\)\s*$", "", s)]
    old = {}
    p = os.path.join(HERE, "pr_dates.json")
    if os.path.exists(p):
        old = json.load(open(p))
    old.update(prs)
    with open(p, "w") as f:
        json.dump(dict(sorted(old.items(), key=lambda kv: int(kv[0]))), f, indent=0); f.write("\n")
    print(f"{len(old)} pull requests -> pr_dates.json")


def refresh_train(src="/mnt/project-files/merge-train"):
    """Copy the merge train's logs from the project's shared folder, when this runs where that folder exists."""
    if not os.path.isdir(src):
        print("no", src, "here: keeping the committed copies"); return
    import shutil
    shutil.copy(os.path.join(src, "incoming", "README.md"), os.path.join(HERE, "merge_train_descriptions.md"))
    shutil.copy(os.path.join(src, "LANDED.md"), os.path.join(HERE, "merge_train_landed.md"))
    names = sorted(os.path.basename(p) for p in glob.glob(os.path.join(src, "incoming", "*.patch")))
    with open(os.path.join(HERE, "merge_train_waiting.txt"), "w") as f:
        f.write("".join(n + "\n" for n in names))
    print(len(names), "patches waiting; merge-train logs copied")


def load_patches(prs):
    landed_rows = []
    for line in open(os.path.join(HERE, "merge_train_landed.md")):
        m = re.match(r"\|\s*#(\d+)\s*\|(.*)\|\s*$", line)
        if m:
            cell = re.sub(r"\([^)]*\)", " ", m.group(2).split("; plus")[0])
            landed_rows.append((int(m.group(1)), set(re.findall(r"[a-z0-9][a-z0-9_.+-]*", cell.lower()))))
    waiting = {l.strip()[:-6].lower() for l in open(os.path.join(HERE, "merge_train_waiting.txt")) if l.strip()}
    patches = {}
    for line in open(os.path.join(HERE, "merge_train_descriptions.md")):
        line = line.strip()
        if not line:
            continue
        body = line.lstrip("- ").lstrip("`")
        m = re.match(r"([A-Za-z0-9][A-Za-z0-9_.+-]*?)(?:\.patch)?`?(?=[: (])", body)
        if not m:
            continue
        name = m.group(1)
        t = re.search(r"thread \"([^\"]+)\"", body)
        if not t:
            t = re.search(r"\(([A-Z][^()]{8,80})\)\s*$", body)
        p = patches.setdefault(name.lower(), {"name": name, "text": "", "threads": []})
        p["text"] += (" " if p["text"] else "") + body
        if t and t.group(1) not in p["threads"]:
            p["threads"].append(t.group(1))
    for key, p in patches.items():
        p["prs"] = sorted(n for n, names in landed_rows if key in names)
        p["waiting"] = key in waiting and not p["prs"]
        dates = [prs[str(n)][0] for n in p["prs"] if str(n) in prs]
        p["date"] = min(dates) if dates else (SNAPSHOT if p["waiting"] else None)
        p["machines"] = list(dict.fromkeys(TNF.findall(p["text"])))
        p["negative"] = is_negative(p["text"])
    return patches


def load_recent():
    out = []
    for f in sorted(glob.glob(os.path.join(HOLD, "recent.d", "*.json"))):
        d = json.load(open(f))
        text = d.get("title", "") + ". " + d.get("text", "")
        out.append({"file": os.path.basename(f), "date": d.get("date", ""), "kind": d.get("kind", ""),
                    "title": d.get("title", ""), "text": text, "prs": d.get("prs") or [],
                    "machines": d.get("machines") or [],
                    "negative": d.get("kind") in NEG_KINDS or is_negative(text)})
    return out


def load_status():
    st = {}
    for f in glob.glob(os.path.join(HOLD, "1RB*", "status.json")):
        d = json.load(open(f))
        st[os.path.basename(os.path.dirname(f))] = (d.get("decision") or "open", d.get("decision_level") or "")
    return st


class Sim:
    """TF-IDF cosine over all documents, plus a bonus for shared machines."""

    def __init__(self, docs):
        df = collections.Counter()
        for d in docs:
            df.update(set(d))
        n = len(docs)
        self.idf = {w: math.log((n + 1) / (c + 1)) + 1 for w, c in df.items()}

    def vec(self, words):
        tf = collections.Counter(words)
        v = {w: (1 + math.log(c)) * self.idf.get(w, 1.0) for w, c in tf.items()}
        norm = math.sqrt(sum(x * x for x in v.values())) or 1.0
        return {w: x / norm for w, x in v.items()}

    @staticmethod
    def cos(a, b):
        if len(a) > len(b):
            a, b = b, a
        return sum(x * b.get(w, 0.0) for w, x in a.items())


def mach_bonus(a, b):
    if not a or not b:
        return 0.0
    inter = len(set(a) & set(b))
    return 0.0 if not inter else 0.25 + 0.15 * inter / min(len(a), len(b))


def find_refs(text, n_items):
    """Yield (list id or None, item number) for every 'lead N' / 'item N' in a patch description."""
    low = text.lower()
    for m in REF.finditer(low):
        nums = [int(m.group(1))] + [int(x) for x in re.findall(r"\d+", m.group(2))]
        before = low[max(0, m.start() - 60):m.start()]
        after = low[m.end():m.end() + 30]
        hint, pos = None, -1
        for h, lid in LIST_HINTS:
            k = before.rfind(h)
            if k > pos:
                hint, pos = lid, k
        if hint is None:
            for h, lid in LIST_HINTS:
                if re.match(r"\s*(of|in|from)?\s*(the )?(list of )?" + re.escape(h), after):
                    hint = lid; break
        for n in nums:
            if hint is None or n <= n_items.get(hint, 0):
                yield hint, n


def compute():
    items = json.load(open(os.path.join(HERE, "items.json")))
    prs = json.load(open(os.path.join(HERE, "pr_dates.json")))
    threads = {k: v for k, v in json.load(open(os.path.join(HERE, "threads.json"))).items() if k[0] != "_"}
    patches = load_patches(prs)
    recent = load_recent()
    status = load_status()
    neg = json.load(open(os.path.join(ROOT, "pages", "holdouts", "negative-results.json")))["machines"]

    for it in items:
        it["all_machines"] = it["machines"] + it["machines_by_prefix"]
        it["tok"] = toks(it["title"] + " " + it["text"])
    for p in patches.values():
        p["tok"] = toks(p["name"].replace("-", " ") + " " + p["text"])
    for r in recent:
        r["tok"] = toks(r["text"])
    sim = Sim([x["tok"] for x in items] + [p["tok"] for p in patches.values()] + [r["tok"] for r in recent])
    for x in list(items) + list(patches.values()) + recent:
        x["vec"] = sim.vec(x["tok"])
    by_id = {it["id"]: it for it in items}
    n_items = collections.Counter(it["list"] for it in items)
    list_date = {it["list"]: it["date"] for it in items}

    def score(it, ev):
        return Sim.cos(it["vec"], ev["vec"]) + mach_bonus(it["all_machines"], ev["machines"])

    # 1. citations
    cited = collections.defaultdict(list)       # item id -> [(patch key, sure?)]
    for key, p in patches.items():
        for hint, n in find_refs(p["text"], n_items):
            if hint:
                iid = f"{hint}-{n:02d}"
                if iid in by_id and (key, True) not in cited[iid]:
                    cited[iid].append((key, True))
                continue
            cands = [by_id[f"{l}-{n:02d}"] for l in n_items
                     if f"{l}-{n:02d}" in by_id and (p["date"] is None or list_date[l] <= p["date"])]
            scored = sorted(((score(c, p), c) for c in cands), key=lambda t: -t[0])
            if scored and scored[0][0] >= 0.22 and (len(scored) == 1 or scored[0][0] >= scored[1][0] + 0.05):
                iid = scored[0][1]["id"]
                if not any(k == key for k, _ in cited[iid]):
                    cited[iid].append((key, False))

    # 2. everything else
    out = []
    for it in items:
        rec = {k: it[k] for k in ("id", "list", "list_label", "file", "date", "n", "section", "title", "starred",
                                  "machines", "machines_by_prefix")}
        ms = it["all_machines"]
        rec["decided_now"] = {m: status[m][0] + (" (" + status[m][1] + ")" if status[m][1] else "")
                              for m in ms if m in status and status[m][0] != "open"}
        tried = collections.Counter()
        for m in ms:
            for tech, (cls, _detail) in neg.get(m, {}).get("r", {}).items():
                tried[cls] += 1
        rec["sweeps"] = dict(tried)
        ev = []
        for key, sure in cited[it["id"]]:
            p = patches[key]
            ev.append({"how": "cited" if sure else "cited?", "patch": p["name"], "prs": p["prs"],
                       "waiting": p["waiting"], "threads": p["threads"], "negative": p["negative"],
                       "says": summary(p["text"])})
        th = threads.get(it["id"])
        if th:
            rec["thread"] = th
            for p in patches.values():
                if th["title"] and th["title"].lower() in [t.lower() for t in p["threads"]] \
                        and not any(e["patch"] == p["name"] for e in ev):
                    ev.append({"how": "thread", "patch": p["name"], "prs": p["prs"], "waiting": p["waiting"],
                               "threads": p["threads"], "negative": p["negative"], "says": summary(p["text"])})
        cand = []
        for p in patches.values():
            if p["date"] and p["date"] < it["date"]:
                continue
            if any(e["patch"] == p["name"] for e in ev):
                continue
            s = score(it, p)
            if s >= 0.42:
                cand.append((s, "patch", p))
        for r in recent:
            if r["date"] < it["date"]:
                continue
            s = score(it, r)
            if s >= 0.42:
                cand.append((s, "note", r))
        cand.sort(key=lambda t: -t[0])
        rec["similar"] = []
        for s, kind, x in cand[:2]:
            if kind == "patch":
                rec["similar"].append({"score": round(s, 2), "patch": x["name"], "prs": x["prs"],
                                       "waiting": x["waiting"], "negative": x["negative"],
                                       "says": summary(x["text"])})
            else:
                rec["similar"].append({"score": round(s, 2), "note": x["file"], "date": x["date"], "prs": x["prs"],
                                       "kind": x["kind"], "negative": x["negative"], "says": x["title"]})
        again = sorted(((Sim.cos(it["vec"], o["vec"]) + mach_bonus(ms, o["all_machines"]), o) for o in items
                        if o["list"] != it["list"]), key=lambda t: -t[0])
        rec["same_idea"] = [{"id": o["id"], "score": round(s, 2)} for s, o in again[:3] if s >= 0.8]
        rec["evidence"] = ev
        if th:
            rec["how"], rec["state"] = "thread", th.get("state", "started")
            if th["state"] == "done" and (th.get("prs") or any(e["prs"] for e in ev)):
                rec["state"] = "landed"
            elif th["state"] == "done" and any(e["waiting"] for e in ev):
                rec["state"] = "waiting"
        elif ev:
            rec["how"] = "cited" if any(e["how"] == "cited" for e in ev) else "cited?"
            rec["state"] = "landed" if any(e["prs"] for e in ev) else ("waiting" if any(e["waiting"] for e in ev)
                                                                     else "handed in")
        elif rec["similar"]:
            rec["how"], rec["state"] = "similar", "look first"
        else:
            rec["how"], rec["state"] = "none", "no trace"
        rec["negative"] = any(e["negative"] for e in ev) or bool(th and th.get("negative"))
        out.append(rec)

    return out, patches, recent, prs


def main():
    if "--refresh" in sys.argv:
        refresh_prs()
        refresh_train()
    out, patches, recent, prs = compute()
    blob = json.dumps({"snapshot": SNAPSHOT, "items": out}, indent=1, ensure_ascii=False) + "\n"
    md = render(out, patches, recent, prs)
    targets = [(os.path.join(HOLD, "BRAINSTORM_INDEX.md"), md)]
    if "--json" in sys.argv:
        targets.append((os.path.join(HERE, "index.json"), blob))
    if "--check" in sys.argv:
        stale = [p for p, s in targets if not os.path.exists(p) or open(p, encoding="utf-8").read() != s]
        if stale:
            print("stale:", *stale); return 1
        print("brainstorm index is up to date"); return 0
    for p, s in targets:
        with open(p, "w", encoding="utf-8") as f:
            f.write(s)
    c = collections.Counter(r["state"] for r in out)
    print(len(out), "items:", dict(c), "| negative:", sum(r["negative"] for r in out))
    return 0


def summary(text, n=230):
    """The part of a patch description that says what was found."""
    t = re.sub(r"^[^:]{0,220}?\)\s*:\s*", "", text, count=1) if re.match(r"[^:]{0,220}?\(.*?\)\s*:", text) else \
        re.sub(r"^[A-Za-z0-9_.+-]+(\.patch)?`?\s*:?\s*", "", text, count=1)
    t = re.sub(r"\s+", " ", t).strip()
    if len(t) > n:
        t = t[:n].rsplit(" ", 1)[0] + " ..."
    return t


def pr_links(nums):
    return ", ".join(f"[#{n}](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/{n})"
                     for n in nums)


def tick(s):
    return TNF.sub(lambda m: "`" + m.group(0) + "`", s.replace("`", "")).replace("|", "\\|")


def render(out, patches, recent, prs):
    L = []
    w = L.append
    states = collections.Counter(r["state"] for r in out)
    w("# Index of every past brainstorm item")
    w("")
    w("*Generated by `holdouts/brainstorm_index/build.py`; do not edit by hand. Snapshot: 23 December 2026.*")
    w("")
    w(f"{len(out)} items from 13 brainstorm and leads lists (16 November to 23 December 2026), each joined with the")
    w("merge-train patches that cite it, the thread that took it, later result notes on the same machines, the")
    w("machines' present decisions, and the [negative-results matrix](negative_results/README.md).")
    w("**Before starting a search, look the machine or the idea up here** (or run")
    w("`python3 holdouts/brainstorm_index/lookup.py <machine name or words>`): several ideas were proposed two or")
    w("three times, and some were answered \"no\" long before they were proposed again.")
    w("")
    w("| state | items | meaning |")
    w("|---|---|---|")
    for s, meaning in [("landed", "a patch that names the item, or its thread's own pull request, is merged"),
                       ("waiting", "a patch that names the item is waiting in the merge train"),
                       ("handed in", "a patch names the item, but the landed table does not list it under that name"),
                       ("done", "the thread that took it has finished; no pull request or patch is linked"),
                       ("closed early", "its thread was closed minutes after it started, with no result recorded"),
                       ("review", "the thread that took it is waiting for the person"),
                       ("working", "its thread was still working on 23 December"),
                       ("not started", "the person left it out when the list was started"),
                       ("look first", "nothing names the item, but later work on the same machines reads like it; "
                                      "open the rows listed before redoing it"),
                       ("no trace", "no later work found")]:
        if states.get(s):
            w(f"| {s} | {states[s]} | {meaning} |")
    w("")
    w("\"how\" says how sure the link is: `cited` (the patch names list and item), `cited?` (the patch says only "
      "\"lead N\" or \"item N\"; the list was picked by text match), `thread` (from threads.json), `similar` (a text "
      "match, a guess), `none`. **neg** marks an item whose cited patch or thread reports a negative result.")
    w("")
    neg_items = [r for r in out if r["negative"]]
    w(f"## Answered \"no\" ({len(neg_items)} items)")
    w("")
    w("Items whose own patch or thread reports a negative result. Read the patch before proposing the idea again.")
    w("")
    w("| item | what was asked | what came back | PR |")
    w("|---|---|---|---|")
    for r in neg_items:
        e = next((e for e in r["evidence"] if e["negative"]), None)
        if e:
            says, pr = e["says"], pr_links(e["prs"]) or ("waiting" if e["waiting"] else "")
        else:
            says, pr = r["thread"].get("result", ""), pr_links(r["thread"].get("prs", []))
        w(f"| {r['id']} | {tick(r['title'])} | {tick(says)} | {pr} |")
    w("")
    negnotes = [x for x in recent if x["kind"] in NEG_KINDS]
    w(f"## Result notes filed as negative, refutation or correction ({len(negnotes)})")
    w("")
    w("| date | note | machines | PR |")
    w("|---|---|---|---|")
    for x in negnotes:
        ms = ", ".join("`" + m + "`" for m in x["machines"][:2]) + (" and more" if len(x["machines"]) > 2 else "")
        w(f"| {x['date']} | {tick(x['title'])} | {ms} | {pr_links(x['prs'])} |")
    w("")
    w("## Ideas proposed more than once")
    w("")
    w("Pairs of items in different lists that read alike and name the same machines (match of 0.9 or more; a guess).")
    w("")
    seen = set()
    for r in out:
        for o in r["same_idea"]:
            if o["score"] < 0.9:
                continue
            k = tuple(sorted((r["id"], o["id"])))
            if k in seen:
                continue
            seen.add(k)
            other = next(x for x in out if x["id"] == o["id"])
            a, b = (r, other) if r["date"] <= other["date"] else (other, r)
            w(f"- {a['id']} ({a['state']}) and {b['id']} ({b['state']}): {tick(a['title'])}")
    w("")
    lists = list(dict.fromkeys(r["list"] for r in out))
    for lid in lists:
        rows = [r for r in out if r["list"] == lid]
        c = collections.Counter(r["state"] for r in rows)
        w(f"## {rows[0]['list_label']}: [{rows[0]['file']}](brainstorm_index/{rows[0]['file']})")
        w("")
        w(", ".join(f"{n} {s}" for s, n in c.most_common()) + ".")
        w("")
        w("| item | idea | state | how | what became of it |")
        w("|---|---|---|---|---|")
        for r in rows:
            title = tick(r["title"])
            ms = r["machines"] + r["machines_by_prefix"]
            if ms and ms[0] not in r["title"]:
                title += " (`" + ms[0] + "`" + (f" and {len(ms) - 1} more" if len(ms) > 1 else "") + ")"
            parts = []
            for e in r["evidence"]:
                where = pr_links(e["prs"]) or ("waiting" if e["waiting"] else "not in the landed table")
                parts.append(f"**{e['patch']}** ({where}): {tick(e['says'])}")
            th = r.get("thread")
            if th:
                head = f"Thread \"{th['title']}\" ({th.get('state', 'started')})" if th["title"] else "No thread"
                if th.get("prs"):
                    head += " " + pr_links(th["prs"])
                parts.append(head + (": " + tick(th["result"]) if th.get("result") else ""))
            if not r["evidence"]:
                for s in r["similar"]:
                    if "patch" in s:
                        where = pr_links(s["prs"]) or ("waiting" if s["waiting"] else "not in the landed table")
                        parts.append(f"similar {s['score']}: patch {s['patch']} ({where}): {tick(s['says'][:140])}")
                    else:
                        where = f" ({pr_links(s['prs'])})" if s["prs"] else ""
                        parts.append(f"similar {s['score']}: {s['date']} note{where}: {tick(s['says'][:140])}")
            if r["decided_now"]:
                d = collections.Counter(v.split(" ")[0] for v in r["decided_now"].values())
                parts.append("Decided since: " + ", ".join(f"{n} {k}" for k, n in d.items())
                             + f" of {len(ms)} machines named")
            if r["same_idea"]:
                parts.append("Same idea: " + ", ".join(o["id"] for o in r["same_idea"]))
            state = r["state"] + (" **neg**" if r["negative"] else "")
            w(f"| {r['id']} | {title} | {state} | {r['how']} | {'<br>'.join(parts)} |")
        w("")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    sys.exit(main())
