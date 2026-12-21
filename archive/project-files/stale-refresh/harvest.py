#!/usr/bin/env python3
"""Per-machine digest of every sweep result in the repo, for the attention-debt refresh (leads-50 item 45).

usage: python3 harvest.py REPO MACHINES.txt OUTDIR   -> OUTDIR/<machine>.md and OUTDIR/all.json
"""
import csv, json, os, re, subprocess, sys

REPO, LIST, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
H = os.path.join(REPO, "holdouts")
F = os.path.join(H, "recent-proofs", "followup")
os.makedirs(OUT, exist_ok=True)
machines = open(LIST).read().split()


def tsv(name, key="machine"):
    p = os.path.join(F, name)
    if not os.path.exists(p):
        return {}
    out = {}
    with open(p) as f:
        r = csv.reader(f, delimiter="\t")
        hdr = next(r)
        for row in r:
            if not row:
                continue
            d = {}
            for i, h in enumerate(hdr):
                if i < len(row):
                    d[h if h not in d else h + "_2"] = row[i]
            out.setdefault(row[0], []).append(d)
    return out


def js(p):
    with open(os.path.join(H, p)) as f:
        return json.load(f)


SW = {n: tsv(n) for n in ["auto-sweep.tsv", "collatz-rules.tsv", "affine-sweep.tsv", "order-splits.tsv",
                          "drain-jumps.tsv", "globcycle-sweep.tsv", "fuzzscreen-sweep.tsv", "lap-carry-screen.tsv",
                          "rsim-checked-deep-600s.tsv", "rleaccel-cpp-sweep.tsv", "iqs-sweep.tsv",
                          "token-grammar-sweep.tsv", "backwindow-screen.tsv", "drain-jumps-runlengths.tsv",
                          "one-counter-ctl-sweep.tsv", "halt-certificates.tsv"]}
lev = js("levgram.json")["machines"]
rel = js("related.json")
fam = js("families.json")
ext = js("external.json")["machines"]
mut = js("recent-proofs/followup/mutation-map.json")
bct = js("busycoq_templates.json")
regacc = js("regaccel.json")
fam_of = {}
for fa in fam["families"]:
    for x in fa["machines"]:
        fam_of[x["m"] if isinstance(x, dict) else x] = (fa["id"], fa["name"], x if isinstance(x, dict) else {})
fam_res = {}
for x in fam.get("residual", []):
    if isinstance(x, dict):
        fam_res[x.get("m")] = x

docs = {}
for p in ["REDUCED_EQUIVALENCE_SCREEN.md", "EQUIVALENCES.md", "FAMILIES.md", "DEEPMIND_NEIGHBOURS.md",
          "BUSYCOQ_TEMPLATES.md", "STACK_REDUCTION_TO_DECISION.md", "SPAGHETTI_CROSSINGS.md"]:
    try:
        docs[p] = open(os.path.join(H, p)).read()
    except OSError:
        pass
for p in os.listdir(F):
    if p.endswith(".md"):
        docs["followup/" + p] = open(os.path.join(F, p)).read()
for p in ["/mnt/project-files/leads-50-20261205/LEADS.md"]:
    if os.path.exists(p):
        docs["LEADS-50(5 Dec)"] = open(p).read()


def mentions(M):
    out = []
    for name, t in docs.items():
        for line in t.split("\n"):
            if M in line:
                s = line.strip()
                i = s.find(M)
                out.append(f"{name}: …{s[max(0, i - 250):i + 350]}…")
                break
    return out


def relations(M):
    out = []
    for kind in ["same_table", "same_run", "slowed", "same_tapes"]:
        for e in rel.get(kind, []):
            ms = e.get("machines") or [e.get("slow"), e.get("fast")]
            if M in ms:
                o = [x for x in ms if x != M]
                out.append(f"{kind}: {', '.join(o)}")
    return out


def gitlog(M):
    r = subprocess.run(["git", "-C", REPO, "log", "--since=2026-11-09", "--format=%ad %s", "--date=short", "--",
                        f"holdouts/{M}"], capture_output=True, text=True)
    return [l for l in r.stdout.strip().split("\n") if l]


alld = {}
for M in machines:
    st = json.load(open(os.path.join(H, M, "status.json")))
    d = {"machine": M}
    lines = [f"# {M}", ""]
    lines.append(f"summary: {st.get('summary', '')}")
    lines.append(f"family field: {st.get('family', '')}  group: {st.get('group', '')}")
    lines.append("verdict: " + re.sub("<[^>]+>", "", " ".join(st.get("verdict", [])))[:900])
    lines.append("claims: " + " | ".join(f"[{c['level']}] {re.sub('<[^>]+>', '', c['title'])}" for c in st["claims"]))
    op = [c for c in st["claims"] if c["level"] == "open"]
    if op:
        lines.append("open claim: " + re.sub("<[^>]+>", "", op[-1]["text"])[:700])
    secs = [s["id"] for s in st.get("explainer", {}).get("sections", [])]
    lines.append(f"explainer sections: {secs}")
    lines.append("")
    e = ext.get(M, {})
    lines.append(f"external: {json.dumps(e)[:600]}")
    if M in fam_of:
        fid, fname, x = fam_of[M]
        lines.append(f"families.json: {fid} {fname} {json.dumps(x)[:300]}")
        d["fam"] = fid
    elif M in fam_res:
        lines.append(f"families.json residual: {json.dumps(fam_res[M])[:300]}")
    if M in lev:
        L = lev[M]
        lines.append(f"levgram: pass={L.get('pass')} K={L.get('K')} depth={L.get('max_depth')} "
                     f"compression={L.get('compression')} family={L.get('family')} depths={L.get('depths')}")
        d["lev"] = L
    for n, t in SW.items():
        for row in t.get(M, []):
            row = {k: v for k, v in row.items() if k != "machine" and v not in ("", None)}
            lines.append(f"{n}: {row}")
            d.setdefault("sw", {}).setdefault(n, []).append(row)
    mm = mut.get("machines", {})
    if isinstance(mm, dict) and M in mm:
        lines.append(f"mutation-map: {json.dumps(mm[M])[:300]}")
    for k in ["counters", "transplants"]:
        if M in bct.get(k, {}):
            lines.append(f"busycoq_templates.{k}: {json.dumps(bct[k][M])[:300]}")
    if M in regacc:
        lines.append(f"regaccel: {json.dumps(regacc[M])[:300]}")
    for r in relations(M):
        lines.append("related " + r)
    for m in mentions(M):
        lines.append("mention " + m)
    for g in gitlog(M):
        lines.append("commit " + g)
    alld[M] = d
    with open(os.path.join(OUT, M + ".md"), "w") as f:
        f.write("\n".join(lines) + "\n")
json.dump(alld, open(os.path.join(OUT, "all.json"), "w"), indent=0)
print(len(machines), "digests")
