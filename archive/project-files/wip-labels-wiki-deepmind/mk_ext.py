"""Add DeepMind cryptids entries to holdouts/external.json (and wiki-solved notes)."""
import json, re, sys
REPO, DM = sys.argv[1], sys.argv[2]
shared = json.load(open(sys.argv[3]))
ext = json.load(open(f"{REPO}/holdouts/external.json"))
red = json.load(open(f"{REPO}/holdouts/reductions.json"))
tsv = {}
for l in open("/mnt/project-files/pages/index-preview/deepmind.tsv").read().splitlines()[1:]:
    p = l.split("\t")
    tsv[p[0]] = p[3] if len(p) > 3 else ""
# Accelerations README sections
acc = {}
sec = None
for line in open(f"{DM}/Accelerations/README.md"):
    if line.startswith("## Structural"): sec = "reduction"
    elif line.startswith("## Open"): sec = "acceleration"
    elif line.startswith("## 4. Hard"): sec = "cryptid"
    elif line.startswith("## "): sec = None
    m = re.match(r"\| `([01RLA-F\-_]+)` \| ([^|]+)\|", line)
    if m and sec:
        acc[m.group(1)] = (sec, m.group(2).strip().strip("`").strip())
out = {}
for M, paths in sorted(shared.items()):
    paths = [p for p in paths if p != "A6/"]
    path = paths[0]
    top = path.split("/")[0] if "/" in path else ""
    if top == "Halt": kind = "halts"
    elif top == "NonHalt": kind = "nonhalting"
    elif top == "Accelerations":
        kind, how = acc[M]
    elif M == "1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---": kind = "nonhalting"
    else: kind = "map"
    e = {"kind": kind, "path": path}
    if top == "Accelerations":
        e["how"] = how
    if M == "1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---":
        e["note"] = "the A6 certificate (BusyBeaver/BB6/A6/)"
    if tsv.get(M):
        e["port_of"] = int(tsv[M])
    if kind == "map":
        ours = red["maps"].get(M)
        e["here"] = "iff" if ours and ours["kind"] == "iff" else ("conditional" if ours else "none")
    out[M] = e
import collections
print(collections.Counter(e["kind"] for e in out.values()), collections.Counter(e.get("here") for e in out.values() if e["kind"] == "map"))
for M, e in out.items():
    ext["machines"].setdefault(M, {})["deepmind"] = e
ext["deepmind"] = {"repo": "https://github.com/google-deepmind/cryptids", "commit": "3647718", "date": "12 November 2026",
                   "base": "https://github.com/google-deepmind/cryptids/blob/3647718/BusyBeaver/BB6/"}
# wiki: machines the bbchallenge wiki lists as solved
for M, who in [("1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA", "halts"), ("1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE", "halts")]:
    ext["machines"][M]["wiki_solved"] = {"claim": who, "by": "Yeyito, in Rocq", "date": "7 November 2026"}
ext["_source"] = ext["_source"].replace(
    " 'coq_here':",
    " 'deepmind': the machine's Lean file in google-deepmind/cryptids (BusyBeaver/BB6, commit 3647718, 12 November 2026), "
    "not compiled here; kind 'halts' or 'nonhalting' (a proof of the verdict), 'map' (a halts-iff theorem for an explicit "
    "map; 'here' says whether this repository proves one too: 'iff', 'conditional' or 'none'), 'reduction' (a structural "
    "stack, odometer or transducer reduction), 'acceleration' (a proved acceleration, halting left open) or 'cryptid' "
    "(classed as a hard cryptid); 'port_of' is the busycoq pull request the proof was ported from. 'wiki_solved': the "
    "bbchallenge wiki export of 17 November 2026 lists the machine as solved. 'coq_here':")
with open(f"{REPO}/holdouts/external.json", "w") as f:
    json.dump(ext, f, indent=1, ensure_ascii=False)
    f.write("\n")
