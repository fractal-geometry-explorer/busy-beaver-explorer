"""What DeepMind's own Lean files say about each reduction: holdouts/dm_docs.json.

usage: python3 holdouts/dm_docs.py CRYPTIDS_CHECKOUT [REF ...]

For every holdout that external.json links to a file of google-deepmind/cryptids (its "deepmind" entry, for the
kinds that describe a reduction, a map, an acceleration or a cryptid, and its "dm_stack" entry), this reads the
module docstring (the /-! ... -/ block at the top of the file) at the first REF that has the file (default: HEAD),
and, for stack reductions, the machine's row of StackReduction/README.md (its family). build_pages.py shows them on
the machine's pages, under the outside-proofs entry, as their authors' description: it is quoted, not checked here.
The docstrings of the halts / never-halts files are boilerplate and are skipped.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SKIP = re.compile(r"Do not modify the trusted")


def git(repo, *a):
    return subprocess.run(["git", "-C", repo] + list(a), capture_output=True, text=True).stdout


def main(argv):
    repo = argv[0]
    refs = argv[1:] or ["HEAD"]
    trees = []
    for ref in refs:
        sha = git(repo, "rev-parse", "--short", ref).strip()
        date = git(repo, "log", "-1", "--format=%ad", "--date=short", ref).strip()
        files = {}
        for p in git(repo, "ls-tree", "-r", "--name-only", ref).split():
            if p.endswith(".lean") and os.path.basename(p).startswith("M_"):
                files.setdefault(os.path.basename(p), p)
        trees.append((ref, sha, date, files))
    with open(os.path.join(HERE, "external.json")) as f:
        ext = json.load(f)["machines"]
    family = {}
    for ref, sha, date, files in trees:
        for p in {os.path.dirname(x) for x in files.values() if "/StackReduction/" in x}:
            for ln in git(repo, "show", f"{ref}:{p}/README.md").splitlines():
                m = re.match(r"\| `([0-9A-Z_\-]+)` \|[^|]*\|[^|]*\|(.*)\| \[`M_", ln)
                if m:
                    family.setdefault(m.group(1), m.group(2).strip())
    out = {}
    for M in sorted(ext):
        for key in ("dm_stack", "dm_odometer", "dm_wordrun", "dm_onesided", "dm_segmented", "dm_transducer", "deepmind"):
            e = ext[M].get(key)
            if not e or (key == "deepmind" and e.get("kind") in ("halts", "nonhalting")):
                continue
            fn = os.path.basename(e["path"])
            for ref, sha, date, files in trees:
                if fn not in files:
                    continue
                src = git(repo, "show", f"{ref}:{files[fn]}")
                m = re.search(r"/-!\s*\n(.*?)-/", src, re.S)
                if not m or SKIP.search(m.group(1)):
                    break
                doc = m.group(1).strip()
                doc = re.sub(r"\A#[^\n]*\n+", "", doc)  # the "# Busy Beaver Holdout `M`" title line
                rec = {"doc": doc, "commit": sha, "date": date, "path": files[fn], "lines": len(src.splitlines())}
                if key == "dm_stack" and M in family:
                    rec["family"] = family[M]
                out.setdefault(M, {})[key] = rec
                break
    with open(os.path.join(HERE, "dm_docs.json"), "w") as f:
        json.dump({"_source": "holdouts/dm_docs.py: module docstrings of google-deepmind/cryptids files, quoted",
                   "machines": out}, f, indent=1, ensure_ascii=False)
        f.write("\n")
    print(len(out), "machines")


if __name__ == "__main__":
    main(sys.argv[1:])
