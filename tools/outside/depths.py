"""Bring the depth lines of the OUTSIDE.md files up to date without the cryptids checkouts.

usage: python3 tools/outside/depths.py

Checks that every run listed in our_depths.json still stands in the file it names and names those that do not, rewrites the section "Used here" of each
OUTSIDE.md (folders.use) and leaves the rest of the file alone.  Then run usage.py.
"""
import os
import re

import folders


def check(D):
    """Drop, and name, the entries whose text no longer stands in their file: a newer run has replaced them."""
    for m, x in list(D["depths"].items()):
        with open(os.path.join(D["dir"][m], x["in"])) as f:
            text = re.sub(r"</?sup>", "^", f.read()).replace("10^^", "10^")
        if not re.search(re.escape(x["found"]) + r"(?!\d|,\d)", text):
            print(f"{m}: {x['found']} is not in {x['in']}; update or remove the entry in our_depths.json")
            del D["depths"][m]


def main():
    D = folders.data()
    check(D)
    changed = 0
    for m in sorted(D["open"]):
        p = os.path.join(D["dir"][m], "OUTSIDE.md")
        with open(p) as f:
            old = f.read()
        head, mark, _ = old.partition("## Used here\n")
        if not mark:
            continue
        new = head + mark + "\n" + "\n".join("- " + u for u in folders.use(m, D)) + "\n"
        if new != old:
            changed += 1
            with open(p, "w") as f:
                f.write(new)
    print(f"{len(D['depths'])} runs checked, {changed} files changed")


if __name__ == "__main__":
    main()
