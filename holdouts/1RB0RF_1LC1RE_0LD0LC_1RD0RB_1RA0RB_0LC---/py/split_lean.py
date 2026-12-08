"""Split a generated Lean module into a chain of modules of at most LIMIT bytes each (the merge train takes no file
over 1 MB).

usage: python3 split_lean.py FILE.lean [LIMIT]

`FILE.lean` (imports, a prelude ending with `namespace NS` and its `open` lines, top-level declarations, `end NS`)
becomes FILE_1.lean, ..., FILE_{n-1}.lean and FILE.lean, each with the same prelude: FILE_1 keeps the original
imports, every later piece imports the piece before it, and FILE.lean is the last piece, so a module importing FILE
still sees every declaration.  Declarations are cut only at a blank line followed by a top-level line outside any
comment.  Prints the module files in dependency order.  A file within the limit is left as it is.
"""
import os
import re
import sys

LIMIT = 900_000


def split_module(path, limit=LIMIT):
    """Split `path` in place as described above; return the file names (base names) in dependency order."""
    d, fname = os.path.split(path)
    base = fname[:-len(".lean")]
    txt = open(path).read()
    if len(txt.encode()) <= limit:
        return [fname]
    # drop pieces of an earlier split
    for f in os.listdir(d or "."):
        if re.fullmatch(re.escape(base) + r"_\d+\.lean", f):
            os.remove(os.path.join(d, f))
    lines = txt.split("\n")
    nimp = 0
    while nimp < len(lines) and (lines[nimp].startswith("import ") or not lines[nimp].strip()):
        nimp += 1
    imports = [l for l in lines[:nimp] if l.startswith("import ")]
    m = re.search(r"^namespace (\S+)\n((?:open .*\n|\n)*)", txt, re.M)
    ns = m.group(1)
    pre_start = sum(len(l) + 1 for l in lines[:nimp])
    prelude = txt[pre_start:m.end()]
    endm = re.search(r"^end " + re.escape(ns) + r"\s*$", txt, re.M | re.S)
    body = txt[m.end():endm.start()]
    # blocks: cut at a blank line followed by a non-indented line, never inside a comment
    raw = re.split(r"\n\n(?=\S)", body)
    blocks, cur = [], None
    for b in raw:
        cur = b if cur is None else cur + "\n\n" + b
        if cur.count("/-") <= cur.count("-/"):
            blocks.append(cur)
            cur = None
    if cur is not None:
        blocks.append(cur)
    over = len(prelude.encode()) + 400
    parts, acc, size = [], [], 0
    for b in blocks:
        bs = len(b.encode()) + 2
        if acc and size + bs + over > limit:
            parts.append(acc)
            acc, size = [], 0
        if bs + over > limit:
            raise SystemExit(f"{fname}: one declaration is over the limit ({bs} bytes)")
        acc.append(b)
        size += bs
    parts.append(acc)
    n = len(parts)
    names = [f"{base}_{i + 1}" for i in range(n - 1)] + [base]
    for i, (name, part) in enumerate(zip(names, parts)):
        imp = imports if i == 0 else [f"import {names[i - 1]}"]
        note = (f"/-! Part {i + 1} of {n} of `{base}` (`py/split_lean.py` in the folder of "
                f"1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC--- cut it into modules under 1 MB); "
                f"{'the next part imports this one' if i < n - 1 else 'import this one for all of them'}. -/\n\n")
        out = "\n".join(imp) + "\n\n" + note + prelude + "\n\n".join(part).strip("\n") + "\n\nend " + ns + "\n"
        open(os.path.join(d, name + ".lean"), "w").write(out)
    return [name + ".lean" for name in names]


if __name__ == "__main__":
    print(" ".join(split_module(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else LIMIT)))
