#!/usr/bin/env python3
"""Shrink a built Pages tree by moving inline <script>/<style> blocks that many pages share into shared files.

usage: python3 tools/pages/dedupe_assets.py PAGES_DIR [--min-bytes N] [--min-pages K] [--check]

The committed pages stay self-contained (every explainer carries its own simulator, styles and widgets, and the tests
compare them byte for byte with their builders). This runs only on the copy that .github/workflows/pages.yml deploys:
a block of at least --min-bytes (default 1000) that appears, byte for byte, in at least --min-pages (default 3) HTML
files is written once to PAGES_DIR/assets/<sha256 prefix>.js or .css, and each copy is replaced in place by
<script ... src="..."></script> (keeping the tag's other attributes, such as id) or <link rel="stylesheet" href="...">.
A classic external script runs at the same point of the page as the inline one did, and a stylesheet link keeps the
style's place in the cascade, so the pages behave the same. Skipped: JSON data blocks (type="application/json" etc.),
module scripts, scripts that already have src, styles with attributes (media=...), anything inside an HTML comment.

--check: report what would change and exit, writing nothing. Prints the bytes before and after either way.
"""
import argparse
import hashlib
import os
import re
import sys

TOKEN = re.compile(r"<!--.*?-->|<(script|style)\b([^>]*)>(.*?)</\1\s*>", re.S | re.I)
JS_TYPES = {"", "text/javascript", "application/javascript"}


def _type(attrs):
    m = re.search(r"""\btype\s*=\s*["']?([^"'\s>]+)""", attrs, re.I)
    return m.group(1).lower() if m else ""


def _eligible(tag, attrs):
    tag = tag.lower()
    if tag == "script":
        return _type(attrs) in JS_TYPES and not re.search(r"\bsrc\s*=", attrs, re.I)
    return attrs.strip() == ""


def _blocks(text):
    for m in TOKEN.finditer(text):
        if m.group(1) and _eligible(m.group(1), m.group(2)):
            yield m


def html_files(root):
    for d, dirs, files in os.walk(root):
        dirs.sort()
        for f in sorted(files):
            if f.endswith(".html"):
                yield os.path.join(d, f)


def plan(root, min_bytes, min_pages):
    """{(tag, body): number of files containing it} for the blocks worth sharing."""
    seen = {}
    for p in html_files(root):
        with open(p, encoding="utf-8") as f:
            text = f.read()
        for key in {(m.group(1).lower(), m.group(3)) for m in _blocks(text) if len(m.group(3)) >= min_bytes}:
            seen[key] = seen.get(key, 0) + 1
    return {k: n for k, n in seen.items() if n >= min_pages}


def asset_name(tag, body):
    return hashlib.sha256(body.encode("utf-8")).hexdigest()[:16] + (".js" if tag == "script" else ".css")


def rewrite(text, shared, rel):
    def sub(m):
        tag = m.group(1) and m.group(1).lower()
        if not tag or not _eligible(m.group(1), m.group(2)) or (tag, m.group(3)) not in shared:
            return m.group(0)
        url = rel + "/" + asset_name(tag, m.group(3))
        if tag == "script":
            return f'<script{m.group(2).rstrip()} src="{url}"></script>'
        return f'<link rel="stylesheet" href="{url}">'
    return TOKEN.sub(sub, text)


def tree_bytes(root):
    return sum(os.path.getsize(os.path.join(d, f)) for d, _, fs in os.walk(root) for f in fs)


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("root")
    ap.add_argument("--min-bytes", type=int, default=1000)
    ap.add_argument("--min-pages", type=int, default=3)
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    root = os.path.abspath(a.root)
    before = tree_bytes(root)
    shared = plan(root, a.min_bytes, a.min_pages)
    saved = sum((n - 1) * len(body.encode("utf-8")) for (_, body), n in shared.items())
    print(f"{len(shared)} shared blocks, about {saved / 1e6:.1f} MB of copies, tree {before / 1e6:.1f} MB")
    if a.check:
        return 0
    assets = os.path.join(root, "assets")
    os.makedirs(assets, exist_ok=True)
    for tag, body in shared:
        with open(os.path.join(assets, asset_name(tag, body)), "w", encoding="utf-8") as f:
            f.write(body)
    changed = 0
    for p in html_files(root):
        with open(p, encoding="utf-8") as f:
            text = f.read()
        rel = os.path.relpath(assets, os.path.dirname(p)).replace(os.sep, "/")
        new = rewrite(text, shared, rel)
        if new != text:
            with open(p, "w", encoding="utf-8") as f:
                f.write(new)
            changed += 1
    print(f"{changed} pages rewritten, tree now {tree_bytes(root) / 1e6:.1f} MB")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
