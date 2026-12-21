# Backup of code and notes from the project's shared work folder

Snapshot taken 2026-12-21 of the source files and Markdown notes (`.py .c .cpp .h .rs .lean .v .js .sh .go .hs .jl .patch .diff Makefile .toml`, and `.md`)
that threads left in the project's shared work folder and that were **not already in this repository** (compared by
file content, so a file committed anywhere in the repo under any name was skipped). Paths below this folder are the
paths in the work folder, unchanged, so a script that refers to a sibling file still finds it here.

This is an archive, not maintained code: nothing here is built, tested or imported by CI, and many scripts are
one-off experiments, intermediate versions (`foo2.py`, `foo3.py`) or work in progress. The notes are working write-ups (plans, lead lists, per-machine digests in
`stale-refresh/digest/`, result notes beside the scripts) and may be out of date. Finished tools live in
`tools/` and the machine folders; look there first.

Left out on purpose:
- generated proof chunks (`J<n>.v` job files, about 2,000) and other generated files over 200 KB: listed with size and
  md5 in `LARGE-NOT-COPIED.tsv`; they can be regenerated from the generator scripts kept here;
- merge-train patches already landed (`merge-train/landed/`), pending or held patches, logs and backups;
- data, checkpoints and run output (`.txt` and other non-code, non-Markdown files);
- exact duplicates (one copy kept per content hash).
