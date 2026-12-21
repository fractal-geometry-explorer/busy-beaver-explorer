# Merge train for busy-beaver-explorer

Drop one patch per finished piece of work into `incoming/<short-name>.patch`:

    git fetch origin main && git rebase origin/main   # if you can
    git format-patch origin/main --stdout > /mnt/project-files/merge-train/incoming/<short-name>.patch

and add one line to `incoming/README.md`:  `<short-name>: <one-line description> (thread title)`.

Rules: commit only your machine's own files (never the shared pages in .gitignore); one recent.d file per result.
The merge-train thread applies patches on a branch off main, runs holdouts/test_holdouts.py and the Lean checks,
pushes combined PRs of 3-5 patches, merges on green, and moves each applied patch to `landed/<PR>/`.
Patches that fail to apply cleanly are moved to `rejected/` with a note.

## GitHub budget (leads-50 item 50)

The merge-train thread does every push, PR open and merge through `budget/gb.py`, so each one is logged in
`budget/ledger.jsonl` and checked against notes/github-automation-limits.md before it happens:

    python3 /mnt/project-files/merge-train/budget/gb.py push -u origin <branch>      # refused if < 5 min since last push or 8 in the hour
    python3 /mnt/project-files/merge-train/budget/gb.py api -X PUT repos/.../pulls/N/merge -f merge_method=squash
    python3 /mnt/project-files/merge-train/budget/gb.py api repos/.../pulls -f title=... -f head=... -f base=main
    python3 /mnt/project-files/merge-train/budget/gb.py log push "<note>"            # if something was done without the wrapper
    python3 /mnt/project-files/merge-train/budget/gb.py report --days 7              # writes budget/REPORT.md

Writes are spaced >= 5 s and capped at 100/h; merges at 4/h. `report` adds what GitHub itself saw
(Actions and Pages runs, PRs opened/merged, distinct pushed commits) from about 10 read-only GETs.
Run it once after each train, not in a loop.
