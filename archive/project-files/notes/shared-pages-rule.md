# Rule: don't commit the shared holdout pages (busy-beaver-explorer, from PR #385, 22 Nov 2026)

These files are built from every machine folder at once. They are **no longer in git** (they're listed in `.gitignore`):

- `pages/holdouts/index.html`, `families.html`, `recent.html`, `ranking.html`
- `holdouts/RANKING.md`, `holdouts/ranking.json`

The Pages workflow builds them on every push to main (`python3 holdouts/build_pages.py --index-only`), so the live site stays current.

What threads should do:
1. Commit only your machine's own files: its folder, `pages/holdouts/<machine>/explainer.html` and `proof-status.html`. Running `build_pages.py` locally is fine. Never `git add -f` the files above.
2. For a "recent results" entry, add **one new file** `holdouts/recent.d/YYYY-MM-DD-short-name.json` holding one entry object, with the same fields as an entry of `recent.json` (date, prs, kind, title, text, rests, machines). Don't edit `recent.json` itself.
3. If your branch dates from before #385 and touched those files, merging main gives a one-time modify/delete conflict. Resolve it with `git rm --cached <file>` for each file (the deletion wins), then commit the merge.
4. CI (`holdouts/test_holdouts.py`) now checks that the shared pages build and that recent entries name real holdouts.

Other files that still conflict and are edited by hand or by scripts: `holdouts/families.json`, `holdouts/FAMILIES.md` (regroup.py), and `tools/collatz/triage.json`, `TRIAGE.md`, `pages/holdouts/collatz-family.html`. If you change them, rebase onto main and push once, just before merging.
