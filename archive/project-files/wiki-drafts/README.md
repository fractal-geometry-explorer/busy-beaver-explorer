# Busy Beaver Wiki drafts (16 Nov 2026)

Drafts of articles for wiki.bbchallenge.org, one per machine, for pasting in by hand. Nothing here has been posted.

## What is here

| Folder | Contents |
|---|---|
| `articles/` | Thirteen `.wiki` files (MediaWiki markup), named by the page title they are meant for, plus `Optional_summary_table.wiki`, a sortable table of the eleven we submitted or proved in Lean, for a list or news page |
| `images/` | Two images per machine, named exactly as the articles reference them: `<machine>_start.png` (first 600 steps, one row per step, head coloured by state) and `<machine>_visits.png` (the tape at each visit to one end of the tape) |
| `screenshots/` | Each draft rendered in a local MediaWiki 1.43 (Vector 2022 skin), full page |
| `tools/` | The simulator and image scripts, the screenshot script, and the local stand-in for the `{{machine}}` template |

| Machine | ID | Result | Upstream proof |
|---|---|---|---|
| 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC | 36670 | does not halt | busycoq #69 |
| 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA | 11019 | does not halt | busycoq #70 |
| 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA | 65826 | does not halt | busycoq #71 |
| 1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC--- | 32641 | does not halt | busycoq #74 |
| 1RB0LE_1RC---_1RD1RE_1LA0RF_0RC0LA_0LC0RB | 113677 | does not halt | Lean only, not submitted |
| 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE--- | 32161 | halts | busycoq #72 |
| 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE--- | 60498 | halts | busycoq #73 |
| 1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB | 23376 | halts | busycoq #75 |
| 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE | 172044 | halts | busycoq #76 |
| 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- | 155900 | halts | busycoq #108 (added 18 Nov; adapted from DeepMind's busycoq #93) |
| 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE | 181655 | halts | busycoq #109 (added 18 Nov; same engine from start A plus a detour lemma) |
| 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC--- | 127983 | halts | busycoq #100 by valu42 (added 19 Nov; our independent proof, same engine from start C, not submitted) |
| 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB--- | 67137 | halts | busycoq #102 by valu42 (added 19 Nov; our independent proof, same engine from start D, not submitted) |

All wording says the proofs are submitted and under review, not accepted.

## Posting a page

1. Upload the two images for the machine (Special:Upload), keeping the file names.
2. Create the page named after the machine and paste the `.wiki` file.
3. Preview, and check the points below.

## Links and templates (updated 18 Nov 2026 from the wiki export of 17 Nov)

Checked against the 519 page titles in `notes/bbchallenge-wiki-20261117.xml`, and the drafts now follow the conventions of the existing BB(6) machine pages:

* Each page starts with `{{machine|...}}`. In the lead, the machine name is written with `{{TM|...|halt}}` or `{{TM|...|non_halt}}`, as on other machine pages. `{{DISPLAYTITLE}}` is gone, since other pages don't use it.
* Links to the other drafted machines use `{{TM|...}}`. None of the nine machines has a page on the wiki yet, so those links stay red until the pages are created. 1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC--- links through `{{TM}}` to its existing page, which redirects to Beaver Math Olympiad (problem 10).
* Wiki links that exist there: `[[BB(6)]]`, `[[Holdouts lists|holdouts]]`, `[[Bouncer|bouncer]]`, `[[Counter|binary counters]]`, `[[Collatz-like]]`, `[[Beaver Math Olympiad]]`.
* Removed because the wiki has no such page: `[[busycoq]]` (now an external link to the GitHub repo, as other pages do) and `[[odometer]]` (now plain text).
* Categories: only `[[Category:BB(6)]]`. Holdouts, Halting machines, Non-halting machines and Bouncers are not categories on the wiki, so they were dropped.
* "Coq" is now "Rocq", the wiki's usual word.
* The export holds no Template pages, so `tools/Template_Machine.wiki` and `tools/Template_TM.wiki` are only local stand-ins for the screenshots.

## The local preview

MediaWiki 1.43 (cloned from GitHub) with SQLite on PHP's built-in server, with ParserFunctions, Cite, Math and TemplateStyles loaded and the Vector 2022 skin; screenshots by headless Chromium. It took about five minutes to set up in the cloud session and was not kept. To run one yourself, the quickest route is Docker: `docker run -p 8080:80 mediawiki:1.43`, finish the installer in the browser, then paste the drafts and upload the images.

## Images

`tools/tm.c` is a plain C simulator; `tools/render.py` and `tools/fit.py` draw the diagrams with Pillow. For the `_visits` images the run length is chosen so the tape stays under 450 cells wide (250 for the two twins), and every cell is drawn at two or three pixels, without averaging.

## Collatz-like holdouts as open problems (4 Dec 2026, not posted)

`articles/Collatz-like_holdouts_as_open_problems.wiki`: thirteen Beaver Math Olympiad style statements (fifteen
machines; the first card covers BMO 5's machine together with two new ones that share its map), for the
Collatz-like holdouts not on the BMO list yet, each equivalent by a kernel-checked Lean
theorem to the machine halting. Generated from `tools/number-theory/problem_cards.json` in busy-beaver-explorer by
`build_problem_cards.py --wiki`; the same cards, with the three that are already BMO problems (1, 2, 6), are on
`pages/holdouts/problem-cards.html`. Every statement passes `problem_cards.py check` (compared with direct simulation).
It could go to the wiki as its own page or as additions to the Beaver Math Olympiad page; outreach is on hold, so that
is the user's call.
