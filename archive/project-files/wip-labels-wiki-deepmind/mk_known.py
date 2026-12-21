"""Write holdouts/known.json from the old file plus the wiki export draft (known-refresh.json)."""
import json, sys
REPO = sys.argv[1]
old = json.load(open(f"{REPO}/holdouts/known.json"))
draft = json.load(open("/mnt/project-files/notes/wiki-refresh/known-refresh.json"))
GEM = "Marco Dos Santos's Gemini paper (arXiv 2610.22603)"
D = "Discord"
# machine: (name, description, credit) ; credit names where the work was first reported
NEW = {
 "1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC": ("", "potentially probviously halting, exponential runtime (Racheline, October 2025)", D),
 "1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD": ("", "holdout simulated past 10^190000 steps without halting; rules by Polygon", D),
 "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB": ("", "list-of-counters rules (Racheline, June 2024); equivalent to 1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0LF1LB", D),
 "1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD": ("chaotic 1D CA in a bell", "undecided; mxdys's name for it; the same behaviour from every start state", D),
 "1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF": ("", "holdout studied on Discord since December 2025, simulated to 2.3·10^14 steps", D),
 "1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF": ("", "holdout with similar behaviour from several start states; the other starts are holdouts too", "wiki"),
 "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---": ("BMO10", "Beaver Math Olympiad problem 10, unsolved", "wiki"),
 "1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA": ("", "potential Cryptid first analysed by Big_numbers on Discord, found again with Gemini by Marco Dos Santos; the wiki now lists it as proved to halt (Yeyito, Rocq, November 2026)", D + " and " + GEM),
 "1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE": ("", "looked chaotic and probviously halting; the wiki lists it as proved to halt (Yeyito, Rocq, November 2026)", D),
 "1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC": ("", "pseudorandom spaces on the right, possibly fractal (N1vi; runs by Robin Rovenszky)", "wiki"),
 "1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB": ("Space Needle-like", "Cryptid, probviously non-halting", "wiki"),
 "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA": ("potential Cryptid", "found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki", GEM),
 "1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE": ("BMO5, started in C", "the table of BMO5 (1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE) started in state C; its wiki page redirects there (mxdys, August 2024)", D),
 "1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE": ("BMO5, started in D", "the table of BMO5 (1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE) started in state D; its wiki page redirects there (mxdys, August 2024)", D),
}
# updates to old entries (name, description) where the wiki says more now
UPD = {
 "1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE": ("BMO5", "potential Cryptid, chaotic; Beaver Math Olympiad problem 5 (mxdys, August 2024)"),
 "1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE": ("BMO1", "potential Cryptid, chaotic: a piecewise affine map on (a, b); Beaver Math Olympiad problem 1 (June 2024)"),
 "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE": ("potential Cryptid", "chaotic, similar to BMO1"),
 "1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD": ("potential Cryptid", "probviously non-halting by a tape-parity argument, not verified (Racheline, October 2025)"),
 "1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA": ("BMO8", "potential Cryptid, chaotic; Beaver Math Olympiad problem 8, unsolved"),
 "1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE": ("probviously halting", "Cryptid: a 3-tuple (a, b, c) falls to (0, 0, c) or (0, 1, c) with equal chance, and (0, 0, c) halts (mxdys, July 2025)"),
}
CREDIT_OLD = {m: D for m in old if not m.startswith("_")}
CREDIT_OLD["1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"] = "wiki"
CREDIT_OLD["1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF"] = "wiki"
CREDIT_OLD["1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE"] = "wiki"

out = {"_source": "Names and one-line descriptions from the bbchallenge wiki, refreshed from a full export of 17 November "
       "2026 (519 pages; the first version read /wiki/Cryptids and /wiki/BB(6) on 8 November 2026). Each entry is "
       "[name, description, {page, categories, edited, credit}]: 'page' is the machine's wiki page (null if the wiki only "
       "mentions it on 'mentioned_on'), 'credit' says where the work was first reported: Discord (the bbchallenge "
       "server), Marco Dos Santos's Gemini paper (arXiv 2610.22603), or only the wiki itself. Heuristic labels of the "
       "community, not results of this repository."}
seen = set()
for m, v in old.items():
    if m.startswith("_"):
        continue
    name, desc = UPD.get(m, (v[0], v[1]))
    d = draft.get(m, {})
    meta = {"page": d.get("page"), "categories": d.get("categories", []), "edited": d.get("edited"), "credit": CREDIT_OLD[m]}
    if d.get("page") is None and d.get("mentioned_on"):
        meta["mentioned_on"] = d["mentioned_on"]
    out[m] = [name, desc, {k: x for k, x in meta.items() if x not in (None, [])}]
    seen.add(m)
for m, d in draft.items():
    if m.startswith("_") or m in seen:
        continue
    if m in NEW:
        name, desc, credit = NEW[m]
    elif d.get("page") is None:
        on = d["mentioned_on"]
        name, desc, credit = "", "no wiki page of its own; mentioned on the page" + ("s " if len(on) > 1 else " ") + ", ".join(on), "wiki"
    else:
        raise SystemExit("unhandled " + m)
    meta = {"page": d.get("page"), "categories": d.get("categories", []), "edited": d.get("edited"), "credit": credit}
    if d.get("page") is None and d.get("mentioned_on"):
        meta["mentioned_on"] = d["mentioned_on"]
    if d.get("redirect_from"):
        pass
    out[m] = [name, desc, {k: x for k, x in meta.items() if x not in (None, [])}]
missing = set(NEW) - set(out)
assert not missing, missing
hold = {l.split()[1] for l in open("/mnt/project-files/BB6_holdouts_608.txt") if len(l.split()) > 1}
assert all(m in hold for m in out if not m.startswith("_")), [m for m in out if m not in hold and not m.startswith('_')]
with open(f"{REPO}/holdouts/known.json", "w") as f:
    f.write("{\n")
    items = list(out.items())
    for i, (k, v) in enumerate(items):
        f.write(f" {json.dumps(k)}: {json.dumps(v, ensure_ascii=False)}" + (",\n" if i < len(items) - 1 else "\n"))
    f.write("}\n")
print(len(out) - 1, "entries")
