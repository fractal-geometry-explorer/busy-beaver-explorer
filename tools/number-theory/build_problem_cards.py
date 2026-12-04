"""Write pages/holdouts/problem-cards.html from problem_cards.json, and optionally a MediaWiki draft.

Each card states one Collatz-like holdout's halting question as a self-contained problem: no Turing machines needed
to read it. The statements are LaTeX (rendered on the page with KaTeX); the first terms are computed here from the
maps in problem_cards.py, the same code that `problem_cards.py check` compares with the machines; how far each
orbit has been followed and the heuristic come from open_problems.json.

usage: python3 tools/number-theory/build_problem_cards.py [--wiki OUT.wiki]
"""
import html
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(REPO, "pages", "holdouts", "problem-cards.html")
GH = "https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/"
sys.path.insert(0, HERE)
import problem_cards as P  # noqa: E402

KINDS = {"sparse": "landing on a sparse target", "euclid": "Euclid's algorithm with multiplication",
         "drift": "a counter driven by a 3/2 or 4/3 map", "dyadic": "Doucette sequences (2-adic valuation)",
         "epoch": "epochs on a budget"}

EXTRA_CSS = """
.pcards { display: grid; grid-template-columns: 1fr; gap: 14px; max-width: 900px; }
.pc { background: var(--surface); border: 1px solid var(--rule); border-radius: var(--r); padding: 16px 18px;
  display: grid; gap: 10px; }
.pc h3 { margin: 0; }
.pc .n { font-family: var(--font-display); font-size: 0.72rem; color: var(--muted); }
.pc .stmt { overflow-x: auto; }
.pc .ask { font-weight: 700; }
.pc dl { display: grid; grid-template-columns: minmax(7em, max-content) 1fr; gap: 6px 12px; margin: 0; }
.pc dt { font-family: var(--font-display); font-size: 0.72rem; color: var(--muted); padding-top: 3px; }
.pc dd { margin: 0; overflow-wrap: anywhere; }
.pc .terms { font-family: var(--font-display); font-size: 0.78rem; }
@media (max-width: 560px) { .pc dl { grid-template-columns: 1fr; } }
button.b { font: inherit; font-size: 0.85rem; padding: 3px 10px; border: 1px solid var(--rule); border-radius: var(--r);
  background: var(--surface); color: var(--ink); cursor: pointer; }
button.b:hover { border-color: var(--link); }
.toc { columns: 2; } @media (max-width: 560px) { .toc { columns: 1; } }
@media print { .pc { break-inside: avoid; } button.b, .crumb { display: none; } }
"""


def esc(s):
    return html.escape(s, quote=True)


def fmt(key, s):
    if key == "r20":
        return f"{s[0]}({s[1]}, {s[2]})"
    if key == "r21":
        return f"R{'₂' if s[2] else '₁'}({s[0]}, {s[1]})"
    if key == "r40":
        s = s[:3]
    if isinstance(s, tuple):
        return "(" + ", ".join(str(x) for x in s) + ")"
    return str(s)


def first_terms(card, n=10):
    keys = card["key"]
    if card["id"] == "sparse-f":
        out = []
        for start in (0, 1, 2):
            o, x = [start], start
            while len(o) < n:
                x = P.f(x); o.append(x)
            out.append(f"from {start}: " + ", ".join(map(str, o)) + ", ...")
        return out
    if not keys:  # Antihydra
        o, x = [], 8
        while len(o) < n:
            o.append(x); x = x + x // 2
        return [", ".join(map(str, o)) + ", ..."]
    c = P.CARDS[keys[0]]
    o = P.orbit(c, n - 1)
    return [", ".join(fmt(keys[0], s) for s in o) + ", ..."]


def plain(card):
    """The card as Markdown + LaTeX, for the copy button."""
    ms = ", ".join(m for m, _ in card["machines"])
    return (f"{card['title']}\n\n{card['statement']}\n\nQuestion. {card['question']}\n\n"
            f"(Equivalent to the halting of the BB(6) holdout{'s' if len(card['machines']) > 1 else ''} {ms} "
            f"from a blank tape; Lean proof in the busy-beaver-explorer repository.)")


def build():
    D = json.load(open(os.path.join(HERE, "problem_cards.json")))
    op = {x["m"]: x for x in json.load(open(os.path.join(HERE, "open_problems.json")))["machines"]}
    css = re.search(r"<style>(.*?)</style>",
                    open(os.path.join(REPO, "pages", "holdouts", "doucette-family.html")).read(), re.S).group(1)
    cards, toc = [], []
    for i, c in enumerate(D["cards"], 1):
        mlist = "".join(
            f'<li><code>{m}</code>{" (start " + esc(st) + ")" if st else ""} · <a href="{m}/explainer.html">explainer</a>'
            f' · <a href="{m}/proof-status.html">proof status</a></li>' for m, st in c["machines"])
        ev = "; ".join(f"{esc(op[m]['evidence'])}" for m, _ in c["machines"] if m in op)
        heur = " ".join(dict.fromkeys(esc(op[m]["heuristic"]) for m, _ in c["machines"] if m in op))
        lean = "<br>".join(f'<a href="{GH}{esc(x.split(" ")[0])}"><code>{esc(x)}</code></a>' for x in c["lean"])
        terms = "<br>".join(esc(t) for t in first_terms(c))
        toc.append(f'<li><a href="#{c["id"]}">{esc(c["title"])}</a></li>')
        cards.append(f"""<article class="pc" id="{c['id']}">
<p class="n">Problem {i} · {esc(KINDS[c['kind']])}</p>
<h3>{esc(c['title'])}</h3>
<div class="stmt">{esc(c['statement'])}</div>
<p class="ask">Question. {esc(c['question'])}</p>
<p>{esc(c['notes'])}</p>
<dl>
<dt>first terms</dt><dd class="terms">{terms}</dd>
<dt>checked</dt><dd>{ev or 'see the machine page'}</dd>
<dt>heuristic</dt><dd>{heur or 'see the machine page'}</dd>
<dt>machine{'s' if len(c['machines']) > 1 else ''}</dt><dd><ul>{mlist}</ul></dd>
<dt>Lean</dt><dd>{lean}</dd>
<dt>BMO</dt><dd>{esc(c['bmo'])}</dd>
</dl>
<p><button class="b" data-copy="{esc(plain(c))}">copy statement (Markdown + LaTeX)</button></p>
</article>""")
    n = len(D["cards"])
    nm = sum(len(c["machines"]) for c in D["cards"])
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Open-problem cards: Collatz-like holdouts for number theorists</title>
<meta name="description" content="{n} self-contained arithmetic problems, each equivalent to whether one of {nm} BB(6) holdouts halts, with first terms, how far each orbit has been checked, and the Lean theorem behind it.">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Atkinson+Hyperlegible:ital,wght@0,400;0,700;1,400&family=Martian+Mono:wght@400;500;700&display=swap">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<style>{css}{EXTRA_CSS}</style>
</head>
<body>
<main class="wrap">
<header class="top">
  <p class="crumb"><a href="../index.html">Busy Beaver Explorer</a> / <a href="index.html">holdouts</a> / problem cards</p>
  <p class="eyebrow">{n} problems, {nm} machines</p>
  <h1>Open problems for number theorists</h1>
  <p>Each card below is an arithmetic question that needs no Turing machines to read. Answering it decides
  whether one of the six-state machines bbchallenge has not settled halts from a blank tape: for every card, a Lean
  theorem checked by the kernel proves that the machine halts <em>if and only if</em> the answer is yes. All of them
  are open. They are written in the style of the bbchallenge wiki's Beaver Math Olympiad (BMO), and each card says
  whether it is already a BMO problem.</p>
</header>

<section class="verdict">
  <p><b>What is being asked.</b> In every card a simple map is iterated from one given start, and the question is
  whether the orbit ever meets an exact, thin set of states. Heuristically the answer is almost certainly no for
  most cards (the chance of a hit shrinks geometrically as the numbers grow), and almost certainly yes, far beyond
  any computation, for the two "budget" cards. Proving either is a problem of the same kind as the Collatz
  conjecture: maps like these can be undecidable in general (Conway), and the strongest results on Collatz (Tao)
  cover almost every start, never a given one.</p>
</section>

<section class="prose">
  <h2>The problems</h2>
  <ol class="toc">{''.join(toc)}</ol>
</section>

<section><div class="pcards">{''.join(cards)}</div></section>

<section class="prose">
  <h2>How the cards were checked</h2>
  <p>The cards restate maps that Lean proves exactly; each card names the theorem. To guard against slips in the
  restatement, <code>tools/number-theory/problem_cards.py check</code> codes each card's map as written here and runs
  the machine itself: the first terms of each orbit must appear, in order, as exact tapes of the run from blank
  tape (up to 41 terms per card), and for a few hundred small states per card the machine, started from that state's
  tape, must halt exactly when the card says stop and otherwise reach the card's next state. All cards pass. The
  "checked" line of each card is how far the orbit has been followed (from
  <a href="open-problems.html">the open-problems page</a>); the heuristic is a model, not a theorem.</p>
  <p>Not every Collatz-like holdout fits on a card yet. Several have a proved halts-iff map that takes a long rule
  table to state (the all-ones family, the base-6 digits machine, the nested counters); those, and the machines whose
  Lean statement is only one-directional, are on <a href="open-problems.html">the open-problems page</a>, with the
  ranking on <a href="number-theory.html">the number-theory page</a>.</p>
  <p>Source: <a href="{GH}tools/number-theory/problem_cards.json">problem_cards.json</a>, built by
  <code>tools/number-theory/build_problem_cards.py</code>.</p>
</section>
</main>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"
  onload="renderMathInElement(document.body, {{delimiters: [{{left: '$$', right: '$$', display: true}}, {{left: '$', right: '$', display: false}}], ignoredClasses: ['terms']}});"></script>
<script>
for (const b of document.querySelectorAll('button[data-copy]')) b.onclick = async () => {{
  try {{ await navigator.clipboard.writeText(b.dataset.copy); b.textContent = 'copied'; }}
  catch (e) {{ b.textContent = 'copy failed: select the text instead'; }}
  setTimeout(() => {{ b.textContent = 'copy statement (Markdown + LaTeX)'; }}, 2000);
}};
</script>
</body>
</html>
"""


def wikimath(s):
    s = re.sub(r"\$\$(.+?)\$\$", lambda m: '<math display="block">' + m.group(1).strip() + "</math>", s, flags=re.S)
    return re.sub(r"\$(.+?)\$", lambda m: "<math>" + m.group(1) + "</math>", s)


def build_wiki():
    D = json.load(open(os.path.join(HERE, "problem_cards.json")))
    out = ["<!-- DRAFT, not posted. Proposed Beaver Math Olympiad style statements for Collatz-like BB(6) holdouts. "
           "Generated by tools/number-theory/build_problem_cards.py --wiki; every statement is checked against the "
           "machine by tools/number-theory/problem_cards.py check. -->",
           "Each problem below is equivalent to whether a [[BB(6)]] [[Holdouts lists|holdout]] halts from a blank "
           "tape: a Lean proof (checked by the kernel) shows that the machine halts if and only if the answer is yes. "
           "Problems already on [[Beaver Math Olympiad]] are left out; the cards page lists those too.", ""]
    k = 0
    for c in D["cards"]:
        if c["bmo"].startswith("This is BMO"):
            continue
        k += 1
        tms = ", ".join("{{TM|" + m + "|undecided}}" + (f" (start {st})" if st else "") for m, st in c["machines"])
        out += [f"=== {k}. {c['title']} ===", f"Machine{'s' if len(c['machines']) > 1 else ''}: {tms}.", "",
                wikimath(c["statement"]), "", wikimath(c["question"]), "",
                "First terms: " + "; ".join(first_terms(c)), "", wikimath(c["notes"]),
                "", c["bmo"], "", "Lean: " + "; ".join(f"<code>{x}</code>" for x in c["lean"]), ""]
    out.append("[[Category:BB(6)]]")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    with open(OUT, "w") as f:
        f.write(build())
    print("wrote", OUT)
    if "--wiki" in sys.argv:
        p = sys.argv[sys.argv.index("--wiki") + 1]
        with open(p, "w") as f:
            f.write(build_wiki())
        print("wrote", p)
