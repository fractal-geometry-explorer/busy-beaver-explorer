"""Shared look of the hand-written holdout pages (the same palette and type as the generated explainers).

BASE_CSS is the stylesheet of pages/holdouts/<machine>/two-counters.html, kept here so that newer hand pages
(halt.html, counter.html) can reuse it; HEAD gives the <head> block.
"""

FONTS = ('<link rel="preconnect" href="https://fonts.googleapis.com">\n'
         '<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>\n'
         '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Bricolage+Grotesque:opsz,wght@12..96,500;'
         '12..96,700&family=IBM+Plex+Sans:ital,wght@0,400;0,500;0,600;1,400&family=JetBrains+Mono:wght@400;600&display=swap">')

BASE_CSS = r"""
:root{
  --bg:#f5f6f8; --surface:#ffffff; --sunk:#eceef2; --line:#d9dce3; --line-strong:#b9bec9;
  --fg:#14171d; --fg2:#4a505c; --muted:#7a808c; --accent:#2350a8; --accent-soft:#e3eaf8;
  --ink:#1b2230; --cell0:#ffffff; --head:#d2551f;
  --kernel:#1c7a4d; --kernel-bg:#e2f3ea; --native:#2350a8; --native-bg:#e3eaf8;
  --computed:#9a6400; --computed-bg:#fbf0d9; --heur:#7a4fb5; --heur-bg:#efe8f8; --open:#b3363a; --open-bg:#f8e3e3;
  --display:"Bricolage Grotesque", "Avenir Next", system-ui, sans-serif;
  --body:"IBM Plex Sans", system-ui, -apple-system, "Segoe UI", sans-serif;
  --mono:"JetBrains Mono", ui-monospace, "SFMono-Regular", Menlo, monospace;
  color-scheme:light;
}
@media (prefers-color-scheme: dark){ :root:not([data-theme="light"]){
  --bg:#11141a; --surface:#181c24; --sunk:#0d1015; --line:#2a303b; --line-strong:#3c4452;
  --fg:#e9ecf2; --fg2:#b4bac6; --muted:#858c99; --accent:#8fb0f0; --accent-soft:#1d2a44;
  --ink:#dfe5f0; --cell0:#11141a; --head:#f08a55;
  --kernel:#5cc893; --kernel-bg:#14301f; --native:#8fb0f0; --native-bg:#1d2a44;
  --computed:#e7b453; --computed-bg:#33280f; --heur:#b99cf0; --heur-bg:#2a2040; --open:#f08488; --open-bg:#3a1c1e;
  color-scheme:dark; } }
:root[data-theme="dark"]{
  --bg:#11141a; --surface:#181c24; --sunk:#0d1015; --line:#2a303b; --line-strong:#3c4452;
  --fg:#e9ecf2; --fg2:#b4bac6; --muted:#858c99; --accent:#8fb0f0; --accent-soft:#1d2a44;
  --ink:#dfe5f0; --cell0:#11141a; --head:#f08a55;
  --kernel:#5cc893; --kernel-bg:#14301f; --native:#8fb0f0; --native-bg:#1d2a44;
  --computed:#e7b453; --computed-bg:#33280f; --heur:#b99cf0; --heur-bg:#2a2040; --open:#f08488; --open-bg:#3a1c1e;
  color-scheme:dark; }
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:16px/1.62 var(--body);
  padding-left:max(16px, env(safe-area-inset-left, 0px));padding-right:max(16px, env(safe-area-inset-right, 0px));padding-block:0 64px}
.wrap{max-width:1080px;margin:0 auto}
.col{max-width:68ch}
h1,h2,h3{font-family:var(--display);text-wrap:balance;line-height:1.15;margin:0}
h1{font-size:clamp(1.9rem,4.6vw,3rem);font-weight:700;letter-spacing:-.01em}
h2{font-size:clamp(1.4rem,3vw,1.85rem);font-weight:700;margin-bottom:.6rem}
h3{font-size:1.08rem;font-weight:700;margin:1.3rem 0 .4rem}
p{margin:.65rem 0}
a{color:var(--accent);overflow-wrap:anywhere}
code,.mono{font-family:var(--mono);font-size:.86em}
code{background:var(--sunk);padding:.08em .32em;border-radius:4px;overflow-wrap:anywhere}
section{padding-block:40px 8px;border-top:1px solid var(--line)}
header.hero{padding-block:44px 24px}
.crumb{font-size:.88rem;color:var(--muted);overflow-wrap:anywhere;margin:0 0 18px}
.machine-id{font-family:var(--mono);font-size:clamp(.78rem,2.2vw,1rem);color:var(--fg2);word-break:break-all;margin:.8rem 0 0}
.eyebrow{font:600 .74rem/1 var(--body);letter-spacing:.12em;text-transform:uppercase;color:var(--muted);margin-bottom:.7rem;display:block}
.lede{font-size:1.12rem;color:var(--fg2)}
.small{font-size:.88rem;color:var(--fg2)}
.ev{display:inline-flex;align-items:center;gap:.35em;font:600 .72rem/1 var(--body);letter-spacing:.04em;text-transform:uppercase;padding:.32em .55em;border-radius:999px;white-space:nowrap;vertical-align:.12em}
.ev.k{color:var(--kernel);background:var(--kernel-bg)} .ev.k::before{content:"\25C6"}
.ev.c{color:var(--computed);background:var(--computed-bg)} .ev.c::before{content:"\25B2"}
.ev.o{color:var(--open);background:var(--open-bg)} .ev.o::before{content:"?"}
.tw{overflow-x:auto;margin:1rem 0}
table{border-collapse:collapse;font-size:.9rem;font-variant-numeric:tabular-nums}
th,td{text-align:left;padding:.36rem .7rem;border-bottom:1px solid var(--line);vertical-align:top}
th{font-weight:600;color:var(--fg2);font-size:.78rem;letter-spacing:.03em}
td.num,th.num{text-align:right}
button,select,input[type=range]{font:inherit}
button{background:var(--surface);color:var(--fg);border:1px solid var(--line-strong);border-radius:8px;padding:.35em .8em;cursor:pointer;font-size:.9rem}
button:hover{border-color:var(--accent);color:var(--accent)}
button.on{background:var(--accent);color:var(--surface);border-color:var(--accent)}
button:disabled{opacity:.4;cursor:not-allowed}
.controls{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin:10px 0}
.controls input[type=range]{flex:1 1 260px;accent-color:var(--accent)}
.panel{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:16px;margin:16px 0}
"""


def head(title, description, extra_css=""):
    """The <head> of a hand page: title, description, fonts, base stylesheet plus extra_css."""
    import html
    return ('<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
            '<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">\n'
            f'<title>{html.escape(title)}</title>\n'
            f'<meta name="description" content="{html.escape(description)}">\n'
            f'{FONTS}\n<style>\n{BASE_CSS}{extra_css}\n</style>\n</head>\n')
