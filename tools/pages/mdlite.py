"""A small Markdown-to-HTML converter for the module docstrings of outside Lean files (DeepMind's cryptids).

Those docstrings are Markdown with TeX math ($...$, $$...$$). The pages here load no math renderer, so math is turned
into plain text with Unicode symbols and <sup>/<sub>, and display math goes into a <pre> block. Supported: headings
(shown as bold lines), paragraphs, "-" and "1." lists, ``` fences, `code`, **bold**, *italic*, [text](url) links.
Everything else is escaped.
"""
import html
import re

TEX = [
    (r"\dots", "…"), (r"\ldots", "…"), (r"\cdots", "⋯"), (r"\cdot", "·"), (r"\times", "×"), (r"\ge", "≥"),
    (r"\geq", "≥"), (r"\le", "≤"), (r"\leq", "≤"), (r"\ne", "≠"), (r"\neq", "≠"), (r"\to", "→"),
    (r"\rightarrow", "→"), (r"\mapsto", "↦"), (r"\infty", "∞"), (r"\approx", "≈"), (r"\equiv", "≡"),
    (r"\pmod", " mod"), (r"\bmod", " mod "), (r"\mod", " mod "), (r"\in", "∈"), (r"\lfloor", "⌊"),
    (r"\rfloor", "⌋"), (r"\lceil", "⌈"), (r"\rceil", "⌉"), (r"\iff", "⇔"), (r"\implies", "⇒"),
    (r"\land", "∧"), (r"\lor", "∨"), (r"\neg", "¬"), (r"\varepsilon", "ε"), (r"\epsilon", "ε"),
    (r"\alpha", "α"), (r"\beta", "β"), (r"\gamma", "γ"), (r"\delta", "δ"), (r"\lambda", "λ"), (r"\sigma", "σ"),
    (r"\sum", "Σ"), (r"\quad", "  "), (r"\qquad", "    "), (r"\,", " "), (r"\;", " "), (r"\!", ""), (r"\ ", " "),
    (r"\{", "{"), (r"\%", "%"), (r"\nu", "ν"), (r"\mu", "μ"), (r"\pi", "π"), (r"\tau", "τ"), (r"\}", "}"), (r"\langle", "⟨"), (r"\rangle", "⟩"), (r"\mid", "|"), (r"\vert", "|"),
]


def _tex(s, display=False):
    """TeX math to plain text (already HTML-escaped input, returns HTML)."""
    s = re.sub(r"\\(?:text|mathrm|mathbf|mathit|mathsf|operatorname|texttt|mathtt)\{([^{}]*)\}", r"\1", s)
    s = re.sub(r"\\(?:left|right|big|Big|bigg|Bigg)\b", "", s)
    s = re.sub(r"\\[td]frac(?![A-Za-z])", r"\\frac", s)
    s = re.sub(r"\\frac\{([^{}]*)\}\{([^{}]*)\}", r"(\1)/(\2)", s)
    s = re.sub(r"\\frac(\d)(\d)", r"\1/\2", s)
    s = re.sub(r"\\begin\{[a-z*]+\}|\\end\{[a-z*]+\}", "", s)
    s = s.replace("\\\\", "\n" if display else "; ")
    s = s.replace("&amp;", "  " if display else " ")
    for a, b in sorted(TEX, key=lambda x: -len(x[0])):
        s = re.sub(re.escape(a) + (r"(?![A-Za-z])" if a[-1].isalpha() else ""), b, s)
    for _ in range(4):  # nested exponents, innermost first
        s = re.sub(r"\^\{([^{}]*)\}", r"<sup>\1</sup>", s)
        s = re.sub(r"_\{([^{}]*)\}", r"<sub>\1</sub>", s)
    s = re.sub(r"\^([^\s{}<\\])", r"<sup>\1</sup>", s)
    s = re.sub(r"_\{([^{}]*)\}", r"<sub>\1</sub>", s)
    s = re.sub(r"(?<=[^\W\d_]|\))_([A-Za-z0-9])", r"<sub>\1</sub>", s)
    s = re.sub(r"\\([A-Za-z]+)", r"\1", s)
    s = re.sub(r"\\(?=\s|$)", "", s)
    s = re.sub(r"(?<!\\)[{}]", "", s)
    return s


def _inline(t):
    """One line or paragraph of Markdown to HTML."""
    parts = re.split(r"(`[^`]*`|\$[^$]+\$)", t)
    out = []
    for p in parts:
        if p.startswith("`") and p.endswith("`") and len(p) >= 2:
            out.append(f"<code>{html.escape(p[1:-1])}</code>")
        elif p.startswith("$") and p.endswith("$") and len(p) >= 2:
            out.append(_tex(html.escape(p[1:-1], quote=False)))
        else:
            e = html.escape(p, quote=False).replace("\\%", "%")
            e = re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)", lambda m: f'<a href="{html.escape(m.group(2))}">{m.group(1)}</a>', e)
            e = re.sub(r"(?<![\"=>])(https?://[^\s<)]+)", r'<a href="\1">\1</a>', e)
            e = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", e)
            e = re.sub(r"(?<![\w*])\*([^*\s][^*]*)\*(?![\w*])", r"<i>\1</i>", e)
            e = re.sub(r"(?<![\w_])_([^_\s][^_]*)_(?![\w_])", r"<i>\1</i>", e)
            out.append(e)
    return "".join(out)


def to_html(md):
    lines = md.replace("\r", "").split("\n")
    out, para, lst = [], [], None

    def flush():
        nonlocal para, lst
        if para:
            out.append(f"<p>{_inline(' '.join(x.strip() for x in para))}</p>")
            para = []
        if lst:
            tag, items = lst
            out.append(f"<{tag}>" + "".join(f"<li>{_inline(i)}</li>" for i in items) + f"</{tag}>")
            lst = None

    i = 0
    while i < len(lines):
        ln = lines[i]
        s = ln.strip()
        if s.startswith("```"):
            flush()
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith("```"):
                j += 1
            out.append("<pre>" + html.escape("\n".join(lines[i + 1:j]), quote=False) + "</pre>")
            i = j + 1
            continue
        if s.startswith("$$"):
            flush()
            body = s[2:]
            j = i
            if not (body.endswith("$$") and len(body) >= 2):
                j = i + 1
                while j < len(lines) and "$$" not in lines[j]:
                    body += "\n" + lines[j]
                    j += 1
                if j < len(lines):
                    body += "\n" + lines[j].split("$$")[0]
            else:
                body = body[:-2]
            txt = _tex(html.escape(body.strip("\n"), quote=False), display=True)
            txt = "\n".join(x.strip() for x in txt.split("\n") if x.strip())
            out.append(f"<pre>{txt}</pre>")
            i = j + 1
            continue
        if not s:
            flush()
        elif re.match(r"#{1,6}\s", s):
            flush()
            out.append(f"<p><b>{_inline(s.lstrip('#').strip())}</b></p>")
        elif re.match(r"[-*]\s", s) or re.match(r"\d+\.\s", s):
            tag = "ol" if s[0].isdigit() else "ul"
            if para:
                flush()
            if not lst or lst[0] != tag:
                flush()
                lst = (tag, [])
            lst[1].append(re.sub(r"^([-*]|\d+\.)\s+", "", s))
        elif lst and ln.startswith((" ", "\t")):
            lst[1][-1] += " " + s
        else:
            if lst:
                flush()
            para.append(s)
        i += 1
    flush()
    return "\n".join(out)
