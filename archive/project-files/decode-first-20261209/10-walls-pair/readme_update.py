import json, re
R = "/home/user/wt/m11/holdouts/"
N = json.load(open("/tmp/w/docs/numbers.json"))
for m, src, key in (("1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD", "/tmp/w/docs/m1_readme.md", "m1"),
                    ("1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF", "/tmp/w/docs/m2_readme.md", "m2")):
    p = R + m + "/README.md"
    s = open(p).read()
    new = open(src).read()
    for k, v in N[key]["readme"].items():
        new = new.replace(k, v)
    a = s.index("## What it does")
    b = s.index("## Pages")
    s = s[:a] + new + s[b:]
    s = s.replace("```sh\n. /etc/profile.d/lean.sh && holdouts/%s/lean/check.sh\n```" % m,
                  "```sh\n. /etc/profile.d/lean.sh && holdouts/%s/lean/check.sh\npython3 holdouts/%s/py/check_raysim.py\n```" % (m, m))
    # header line: analysed by hand -> decoded
    s = s.replace("Analysed by hand from the generated folder.", "Decoded on 9 December 2026: a ray among mirror walls (see below).")
    left = re.findall(r"\b[A-Z]{2,}\d\b|NSWEEPS\d|NEARSWEEPS\d", s)
    assert not left, left
    open(p, "w").write(s)
print("ok")
