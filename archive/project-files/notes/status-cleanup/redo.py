"""Redo the status cleanup on a fresh checkout if status-cleanup.patch no longer applies.
usage: cd busy-beaver-explorer && python3 /mnt/project-files/notes/status-cleanup/redo.py
Adds "decision": "open" to every status.json without one whose first verdict lead says open (others are listed,
not touched). The strip-function, decided.json and test changes are small: take them from the patch by hand."""
import glob, json, re
opens = re.compile(r"^(the question is )?open\b", re.I)
for f in sorted(glob.glob("holdouts/*/status.json") + glob.glob("bb6-*/status.json")):
    t = open(f).read(); s = json.loads(t)
    if "decision" in s:
        continue
    leads = [re.sub(r"<[^>]+>", "", m.group(1)).strip() for p in s.get("verdict", []) for m in [re.match(r"\s*<b>(.*?)</b>", p)] if m]
    if not (leads and opens.search(leads[0])):
        print("CHECK BY HAND:", f, leads[:1]); continue
    ind = re.search(r'\n( +)"', t).group(1); body = t.rstrip()
    new = body[:-1].rstrip() + ',\n' + ind + '"decision": "open"\n}' + t[len(body):]
    assert json.loads(new) == dict(s, decision="open")
    open(f, "w").write(new); print("fixed", f)
for f in glob.glob("holdouts/*/status.json"):
    if "LONGRUN_STEPS" in open(f).read():
        print("LONGRUN_STEPS still in", f, "(replace with the C run length its claims give)")
