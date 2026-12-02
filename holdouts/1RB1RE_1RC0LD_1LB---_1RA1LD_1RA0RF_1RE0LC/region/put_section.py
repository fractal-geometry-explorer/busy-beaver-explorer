"""Put section.html into ../status.json as the explainer section "region", after "round".
Then rebuild with: python3 holdouts/build_pages.py 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC"""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); st = os.path.join(here, "..", "status.json")
d = json.load(open(st)); secs = d["explainer"]["sections"]
sec = {"id": "region", "eyebrow": "The irregular part", "heading": "The region, round by round",
       "html": open(os.path.join(here, "section.html")).read().rstrip("\n").split("\n")}
secs[:] = [s for s in secs if s["id"] != "region"]
secs.insert([s["id"] for s in secs].index("round") + 1, sec)
json.dump(d, open(st, "w"), indent=1, ensure_ascii=False); open(st, "a").write("\n")
