"""Put section.html into status.json as the explainer section "zones", after "big-picture"."""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); st = os.path.join(here, "..", "status.json")
d = json.load(open(st)); secs = d["explainer"]["sections"]
sec = {"id": "zones", "eyebrow": "One level up", "heading": "The tape as tokens and zones, at real checkpoints",
       "html": open(os.path.join(here, "section.html")).read().rstrip("\n").split("\n")}
secs[:] = [s for s in secs if s["id"] != "zones"]
i = [s["id"] for s in secs].index("big-picture") + 1
secs.insert(i, sec)
json.dump(d, open(st, "w"), indent=1, ensure_ascii=False); open(st, "a").write("\n")
