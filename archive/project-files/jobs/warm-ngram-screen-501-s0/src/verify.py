import longrun
st = longrun.load(default={"done": {}, "nonhalt": []})
assert isinstance(st["done"], dict) and all(len(v) == 90 for v in st["done"].values())
