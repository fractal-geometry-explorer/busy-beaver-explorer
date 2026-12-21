import sys, json; sys.path.insert(0, '/tmp/wr'); import wrscreen
m = sys.argv[1]
print(json.dumps(wrscreen.doorsV(m, nstates=50000, nper=20)), flush=True)
