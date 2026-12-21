import sys, json, os; sys.path.insert(0, '/tmp/wr'); import wrscreen
m = sys.argv[1]
r = wrscreen.orbit(m, int(1e8), 1000, 150)
c = wrscreen.cycles(m, 100000)
r['cycle'] = c['candidate']; r['cycle_horizon'] = c['horizon']
print(json.dumps(r), flush=True)
