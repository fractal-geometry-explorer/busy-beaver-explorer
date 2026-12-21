"""From hand-made words e O3^k x 1 1_0 1$ (x = 1 mod 4), search every parity input a few rounds for a halt."""
import sys, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES
from endlayer import END, fmt, parse, split
M = FastModel(MACHINES[0])
def search(t, depth):
    fr = {t}; 
    for d in range(depth):
        nf = set()
        for w in fr:
            U = M.G(w)
            if isinstance(U, str): return d, w, U
            for y in (0,1): nf.add(split(U,y))
        fr = nf
    return None
pres = ['', '1 3_0 ', '3_2 ', '1 1 ', '1 3_2 ']
for pre in pres:
  for e in (2,4,6,8):
    for k in range(0,3):
      for x in (1,5,9,3,7):
        for mid in ('', '1 ', '3 '):
          s = f'{pre}{e} ' + '3 '*k + f'{mid}{x} 1 1_0 1$'
          r = search(parse(s), 4)
          if r: print('HALT', s, '| depth', r[0], 'from', fmt(r[1]), r[2])
print('done')
