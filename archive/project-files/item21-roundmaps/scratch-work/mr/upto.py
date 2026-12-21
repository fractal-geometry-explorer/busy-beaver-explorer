import sys, re
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools import symtm
from bbtools.symtm import Config
M = sys.argv[3] if len(sys.argv) > 3 else '1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA'
m = Machine.parse(M)
c = Config.parse(sys.argv[1]); pat = re.compile(sys.argv[2]); first = [True]
def stop(cc):
    if first[0]: first[0] = False; return False
    return bool(pat.search(repr(cc)))
try:
    r = symtm.run(m, c, stop, max_moves=20000, rotate=True)
    print('STOP', r, 'steps', r.steps)
except Exception as e:
    print('ERR', type(e).__name__, e, '\n   at', c)
