import os, sys, pickle, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import types
_here = os.path.dirname(os.path.abspath(__file__))
if not os.path.isdir(os.path.join(_here, 'bbtools')):
    _p = types.ModuleType('bbtools'); _p.__path__ = [_here]; sys.modules['bbtools'] = _p
import longrun, msim
st = longrun.load(default=None)
if st is None: sys.exit(0)
ep = st['epochs']
ok = all(ep[i][0] < ep[i+1][0] and ep[i][1] < ep[i+1][1] for i in range(len(ep)-1)) and st['sim'].steps >= (ep[-1][0] if ep else 0)
sys.exit(0 if ok else 1)
