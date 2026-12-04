"""All models: the hand transcriptions in models.py plus counters-only rsys leanmaps not transcribed by hand."""
import glob, os
_HERE = os.path.dirname(os.path.abspath(__file__))
_LM = [os.path.join(_HERE, '..', 'rsys', 'leanmaps'), '/mnt/project-files/reduced-systems/leanmaps']
_LM = next((p for p in _LM if os.path.isdir(p)), _LM[0])
from models import MODELS as HAND
from rsys2isl import convert, NotPresburger
MODELS = list(HAND)
_have = {m['name'] for m in MODELS}
SKIPPED = {}
for p in sorted(glob.glob(os.path.join(_LM, '*.json'))):
    try: M = convert(p)
    except NotPresburger as e:
        SKIPPED[p] = str(e); continue
    if M['name'] in _have: continue
    M['lean'] = 'rsys ' + p.split('/')[-1] + ' (' + M['lean'] + ')'
    MODELS.append(M); _have.add(M['name'])
