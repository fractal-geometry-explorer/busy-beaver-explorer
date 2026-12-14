import pickle
from model import *
ws=[l.split()[1] for l in open('kw.txt')]
Z=tok(ws[0][4:]); words=[tuple(Z)]
for r in range(600):
  Z=applyP(Z); Z=tok(''.join(Z).rstrip('0')); words.append(tuple(Z))
pickle.dump(words,open('words600.pkl','wb'))
import collections
print(collections.Counter(w[-1] for w in words))
print(collections.Counter(t for w in words for t in w[:-1]))
