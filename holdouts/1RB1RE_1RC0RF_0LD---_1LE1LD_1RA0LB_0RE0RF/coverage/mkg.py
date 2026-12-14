"""per-mode grammars from collapsed engine shapes"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import sys, collections
from collapse import load
TOK = {'D': '1(11)*00', 'S': '1(01)(01)*', 'DEF': '(10)*1*01101', 'PL': '10101010(10)*(11)*101101'}
X = '(' + '|'.join(TOK[k] for k in ('S', 'DEF', 'PL')) + ')'
def tok_rx(t):
    if t == 'X*': return X + X + '*'
    if t == 'D': return '(' + TOK['D'] + ')(' + TOK['D'] + ')*'
    plus = t.endswith('+'); b = t.rstrip('+')
    r = '(' + TOK.get(b, b) + ')'
    return r + r + '*' if plus else r
def shape_rx(s): return ''.join(tok_rx(t) for t in s.split())
def grammars(files):
    AL, AR = collections.Counter(), collections.Counter()
    for f in files:
        L, R = load(f); AL.update(L); AR.update(R)
    GL = {m: '|'.join(sorted({'(' + shape_rx(s) + ')' for (mm, s) in AL if mm == m})) for m in 'RLJ'}
    GR = {m: '|'.join(sorted({'(' + shape_rx(s) + ')' for (mm, s) in AR if mm == m})) for m in 'RLJ'}
    return GL, GR, AL, AR
