"""Decode an msimh SNAP or END line (24-cell blocks) into the words u, a, w."""
import sys
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import dec
def big(line,thr=40):
    p=line.split()
    if p[0] in('SNAP','END'): p=p[1:]
    if p[0].startswith('ms='): p=p[1:]
    if p[0]=='cap': p=p[2:]
    return p[0],dec.decode(' '.join(p),24)
