import sys,pickle
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import *
from endlaws import FastModel, bfs
def ph(t):
    m,s=t
    if s==END: return None
    return (2*m-1+s)%4
