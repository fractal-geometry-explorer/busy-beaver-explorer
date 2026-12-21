from ex import *
import sys
from bbtools.symtm import Blank
def atend(c):
    r=canon(c.right)
    return c.state==2 and len(r)==1 and isinstance(r[0],Blank)
explore(sys.argv[1], None, maxm=int(sys.argv[2]) if len(sys.argv)>2 else 20000, pred=atend)
