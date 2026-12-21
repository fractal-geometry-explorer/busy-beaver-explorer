import sys
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show, Halt
PAD=4
def zsend(X,m,st):
    """send with PAD zero words in front; returns X (leading zero words stripped), m, dz (zero words gained, negative = eaten)"""
    Y,m,s=sendS('0110'*PAD+X,m,st)
    z=0
    while Y.startswith('0110'): Y=Y[4:]; z+=1
    if z==0: raise Halt('ate all pad')
    return Y,m,z-PAD
