import itertools,sys
def parse(t):
    T={}
    for i,s in enumerate(t.split('_')):
        for b in range(2):
            x=s[b*3:b*3+3]
            T[(chr(65+i),b)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,x[2])
    return T
def run(T,win,pos,st,lzero=False,maxs=2000):
    """simulate on finite window (list), head at pos. Returns ('L'|'R', state, window, steps) when head leaves window; None if halts/too long.
    lzero: left of window is infinite zeros (extend)."""
    win=list(win);n=0
    while n<maxs:
        if pos<0:
            if lzero: win.insert(0,0);pos=0
            else: return ('L',st,tuple(win),n)
        if pos>=len(win): return ('R',st,tuple(win),n)
        tr=T[(st,win[pos])]
        if tr is None: return None
        win[pos]=tr[0];pos+=tr[1];st=tr[2];n+=1
    return None
def words(maxlen,minlen=0):
    for L in range(minlen,maxlen+1):
        for w in itertools.product((0,1),repeat=L): yield w
