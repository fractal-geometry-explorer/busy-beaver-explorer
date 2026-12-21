import re
def inc2(w, n=1):
    """apply n increments: digits . X b (a = hole) base 3 LSD first; a run of k markers passes each carry on as 2^(k-1) increments"""
    for _ in range(n):
        w = _inc(w)
    return w
def _inc(w):
    i=0
    while i<len(w) and w[i]=='b': i+=1
    k=i
    if i==len(w): return '.'*k+'X'
    c=w[i]
    if c=='|':
        j=i
        while j<len(w) and w[j]=='|': j+=1
        m=j-i
        if k==0:
            return w[:j]+inc2(w[j:],2**(m-1))
        return '.'*(k-1)+'X'+w[i:j]+inc2(w[j:],2**(m-1))
    if k==0:
        return {'.':'X','X':'b','a':'.'}[c]+w[1:]
    if c=='.': return '.'*k+'X'+w[i+1:]
    if c=='X': return '.'*(k-1)+'ab'+w[i+1:]
    if c=='a': return '.'*(k-1)+'a.'+w[i+1:]
