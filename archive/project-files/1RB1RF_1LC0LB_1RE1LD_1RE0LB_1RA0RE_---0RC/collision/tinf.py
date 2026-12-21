"""Infer the tail transducers: for a send into counter+tail, record the state in which the head first enters each tail
word and the word's final content; check that (state, word) determines (next state or stop, new word)."""
import sys, itertools, random
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH=CYC[3][0]
def run(pre, start_state, start_pos, tail_words, nrow=30):
    s=pre+''.join(tail_words)+'1001'*nrow+'1'
    t=[int(c) for c in s]+[0]*60
    base=len(pre); n=len(tail_words)+nrow
    entry={}; h=start_pos; st=start_state; steps=0
    while h>=0:
        if h>=base and (h-base)%4==0:
            w=(h-base)//4
            if w not in entry: entry[w]=st
        o=T[st][t[h]]
        if o is None: return None
        t[h],d,st=o; h+=d; steps+=1
        if steps>10**6: return None
    fin=[''.join(map(str,t[base+4*i:base+4*i+4])) for i in range(n+1)]
    return entry, fin, st
def infer(name, mk, alph, L=5, trials=3000):
    table={}; conflicts=0; stops=set()
    random.seed(1)
    for _ in range(trials):
        tw=[random.choice(alph) for _ in range(random.randint(0,L))]
        pre,st0,p0=mk()
        r=run(pre,st0,p0,tw)
        if r is None: print(name,'HALT/LONG on',tw); continue
        entry,fin,ret=r
        allw=tw+['1001']*30
        if not entry: continue
        last=max(entry)
        if last>=len(allw)-1: print(name,'reached row end on',tw); continue
        for i in range(last+1):
            key=(entry[i],allw[i]); val=(entry.get(i+1,'STOP') if i<last else 'STOP', fin[i])
            if key in table and table[key]!=val: conflicts+=1
            table[key]=val
        for i in range(last+1,len(allw)):
            if fin[i]!=allw[i]: conflicts+=1
    print('==',name,'conflicts',conflicts)
    for k in sorted(table): print('   ',k,'->',table[k])
    return table
ALPH=['1000','1001','1011']
# carry: marks then the saturated counter (phase 7) then tail; A enters at the first mark
infer('carry', lambda: ('1101'*2+PH[7],'A',8), ALPH)
# visits: zero words then counter at phase i; E enters at 0
for i in range(9):
    infer('visit from phase %d'%i, lambda i=i: ('0110'*2+PH[i],'E',0), ALPH)
