import sys, pickle, random, collections
import canon, expt
M="1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD"; K=4
seq=pickle.load(open('/tmp/claude-0/h100726/seq.pkl','rb'))
seq=[s for s in seq if s and not isinstance(s[0],str)]
keys={}
for s in seq: keys.setdefault(s[0],[]).append(s[1])
print(len(seq),'states',len(keys),'keys')
# sanity: replay 15 real transitions
ok=0
for i in range(20,35):
    r=expt.nxt(M,K,seq[i][0],seq[i][1])
    ok+= (r[0]==seq[i+1][0] and r[1]==seq[i+1][1] and r[2]==seq[i+1][2]-seq[i][2])
print('replay ok',ok,'/15')
