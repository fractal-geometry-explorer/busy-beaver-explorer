exec(open('/tmp/w/mid.py').read().split('random.seed(7); st={}')[0])
import os
OH=os.environ['OH']; OT=os.environ['OT']; NE=int(os.environ.get('NE','6'))
ts=Pt+list(OH)+list(OT)
for k in range(NE):
    print(k,'len',len(ts),'exc',exc(ts),'S(head)%.2f'%Sof(ts[:-17]),'top',''.join(x or '?' for x in ts[-17:]),flush=True)
    try: ts=toks(epoch(P+''.join(T[c] for c in ''.join(ts[40:]))))
    except Halt: print('HALT'); break
    if None in ts: print('nontoken',''.join(x or '?' for x in ts)); break
