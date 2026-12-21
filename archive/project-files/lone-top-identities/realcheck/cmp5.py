import sys
P='/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py'
sys.path.insert(0,P)
import subprocess
exec('def real'+open('/tmp/wt/cmp.py').read().split('def real')[1].split('def model')[0])
src=open(P+'/round_check.py').read().split('real = int')[0]
LOGI=[]
relaxed={'LOGI':LOGI}; exec(src.replace("req(2 * a + 9 <= I <= 4**(a + 2), 'overflow I')","req(0 <= I <= 4**(a + 2), 'overflow I'); LOGI.append((a+2,I))"),relaxed)
pre=[]; suf=[2593,8727,3000000]
for g in list(range(9243,9245,2))+list(range(9785,9800,2))+list(range(17970,17985,2)):
    W=relaxed['norm'](sum([[[0,x],[1,6]] for x in pre+[g]+suf],[]))
    LOGI.clear()
    try: rw,_=relaxed['predict'](W); rk='W'
    except Exception as e: rk=str(e); rw=None
    small=[(n,I) for n,I in LOGI if I<2*n+5]
    ek,ew=real(W,1,3000000000)
    if ek=='W' and ew and ew[-1][0]==0: ew=ew[:-1]
    print(g,'small-I overflows',small,'->', ('match' if rw==ew else 'MISMATCH') if rk=='W' and ek=='W' else (rk,ek))
    if rw and ew and rw!=ew:
        d=[i for i,(a,b) in enumerate(zip(rw,ew)) if a!=b][:1]
        if d: i=d[0]; print('    first diff at',i,'model',rw[max(0,i-2):i+4],'real',ew[max(0,i-2):i+4])
