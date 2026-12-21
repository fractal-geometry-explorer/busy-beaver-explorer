import sys, random
exec(open('/tmp/wt/cmp5.py').read().split('pre=[]')[0])
random.seed(int(sys.argv[1])); res={}
for trial in range(int(sys.argv[2])):
    pre=[random.randint(7,30000) for _ in range(random.randint(0,2))]
    suf=[random.randint(2000,9000),3000000]
    for g in range(7,60000,2):
        W=relaxed['norm'](sum([[[0,x],[1,6]] for x in pre+[g]+suf],[]))
        LOGI.clear()
        try: rw,_=relaxed['predict'](W); rk='W'
        except Exception as e: rk=str(e); rw=None
        small=[(n,I) for n,I in LOGI if I<=8]
        if not small: continue
        ek,ew=real(W,1,3000000000)
        if ek=='W' and ew and ew[-1][0]==0: ew=ew[:-1]
        out=('match' if rw==ew else 'MISMATCH') if rk=='W' and ek=='W' else ('model:'+rk if ek=='W' else 'real:'+ek)
        for s in small: res.setdefault(s,{}).setdefault(out,0); res[s][out]+=1
for k in sorted(res): print(k,res[k])
