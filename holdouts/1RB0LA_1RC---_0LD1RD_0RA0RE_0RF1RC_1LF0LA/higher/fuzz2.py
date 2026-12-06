import random,subprocess,sys
L0="1^3 0^1 1^2 0^1 1^5 0^1 1^17 0^2 1^3 0^1 1^3 0^1 1^2 0^1 1^3 0^1 1^3 0^1 1^1"
TM="1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA"
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); lo=int(sys.argv[3]); first=int(sys.argv[4]); steps=sys.argv[5]
res={}
for t in range(N):
    k=random.randint(1,10); parts=[f"0^{random.randint(first,first*3)}","1^6"]
    for i in range(k):
        g=random.choice([random.randint(lo,lo+60),random.randint(lo,5000),random.randint(lo,10**6)])
        if g>0: parts.append(f"0^{g}")
        parts.append("1^6")
    R=' '.join(parts)
    out=subprocess.run(["./sim2",TM,steps,"",L0,R],capture_output=True,text=True).stdout
    key='HALT' if 'HALT' in out else ('runaway' if 'runaway' in out else 'ok')
    res[key]=res.get(key,0)+1
    if key!='ok': print(key,R,out.strip()[-60:],flush=True)
print(res)
