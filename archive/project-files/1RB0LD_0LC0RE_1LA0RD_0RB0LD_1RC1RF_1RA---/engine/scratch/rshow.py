import sys
def rp(r):
    i=0; out=[]
    while i<len(r):
        if r[i:i+4]=='1010': out.append('X'); i+=4
        elif r[i:i+3] in ('010','110','100'): out.append({'010':'0','110':'1','100':'2'}[r[i:i+3]]); i+=3
        else: break
    return out,i
for l in open(sys.argv[1]):
    x=l.split(); lo=int(x[2]); p=int(x[3]); tp=x[6]; B=int(sys.argv[2])
    r=tp[B-lo+3:]
    out,i=rp(r)
    print(x[1][-12:], 'head',p-B,x[4],'eng',tp[B-lo-1:B-lo+3],'R:',''.join(out[:40]),'| junk at +%d:'%(i+3), r[i:i+20])
