import json,sys
def parseR_pos(s,base):
    out=[];i=0
    while i+4<=len(s):
        w=s[i:i+4]
        if w[:3]=='111': i+=4; continue
        j=i+1
        while j+3<=len(s) and not (s[j:j+3]=='111' and s[j-1]=='0'): j+=1
        out.append((base+i,s[i:j])); i=j
    return out
if __name__!="__main__": raise SystemExit
f=sys.argv[1]
for l in open(f):
    d=json.loads(l); t=d['tape'];lo=d['lo']; hub=int(d['model'].split('key=(')[1].split(',')[0])
    r=t.rstrip('0'); end=lo+len(r)-1
    defs=parseR_pos(t[hub+5-lo:],hub+5)
    # end structure: the last 3 defects '110' belong to the end; interior ones are '0'
    inter=[p for p,w in defs if w=='0']
    last=max(inter) if inter else None
    print('%.2e hub %4d end %4d lastdef %s  (end-last)%%2=%s  ndef %d  ends:%s'%(d['steps'],hub,end,last,(end-last)%2 if last else '-',len(inter),[w for p,w in defs if w!='0'][-4:]))
