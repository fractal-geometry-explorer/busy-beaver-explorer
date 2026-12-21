import re,glob,json,os
D='/home/user/cryptids/BusyBeaver/BB6/Accelerations/StackReduction/'
openm=set(l.strip() for l in open('open494.txt'))
out={}
for f in sorted(glob.glob(D+'M_*.lean')):
    m=os.path.basename(f)[2:-5].replace('HHH','---')
    s=open(f).read()
    i=s.find('audit_block_encoding :')
    rec={'open':m in openm}
    if i>=0:
        blk=s[i:i+2500]
        syms=re.findall(r'\[\(?(\d)(?: : Fin \d\))?\]\s*:\s*List \(Fin \d\)\)\s*\^\s*\(stride',blk)
        nums=re.search(r'⟨\s*((?:\d+,\s*){5,7}\d+)',blk)
        rec['dsym']=syms
        if nums: rec['nums']=[int(x) for x in nums.group(1).split(',')]
        rec['form']='pair' if 'maxSep' in blk else 'one'
    out[m]=rec
json.dump(out,open('lean_params.json','w'),indent=0)
ok=sum(1 for r in out.values() if r.get('nums') and r.get('dsym'))
print(len(out),'parsed',ok,'open',sum(r['open'] for r in out.values()))
for m,r in out.items():
    if not(r.get('nums') and r.get('dsym')): print(m, r)
