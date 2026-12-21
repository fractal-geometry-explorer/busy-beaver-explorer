import sys; sys.path.insert(0,'tools/py')
from bbtools.symtm import prove, ProofError
m="1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---"
# (tp, g, (k, rep)) U = rep*u + k  with rep in {0,1,2}; blocks: list of ints or ('5^u'); low part str; d
FAM = [
 (0,1,(0,0),[1,3],'1',-1),
 (0,0,(0,0),[3],'1',0), (0,0,(1,0),[5],'1',1),
 (0,0,(2,2),[7,'5u',1],'1',0), (0,0,(3,2),[7,'5u',3],'1',1),
 (0,1,(1,1),[1,1,1],'u+1',2),
 (1,0,(0,0),[1,1,1],'1',1), (1,0,(1,2),[1,1,3,'5u',1],'1',0), (1,0,(2,2),[1,1,3,'5u',3],'1',1),
 (1,1,(0,0),[1,1,1,1],'1',0), (1,1,(2,2),[1,1,1,5,'5u',1],'1',0), (1,1,(1,2),[1,1,1,'5u',3],'1',1),
]
def blk(C): return " ".join("(111110)^u" if c=='5u' else "1"*c+" 0" for c in C).replace("1 1","1 1")
def sp(x): return " ".join(x)
out=[]
for tp,g,(k,r),C,ap,d in FAM[:int(sys.argv[1])] if len(sys.argv)>1 else FAM:
  for tail in ("gap","blank"):
    T = "(001001)^s" if tp==0 else "(001001)^s 0 0 1"
    gs = "1" if g==0 else "0 1"
    tl = ("0^h+6 1 R" if d==-1 else "0^h+5 1 R") if tail=="gap" else "0^inf"
    endr = (("0 0^h 1 R" if d in (0,-1) else "0 0^h+%d 1 R"%d) if tail=="gap" else "0^inf")
    bl=" ".join("(111110)^u" if c=='5u' else " ".join("1"*c)+" 0" for c in C)
    end=f"L 1 1 0 (101010)^s {bl} (111)^{ap} B> {endr}"
    name=f"xcoll_{'e' if tp==0 else 'o'}{g}_{k}_{r}_{tail}"
    ok=None
    for pre in range(k+1):
      U = " ".join(["0 0 1"]*pre) + (" (001)^u" if r==1 else " (001001)^u" if r==2 else "") + " " + " ".join(["0 0 1"]*(k-pre))
      start=f"L 0 1 1 A> 0 1 {T} {gs} {U} {tl}"
      start=" ".join(start.split())
      try:
        th=prove(m,name,start,end,doc=f"collision tp={tp} g={g} U={r}u+{k} {tail}",count_first=True,max_seg=40,rotate=True)[0]
        ok=th; break
      except Exception as e:
        err=str(e)[:200]
    print(name, "OK" if ok else "FAIL "+err, flush=True)
    if ok: out.append(ok)
open('/tmp/claude-0/x/thms.lean','w').write("\n\n".join(out))

EXTRA=[
 ("xcoll_e1_0_five_gap","L 0 1 1 A> 0 1 (001001)^s 0 1 0 0 0 0 0 1 (001)^v 0^h+3 1 R","L 1 1 0 (101010)^s 1 0 1 1 1 0 (111)^v+2 B> 0 0^h 1 R"),
 ("xcoll_e1_0_five_blank","L 0 1 1 A> 0 1 (001001)^s 0 1 0 0 0 0 0 1 (001)^v 0^inf","L 1 1 0 (101010)^s 1 0 1 1 1 0 (111)^v+2 B> 0^inf"),
]
for t2 in ("gap","blank"):
  for par in (0,1):
    T="(001001)^u" + ("" if par==0 else " 0 0 1")
    tl="0^h+5 1 R" if t2=="gap" else "0^inf"
    er=("0 0^h%s 1 R"%("" if par==0 else "+1")) if t2=="gap" else "0^inf"
    last="1 0" if par==0 else "1 1 1 0"
    EXTRA.append((f"xanom_unit_{par}_{t2}","0^inf (11)^c+1 0 1 0 1 1 1 B> 0 "+T+" "+tl,
       "0^inf 1 1 0 (10)^c 1 1 1 1 1 0 (111110)^u "+last+" 1 1 1 B> "+er))
for name,st,en in EXTRA:
    try:
        th=prove(m,name,st,en,doc=name,count_first=True,max_seg=40,rotate=True)[0]; out.append(th); print(name,"OK",flush=True)
    except Exception as e: print(name,"FAIL",str(e)[:200],flush=True)
open('/tmp/claude-0/x/thms.lean','w').write("\n\n".join(out))
