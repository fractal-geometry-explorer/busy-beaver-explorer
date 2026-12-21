import sys; sys.path.insert(0,'.')
import f05_run, cf
m=sys.argv[1]; N=float(sys.argv[2])
h,_,_=f05_run.run(m,N)
top=h.top
def lin(l):
    k=len(l); return [l[0]]+[l[i]-18*5**(i-1) for i in range(1,k-1)]+[l[-1]+12*5**(k-2)]
for i in range(1,len(top)):
    a=top[i-1][2]; b=top[i][2]
    if len(a)>=2 and list(b)==lin(list(a)): continue
    # find first differing index
    L=lin(list(a))
    j=0
    while j<min(len(L),len(b)) and L[j]==b[j]: j+=1
    print(i, "len",len(a),"->",len(b),"diff at",j, "| prev",a[max(0,j-2):j+3], "| lin",L[max(0,j-2):j+3],"| got",b[max(0,j-2):j+4])
