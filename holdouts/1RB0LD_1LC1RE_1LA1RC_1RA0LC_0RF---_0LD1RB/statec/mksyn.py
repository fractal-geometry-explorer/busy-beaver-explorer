import sys
src,dst,m,K=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
L=open(src).read().split('\n')
j=[k for k,x in enumerate(L) if x.startswith('R ')][0]; n=int(L[j].split()[1])
items=[(w,int(c,16)) for w,c in (x.split() for x in L[j+1:j+1+n])]
big=[k for k,(w,c) in enumerate(items) if c>50]
im,im1=big[m-1],big[m]
assert items[im][0]=='101111111' and items[im1][0]=='101111111', (items[im],items[im1])
R=items[:im1]+[('101111111',10**K)]
print('cut digit',m,'count ~1e%d'%(len(str(items[im][1]))-1),'prefix',items[im+1:im1])
with open(dst,'w') as f:
    f.write('q 3 1\nstats 0 0 0 0\nextra synthetic m=%d K=1e%d from %s\n'%(m,K,src))
    f.write('L 1\n10010101010 1\n')
    f.write('R %d\n'%len(R))
    for w,c in R: f.write('%s %x\n'%(w,c))
