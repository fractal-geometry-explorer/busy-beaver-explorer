import os,struct,sys
d=os.environ.get("LR_CKPT",".")
b=open(os.path.join(d,"ck.bin"),"rb").read()
assert len(b)==1992, len(b)
m,k,bb,walls,starts,near=struct.unpack("<6Q",b[:48])
n,t,heur=struct.unpack("<3d",b[48:72])
assert m<2**60 and bb<2**60 and k<2**61, "range"
assert walls>=950442917888 and starts>=3801768907070, "counters"
assert 0<m+bb+k and 1e24<n<1e40 and t>n, "n,t"
print("ok m=%d k=%d b=%d walls=%d I=%d"%(m,k,bb,walls,m+2*k+bb))
