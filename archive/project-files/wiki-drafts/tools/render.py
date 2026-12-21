import sys, subprocess, numpy as np
from PIL import Image
TM='/home/user/wiki/gen/tm'
STATE_COL=[(230,57,70),(42,157,143),(69,123,157),(244,162,97),(131,56,236),(233,196,106)]
def run(tnf, maxs, mode, N):
    out=subprocess.run([TM,tnf,str(maxs),mode,str(N)],capture_output=True).stdout
    rows=[]; i=0; L=len(out)
    while i<L:
        j=out.index(b'\n',i); hdr=out[i:j].split(); i=j+1
        if hdr[0]!=b'R': break
        st,q,p,lo,hi=map(int,hdr[1:]); n=hi-lo+1
        rows.append((st,q,p,lo,out[i:i+n])); i+=n+1
    return rows
def img_rows(rows, maxw=900, maxh=900, head=True, scale=None, xs=1, ys=1, avg=1):
    lo=min(r[3] for r in rows); hi=max(r[3]+len(r[4])-1 for r in rows)
    W=hi-lo+1; H=len(rows)
    a=np.zeros((H,W),np.float32)
    for y,(st,q,p,l,t) in enumerate(rows):
        a[y,l-lo:l-lo+len(t)]=np.frombuffer(t,np.uint8)
    # downsample
    fx=max(1,-(-W//maxw)); fy=max(1,-(-H//maxh))
    if (fx>1 or fy>1) and not avg:
        a=a[::fy,::fx]; head=False; fx=fy=1
    if fx>1 or fy>1:
        W2=W//fx*fx; H2=H//fy*fy
        a=a[:H2,:W2].reshape(H2//fy,fy,W2//fx,fx).mean(axis=(1,3))
        head=False
    if fx>1 or fy>1:
        import matplotlib
        cm=matplotlib.colormaps['magma_r']
        rgb=(cm(np.clip(a,0,1)*0.92)[...,:3]*255).astype(np.uint8)
        blank=(a==0)
        rgb[blank]=255
    else:
        g=(255-a*225).astype(np.uint8)  # 1 -> dark
        rgb=np.stack([g,g,g],-1)
    if head:
        for y,(st,q,p,l,t) in enumerate(rows): rgb[y,p-lo]=STATE_COL[q]
    im=Image.fromarray(rgb,'RGB')
    if scale is None:
        scale=max(1,min(maxw//(im.width*xs), maxh//(im.height*ys), 4))
    im=im.resize((im.width*scale*xs,im.height*scale*ys),Image.NEAREST)
    return im
if __name__=='__main__':
    tnf,maxs,mode,N,out=sys.argv[1:6]
    kw=dict(a.split('=') for a in sys.argv[6:])
    kw={k:int(v) for k,v in kw.items()}
    rows=run(tnf,int(maxs),mode,int(N))
    im=img_rows(rows,**kw); im.save(out); print(out,im.size,len(rows), rows[-1][0] if rows else None)
