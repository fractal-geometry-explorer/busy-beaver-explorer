// One sweep of 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA for py/phasemap.py, with exact shift-rule acceleration.
// Same interface and results as sweep.c.  The tape is read as 2-cell blocks aligned to even indices.  For each
// (state, entry side, block) the run inside the block is precomputed; when the head leaves the block on the other
// side in the same state, a run of n equal blocks ahead is crossed in one go (each block is rewritten the same way
// and costs the same steps).  Runs are only crossed strictly left of the rightmost cell visited so far, so the
// end-of-sweep test (C reads 0 at p >= hi) cannot fire inside one; halting blocks are never accelerated.
// The zigzag d_zigzag (10 steps a pair, Lean-proved) is applied in one go, also only left of hi.
#include <string.h>
static const int W[12]={1,0,1,1,0,0,1,1,1,-9,0,1};
static const int Mv[12]={1,-1,1,1,1,1,-1,-1,-1,0,-1,-1};
static const int Nx[12]={1,5,2,1,3,2,4,5,3,-1,1,0};
// mac[s][side][blk]: side 0 = head on left cell entering from the left (moving right), 1 = right cell from right
static int mok[6][2][4], mval[6][2][4], msteps[6][2][4];
static int inited=0;
static void init(void){
  for(int s=0;s<6;s++)for(int side=0;side<2;side++)for(int b=0;b<4;b++){
    unsigned char c[2]={b&1,(b>>1)&1}; int p=side, st=s, n=0, ok=0;
    while(n<64){int e=st*2+c[p]; if(e==9)break; c[p]=W[e]; p+=Mv[e]; st=Nx[e]; n++;
      if(p<0||p>1){ ok = (st==s) && ((side==1&&p<0)||(side==0&&p>1)); break; } }
    mok[s][side][b]=ok; mval[s][side][b]=c[0]|(c[1]<<1); msteps[s][side][b]=n;
  }
  inited=1;
}
#define BLK(t,b) ((t)[2*(b)]|((t)[2*(b)+1]<<1))
long sweep(unsigned char*t,long cap,long p,long lo0,long*plo,long*phi,long*hstep){
  if(!inited) init();
  long hi=p,lo=lo0,i=0;int s=2;int dir=0; // dir of last move: -1 left, +1 right
  for(;;){int r=t[p];
    if(i>0&&s==2&&r==0&&p>=hi)break;
    if(dir==-1 && (p&1) && p>=1){ long b=p>>1; int v=BLK(t,b);
      if(mok[s][1][v]){ long bb=b; int nv=mval[s][1][v];
        while(bb-1>=0 && BLK(t,bb-1)==v) bb--;
        long n=b-bb+1; for(long k=bb;k<=b;k++){t[2*k]=nv&1;t[2*k+1]=nv>>1;}
        i+=n*msteps[s][1][v]; p=2*bb-1; if(2*bb<lo)lo=2*bb;
        if(p<lo){lo=p; if(p<0) return -2;}
        continue; } }
    else if(dir==1 && !(p&1)){ long b=p>>1; int v=BLK(t,b);
      if(mok[s][0][v] && 2*b+1<hi){ long bb=b; int nv=mval[s][0][v];
        while(2*(bb+1)+1<hi && BLK(t,bb+1)==v) bb++;
        long n=bb-b+1; for(long k=b;k<=bb;k++){t[2*k]=nv&1;t[2*k+1]=nv>>1;}
        i+=n*msteps[s][0][v]; p=2*bb+2;
        continue; } }
    if(s==3 && r==1 && p>=2 && t[p-1]==0 && t[p-2]==0){
      // d_zigzag (lean/Rules.lean): 0 0 D> (10)^n  ->  (11)^n 0 0 D>, 10 n steps, cells p-2 .. p+2n visited
      long n=0; while(p+2*n+2<hi && t[p+2*n]==1 && t[p+2*n+1]==0) n++;
      if(n>0){ memset(t+p-2,1,2*n); t[p+2*n-2]=0; t[p+2*n-1]=0;
        if(p-2<lo) lo=p-2; i+=10*n; p+=2*n; dir=1; continue; } }
    int e=s*2+r; if(e==9){*hstep=i;return -1;}
    t[p]=W[e];p+=Mv[e];s=Nx[e];i++;dir=Mv[e];
    if(p<lo){lo=p; if(p<0) return -2;}
    if(p>hi){hi=p; if(p>=cap-1) return -3;}
  }
  *plo=lo;*phi=hi;return i;
}

// Run-length packing of a tape slice for py/phasefast.py's cache (cells are 0 or 1).
// rle_enc: writes the run lengths to out (at most cap), returns the number of runs, or -1 if cap is too small.
long rle_enc(const unsigned char*t,long n,unsigned int*out,long cap){
  long k=0,i=0;
  while(i<n){long j=i; unsigned char b=t[i]; while(j<n&&t[j]==b) j++;
    if(k>=cap) return -1; out[k++]=(unsigned int)(j-i); i=j;}
  return k;
}
// rle_dec: fills out with runs alternating from bit first; returns the number of cells written.
long rle_dec(const unsigned int*runs,long k,int first,unsigned char*out){
  long p=0; unsigned char b=(unsigned char)first;
  for(long i=0;i<k;i++){ memset(out+p,b,runs[i]); p+=runs[i]; b^=1; }
  return p;
}
