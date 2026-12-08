// Record-event fingerprints for block-emulation search.
// usage: rec <machine> <id> <maxsteps> <maxwidth> <outfile>
// At every step where the head enters a never-visited cell, output:
//   raw normal + mirror hash of (trimmed tape, head offset)  [kind=1]
//   for k=2..KMAX: decode tape into k-blocks aligned at head (head at block edge on the arrival side);
//   if every block is 0^k or one fixed word w (w nonzero) -> hash of decoded config [kind=k]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define KMAX 8
#define MINSPAN 12
#define MINONES 4
typedef struct { uint64_t h; uint64_t t; uint32_t id; uint8_t st, kind, mir, side; uint16_t w; uint16_t span; } __attribute__((packed)) Ev;
static int nw[6][2], nm[6][2], nn[6][2];
static uint8_t *tape; static long W;
static uint64_t hbits(const uint8_t *b, long n, long p){
  uint64_t h=1469598103934665603ULL;
  for(long i=0;i<n;i++){ h^=b[i]+1; h*=1099511628211ULL; h^=h>>29; }
  h^=(uint64_t)(p+1000000007LL)*0x9E3779B97F4A7C15ULL; h*=0xff51afd7ed558ccdULL; h^=h>>33;
  return h;
}
int main(int argc,char**argv){
  const char*M=argv[1]; uint32_t id=atoi(argv[2]); uint64_t maxs=strtoull(argv[3],0,10); W=atol(argv[4]);
  FILE*out=fopen(argv[5],"wb");
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*c=M+s*7+r*3; if(c[0]=='-'){nn[s][r]=-1;continue;}
    nw[s][r]=c[0]-'0'; nm[s][r]=c[1]=='R'?1:-1; nn[s][r]=c[2]-'A';}
  long L=4*W+64; tape=calloc(L,1); long pos=L/2, lo=pos, hi=pos; int st=0;
  uint8_t *buf=malloc(L), *dec=malloc(L);
  long first1=-1,last1=-1; // maintained lazily: recompute at events
  for(uint64_t t=0;t<maxs;t++){
    int r=tape[pos]; int ns=nn[st][r]; if(ns<0){ fprintf(stderr,"%s halts at %llu\n",M,(unsigned long long)t); break;}
    tape[pos]=nw[st][r]; pos+=nm[st][r]; st=ns;
    int side=0; if(pos<lo){lo=pos;side=-1;} else if(pos>hi){hi=pos;side=1;} else continue;
    if(hi-lo>W) break;
    // trimmed region
    long a=lo,b=hi; while(a<=b&&!tape[a])a++; while(b>=a&&!tape[b])b--;
    if(a>b) continue; long span=b-a+1; if(span<MINSPAN) continue;
    long ones=0; for(long i=a;i<=b;i++)ones+=tape[i]; if(ones<MINONES) continue;
    Ev e; memset(&e,0,sizeof e); e.t=t+1; e.id=id; e.st=st; e.side=side>0; e.span=span>65535?65535:span;
    e.kind=1; e.mir=0; e.h=hbits(tape+a,span,pos-a); fwrite(&e,sizeof e,1,out);
    for(long i=0;i<span;i++)buf[i]=tape[b-i];
    e.mir=1; e.h=hbits(buf,span,b-pos); fwrite(&e,sizeof e,1,out);
    e.mir=0;
    for(int k=2;k<=KMAX;k++){
      // block j covers [base + j*k, base+(j+1)*k); head block index 0
      long base = side>0 ? pos : pos-k+1;
      // block range covering a..b
      long jlo = (a-base)>=0 ? (a-base)/k : -(((base-a)+k-1)/k);
      long jhi = (b-base)>=0 ? (b-base)/k : -(((base-b)+k-1)/k);
      int wv=-1, ok=1; long nd=0;
      for(long j=jlo;j<=jhi;j++){ int v=0; for(int c=0;c<k;c++){ long x=base+j*k+c; v=v*2+(x>=0&&x<L?tape[x]:0);} 
        if(v){ if(wv<0)wv=v; else if(v!=wv){ok=0;break;} dec[nd++]=1;} else dec[nd++]=0; }
      if(!ok||wv<0) continue;
      // trim decoded
      long da=0,db=nd-1; while(da<=db&&!dec[da])da++; while(db>=da&&!dec[db])db--;
      long dones=0; for(long i=da;i<=db;i++)dones+=dec[i];
      if(dones<3 || db-da+1<6) continue;
      long dhead = -jlo; // decoded index of head block
      e.kind=k; e.w=wv; e.span=db-da+1; e.h=hbits(dec+da,db-da+1,dhead-da); fwrite(&e,sizeof e,1,out);
    }
  }
  fclose(out); return 0;
}
