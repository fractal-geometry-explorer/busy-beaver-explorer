// Affine block-length fingerprints.  usage: aff <machine> <id> <maxsteps> <maxwidth> <out.bin>
// At every new-cell step: runs of the trimmed tape, nearest the head first (the head is beyond one end).
// Key = hash(side-normalised list of 0-run lengths, number of 1-runs, the 1-run lengths l_i reduced to
// (l_i - l_0)/g with g = gcd of the differences).  Equal keys: same 0-runs, 1-run lengths related by l -> a l + b.
// Written twice: from the head's side (mir=0) and from the far side (mir=1).  Also records l_0 and g.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint64_t h; uint64_t t; uint32_t id; uint8_t st, mir, side, pad; uint32_t l0, g, nruns; } __attribute__((packed)) Ev;
static long gcdl(long a,long b){if(a<0)a=-a;if(b<0)b=-b;while(b){long t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  const char*M=argv[1]; uint32_t id=atoi(argv[2]); uint64_t maxs=strtoull(argv[3],0,10); long W=atol(argv[4]);
  FILE*out=fopen(argv[5],"wb"); int nw[6][2],nm[6][2],nn[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*c=M+s*7+r*3; if(c[0]=='-'){nn[s][r]=-1;continue;}
    nw[s][r]=c[0]-'0'; nm[s][r]=c[1]=='R'?1:-1; nn[s][r]=c[2]-'A';}
  long L=4*W+64; uint8_t*tape=calloc(L,1); long pos=L/2,lo=pos,hi=pos; int st=0;
  long *one=malloc(sizeof(long)*L), *zer=malloc(sizeof(long)*L);
  for(uint64_t t=0;t<maxs;t++){
    int r=tape[pos]; int ns=nn[st][r]; if(ns<0)break;
    tape[pos]=nw[st][r]; pos+=nm[st][r]; st=ns;
    int side=0; if(pos<lo){lo=pos;side=-1;} else if(pos>hi){hi=pos;side=1;} else continue;
    if(hi-lo>W)break;
    long a=lo,b=hi; while(a<=b&&!tape[a])a++; while(b>=a&&!tape[b])b--; if(a>b)continue;
    // runs from the head side
    long n1=0,n0=0; long i=(side>0)?b:a, step=(side>0)?-1:1;
    while((side>0)?(i>=a):(i<=b)){ long k=0; while(((side>0)?(i>=a):(i<=b))&&tape[i]){k++;i+=step;} one[n1++]=k;
      long z=0; while(((side>0)?(i>=a):(i<=b))&&!tape[i]){z++;i+=step;} if(z)zer[n0++]=z; }
    if(n1<4)continue;
    for(int mir=0;mir<2;mir++){
      // mir=1: read from the far end
      long g=0; long l0 = mir?one[n1-1]:one[0];
      for(long j=0;j<n1;j++){ long lj = mir?one[n1-1-j]:one[j]; g=gcdl(g,lj-l0);} if(g==0)continue;
      // need at least 3 distinct lengths
      uint64_t h=1469598103934665603ULL;
      for(long j=0;j<n0;j++){ long z = mir?zer[n0-1-j]:zer[j]; h^=(uint64_t)z+7; h*=1099511628211ULL; h^=h>>31; }
      h^=0xABCDEF; h*=1099511628211ULL;
      int distinct=0; long first_nz=0;
      for(long j=0;j<n1;j++){ long lj = mir?one[n1-1-j]:one[j]; long d=(lj-l0)/g; if(d&&!first_nz)first_nz=d; }
      long sg = first_nz<0?-1:1;
      for(long j=0;j<n1;j++){ long lj = mir?one[n1-1-j]:one[j]; long d=sg*(lj-l0)/g; if(d)distinct++; h^=(uint64_t)(d+1000003); h*=1099511628211ULL; h^=h>>29; }
      if(distinct<3)continue;
      { // skip low-information patterns: fewer than 3 distinct consecutive differences of the lengths
        long dv[3]; int nd=0;
        for(long j=1;j<n1 && nd<3;j++){ long a1 = mir?one[n1-j]:one[j-1], a2 = mir?one[n1-1-j]:one[j]; long dd=a2-a1; int seen=0; for(int q=0;q<nd;q++) if(dv[q]==dd) seen=1; if(!seen) dv[nd++]=dd; }
        if(nd<3) continue; }
      Ev e; memset(&e,0,sizeof e); e.h=h^(uint64_t)n1*0x9E3779B97F4A7C15ULL; e.t=t+1; e.id=id; e.st=st; e.mir=mir; e.side=side>0; e.l0=l0; e.g=g*sg>0?g:g; e.nruns=n1;
      fwrite(&e,sizeof e,1,out);
    }
  }
  fclose(out); return 0;
}
