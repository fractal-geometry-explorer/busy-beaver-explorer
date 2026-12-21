#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// abstract stack system; stacks top at end. M bottom = zeros.
#define CAP (1<<26)
int *L,*M; long nl,nm;
static inline int mget(long i){ // i-th from top
  return (nm-1-i>=0)?M[nm-1-i]:0; }
static inline void mpop(){ if(nm>0) nm--; }
static inline void mpush(int x){ M[nm++]=x; }
#define HS (1<<20)
unsigned long long hk[HS]; long hc[HS];
void rec(unsigned long long k){unsigned long h=(k*0x9E3779B97F4A7C15ULL)>>44; while(hk[h]&&hk[h]!=k)h=(h+1)&(HS-1); hk[h]=k; hc[h]++;}
int main(int argc,char**argv){ long N=atol(argv[1]); L=malloc(4L*CAP); M=malloc(4L*CAP);
  int mode=2; // 0 BR 1 FL 2 EL
  nl=0; L[nl++]=1; nm=0; mpush(3); mpush(1);
  long n=0, maxv=0, passes=0;
  for(n=0;n<N;n++){
    if(mode==0){ int t=mget(0);
      if(t==0){ unsigned long long k=1; for(int i=0;i<6;i++)k=k*16+(mget(i)>15?15:mget(i)); k=k*16+ (nl? (L[nl-1]>15?15:L[nl-1]):15); k=k*16+(nl>1?(L[nl-2]>15?15:L[nl-2]):15); rec(k);}
      if(t>=2){ M[nm-1]=t-2; mpush(1); mode=1; }
      else if(t==1){ int u=mget(1); mpop(); mpop(); L[nl++]=u+1; if(u+1>maxv)maxv=u+1; }
      else { int c=mget(1); if(c>=1){ mpop(); if(nl)L[nl-1]++; else L[nl++]=0; mode=2;}
        else { int c2=mget(2); if(c2==0){ mpop();mpop();mpop(); mpush(1); if(nl)L[nl-1]++; else L[nl++]=0; mode=1;}
          else { printf("HALT-BR at %ld\n",n); return 0; } } }
      continue; }
    int c=M[nm-1]; if(nm==0||c<1){printf("BADTOP %ld\n",n);return 0;}
    if(c>maxv)maxv=c;
    if(mode==1){
      if(nl==0){ mpop(); L[nl++]=c; mode=0; passes++; continue;}
      int a=L[nl-1];
      if(a==0){printf("HALT-FL %ld\n",n);return 0;}
      if(a==1){ nl--; M[nm-1]=c+3; }
      else { L[nl-1]=a-2; M[nm-1]=c+2; mode=2; }
    } else {
      if(nl==0){ mpop(); L[nl++]=c+1; mode=0; passes++; continue;}
      int a=L[nl-1];
      if(a<=1){ nl--; mpush(a==0?1:2); mode=1; }
      else { L[nl-1]=a-2; mpush(1); }
    }
  }
  fprintf(stderr,"done %ld macro, passes %ld, maxv %ld, |M| %ld\n",n,passes,maxv,nm);
  for(long h=0;h<HS;h++) if(hk[h]){ unsigned long long k=hk[h]; int d[8]; for(int i=7;i>=0;i--){d[i]=k&15;k>>=4;} printf("BR@0 M=%d%d%d%d%d%d L=%d,%d  x%ld\n",d[0],d[1],d[2],d[3],d[4],d[5],d[6],d[7],hc[h]); }
}
