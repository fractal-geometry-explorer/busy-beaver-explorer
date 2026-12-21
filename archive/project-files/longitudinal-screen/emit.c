#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define T (1<<22)
static unsigned char tape[T];
static unsigned char lmask[T],rmask[T];
static char stream[1<<24];
int ns[6][2],nw[6][2],nd[6][2];
long sim(long N,int rec,long bx,int dir,long*slen,long*mn_,long*mx_){
  memset(tape,0,T); if(!rec){memset(lmask,0,T);memset(rmask,0,T);}
  long pos=T/2,mn=pos,mx=pos;int s=0;long t,sl=0;
  for(t=0;t<N;t++){int b=tape[pos];int q=ns[s][b];if(q<0)break;
    tape[pos]=nw[s][b];
    if(nd[s][b]>0){ if(!rec)rmask[pos]|=1<<q; else if(dir>0&&pos==bx&&sl<(1<<24))stream[sl++]='A'+q; pos++;}
    else { if(!rec)lmask[pos-1]|=1<<q; else if(dir<0&&pos-1==bx&&sl<(1<<24))stream[sl++]='A'+q; pos--;}
    s=q; if(pos<mn)mn=pos; if(pos>mx)mx=pos; if(pos<2||pos>T-3)break;}
  if(slen)*slen=sl; if(mn_)*mn_=mn; if(mx_)*mx_=mx; return t;}
int pc(unsigned m){return __builtin_popcount(m);}
int main(int argc,char**argv){
  long N=atol(argv[1]); char id[64],tm[64];
  while(scanf("%63s %63s",id,tm)==2){
    for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*p=tm+s*7+b*3;
      if(p[2]=='-'){ns[s][b]=-1;nw[s][b]=1;nd[s][b]=1;}else{nw[s][b]=p[0]-'0';nd[s][b]=p[1]=='R'?1:-1;ns[s][b]=p[2]-'A';}}
    long mn,mx; sim(N,0,0,0,0,&mn,&mx);
    for(int dir=1;dir>=-1;dir-=2){
      // dir=1: emitter on left, transducer chain to the right: need lmask const for x>=bx
      long bx; 
      if(dir>0){bx=mx-1; while(bx>mn && pc(lmask[bx-1])<=1) bx--; }
      else {bx=mn; while(bx<mx-1 && pc(rmask[bx+1])<=1) bx++; }
      long chain = dir>0? (mx-bx):(bx-mn);
      long sl; sim(N,1,bx,dir,&sl,0,0);
      // eventual periodicity of second half
      long best=-1; long h=sl/2;
      for(long p=1;p<=2000 && p<h/2;p++){ long i; for(i=h;i+p<sl;i++) if(stream[i]!=stream[i+p])break; if(i+p>=sl){best=p;break;} }
      char pat[64]={0}; if(best>0){ int k=best<40?best:40; memcpy(pat,stream+h,k);} 
      printf("%s %s dir=%s bx=%ld chain=%ld width=%ld streamlen=%ld period=%ld pat=%s\n",id,tm,dir>0?"L->R":"R->L",bx-T/2,chain,mx-mn,sl,best,pat);
    }
    fflush(stdout);
  }
}
