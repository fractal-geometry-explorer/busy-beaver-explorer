// hub excursion extractor: hubx TM steps warm a maxexc > out
// hub = busiest cell of previous chunk, window [h-A,h+A]; an excursion = head leaves window to a side until it re-enters.
// output lines: side entry ret depth len  (side 0=L 1=R; ret '?' when forced end / halt), 'H h' at hub change
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define TW (1<<26)
static unsigned char tape[TW]; static unsigned int cnt[TW];
int main(int argc,char**argv){
  const char*tm=argv[1]; long long steps=atoll(argv[2]), warm=atoll(argv[3]); long long maxexc=atoll(argv[4]);
  int A=argc>5?atoi(argv[5]):2; long long CH=argc>6?atoll(argv[6]):(1<<20);
  int W[6][2],M[6][2],N[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=tm+s*7+r*3; if(p[2]=='-'){N[s][r]=-1;W[s][r]=0;M[s][r]=1;} else {W[s][r]=p[0]-'0';M[s][r]=p[1]=='R'?1:-1;N[s][r]=p[2]-'A';}}
  long long pos=TW/2,h=TW/2; int st=0; long long lo=pos,hi=pos;
  int inexc=0,eside=0,eent=0; long long edepth=0,elen=0,nexc=0; long long chunkend=CH; int pendingrehub=0;
  long long t;
  for(t=0;t<steps;t++){
    int r=tape[pos]; int ns=N[st][r];
    if(t>=warm) cnt[pos]++;
    if(ns<0){ if(inexc&&t>=warm) printf("%d %c ? %lld %lld\n",eside,'A'+eent,edepth,elen); printf("HALT %lld\n",t); return 0;}
    tape[pos]=W[st][r]; pos+=M[st][r]; st=ns;
    if(pos<=1||pos>=TW-2){printf("TAPE %lld\n",t);return 0;}
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    int inside = pos>=h-A && pos<=h+A;
    if(inexc){ elen++; long long d = eside? pos-(h+A): (h-A)-pos; if(d>edepth)edepth=d;
      if(inside){ if(t>=warm){printf("%d %c %c %lld %lld\n",eside,'A'+eent,'A'+st,edepth,elen); nexc++; if(nexc>=maxexc){printf("END %lld\n",t);return 0;}} inexc=0; }
    } else if(!inside){ inexc=1; eside= pos>h+A; eent=st; edepth=1; elen=1; }
    if(t>=chunkend){ pendingrehub=1; {long long w=4*(hi-lo); chunkend+= w>CH?w:CH;} }
    if(pendingrehub && (!inexc || elen>4*CH) && t>=warm){
      long long b=lo; unsigned int bc=0; for(long long p=lo;p<=hi;p++){ if(cnt[p]>bc){bc=cnt[p];b=p;} }
      memset(cnt+lo,0,sizeof(unsigned int)*(hi-lo+1));
      if(inexc){ printf("%d %c ? %lld %lld\n",eside,'A'+eent,edepth,elen); nexc++; inexc=0; }
      if(b!=h){ h=b; printf("H %lld\n",h-TW/2); inside = pos>=h-A && pos<=h+A; if(!inside){inexc=1;eside=pos>h+A;eent=st;edepth=1;elen=1;} }
      pendingrehub=0;
    } else if(pendingrehub && t<warm) pendingrehub=0;
  }
  printf("END %lld\n",t); return 0;
}
