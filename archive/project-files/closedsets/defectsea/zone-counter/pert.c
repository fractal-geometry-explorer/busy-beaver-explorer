#include "tm.h"
// pert MACHINE TAPEFILE FLIPPAIR(from right, -1 none) STEPS : start at D-turn config, run, report halt
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); FILE*f=fopen(v[2],"r"); static char buf[1<<24]; fscanf(f,"%s",buf);
 long long L=strlen(buf); long long fp=atoll(v[3]); long long N=atoll(v[4]);
 long long SZ=1LL<<26; unsigned char*t=calloc(SZ,1); long long base=SZ/2; for(long long i=0;i<L;i++) t[base+i]=buf[i]-'0';
 long long lo=base,hi=base+L-1,h=hi-1; int q=3;
 if(fp>=0){ long long p=hi-1-2*fp; // pair idx fp from right: cells p, p+1
   if(t[p]==0&&t[p+1]==0) t[p]=1; else if(t[p]==1&&t[p+1]==0) t[p]=0; else {printf("badpair\n");return 1;} }
 long long turns=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld turns %lld pos %lld len %lld\n",i,turns,h-lo,hi-lo+1);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; if(h<lo)lo=h; if(h>hi)hi=h; else if(ph==hi&&h<ph&&q==3) turns++;
  if(lo<1000||hi>SZ-1000){printf("OOB\n");return 1;} }
 printf("ok turns %lld len %lld\n",turns,hi-lo+1); return 0; }
