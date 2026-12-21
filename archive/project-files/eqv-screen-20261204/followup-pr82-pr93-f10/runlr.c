/* runlr M cfgfile MAXSTEPS [DUMPSTEP outfile] : run machine from "q h ltrunc rtrunc\ncells" config.
   Reports halt / hitting the truncated right edge; tracks left-record events (head reaching a new leftmost cell). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MARG 100000000LL
int main(int c,char**v){ const char*M=v[1]; int ns=(strlen(M)+1)/7,wr[8][2],dr[8][2],nx[8][2];
  for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*q=M+7*s+3*y; if(q[2]=='-'){nx[s][y]=-1;}else{wr[s][y]=q[0]-'0';dr[s][y]=q[1]=='R'?1:-1;nx[s][y]=q[2]-'A';}}
  FILE*f=fopen(v[2],"r"); char qs[4]; long long h; int lt,rt; if(fscanf(f,"%3s %lld %d %d ",qs,&h,&lt,&rt)!=4) return 1;
  long long n=0, capn=1<<20; char*buf=malloc(capn); int ch; while((ch=fgetc(f))=='0'||ch=='1'){ if(n==capn){capn*=2;buf=realloc(buf,capn);} buf[n++]=ch; }
  long long W=n+2*MARG; unsigned char*t=calloc(W,1); for(long long i=0;i<n;i++) t[MARG+i]=buf[i]-'0';
  long long lo=MARG, hi=MARG+n-1; /* leftmost cell of given config counts as visited boundary */
  long long hd=MARG+h; int q=qs[0]-'A'; long long MAX=atoll(v[3]); long long dump=c>4?atoll(v[4]):-1;
  long long lastlr=-1; int lastq=-1; long long nlr=0; long long i;
  for(i=0;i<MAX;i++){
    if(i==dump){ FILE*o=fopen(v[5],"w"); long long a=lo, b=hi; fprintf(o,"%c %lld %d %d\n",'A'+q,hd-a,0,rt); for(long long p=a;p<=b;p++) fputc('0'+t[p],o); fputc('\n',o); fclose(o); printf("dumped at %lld\n",i); }
    int y=t[hd]; int nq=nx[q][y]; if(nq<0){ printf("HALT at step %lld state %c head-lo %lld hi-head %lld\n",i,'A'+q,hd-lo,hi-hd); break; }
    t[hd]=wr[q][y]; hd+=dr[q][y]; q=nq;
    if(hd<lo){ lo=hd; lastlr=i+1; lastq=q; nlr++; if(lo<1){printf("left margin\n");break;} }
    if(hd>hi){ if(rt){ printf("REACHED truncated right edge at %lld\n",i); break;} hi=hd; if(hi>=W-1){printf("right margin\n");break;} }
  }
  if(i==MAX) printf("MAX at %lld\n",i);
  printf("left records %lld, last at step %lld (state after step %c); head now %lld from lo\n",nlr,lastlr,lastq>=0?'A'+lastq:'?',hd-lo);
}
