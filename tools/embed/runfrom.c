// runfrom <machine> <state> <tape 0/1 string> <headindex> <maxsteps>
// prints: halt|run <steps>, then a hash of the trimmed tape at each right record (one per line, at most 400)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int c,char**v){const char*M=v[1];int st=v[2][0]-'A';const char*T=v[3];long h=atol(v[4]);unsigned long long mx=strtoull(v[5],0,10);
 int nw[6][2],nm[6][2],nn[6][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*x=M+s*7+r*3;if(x[0]=='-'){nn[s][r]=-1;continue;}nw[s][r]=x[0]-'0';nm[s][r]=x[1]=='R'?1:-1;nn[s][r]=x[2]-'A';}
 long L=1<<22;uint8_t*tp=calloc(L,1);long off=L/2;long n=strlen(T);for(long i=0;i<n;i++)tp[off+i]=T[i]-'0';long pos=off+h,lo=off,hi=off+n-1;int nrec=0;
 for(unsigned long long t=0;t<mx;t++){int r=tp[pos];int ns=nn[st][r];if(ns<0){printf("halt %llu\n",t);return 0;}tp[pos]=nw[st][r];pos+=nm[st][r];st=ns;
  if(pos<=0||pos>=L-1){printf("edge %llu\n",t);return 0;}
  if(pos<lo)lo=pos; if(pos>hi){hi=pos; if(nrec<400){long a=lo,b=hi;while(a<=b&&!tp[a])a++;while(b>=a&&!tp[b])b--;uint64_t x=1469598103934665603ULL;for(long i=a;i<=b;i++){x^=tp[i]+1;x*=1099511628211ULL;}x^=(uint64_t)(pos-a)*0x9E3779B97F4A7C15ULL;fprintf(stderr,"%llx\n",(unsigned long long)x);nrec++;}}}
 printf("run %llu\n",mx);return 0;}
