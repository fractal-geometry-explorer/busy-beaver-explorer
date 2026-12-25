// random small S-lists for machine id (0: 1RB0LE.. right records; 1: 1RB1LC.. left records). report halting ones. args id seed sec LIM maxk maxb
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define N (1<<17)
static unsigned char t[N];
int main(int c,char**v){const char*M[2]={"1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---","1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB"};int id=atoi(v[1]);const char*m=M[id];int nx[16],w[16],d[16];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*g=m+7*s+3*b;int i=2*s+b;if(g[0]=='-'){nx[i]=6;w[i]=1;d[i]=1;continue;}w[i]=g[0]-'0';d[i]=g[1]=='R'?1:-1;nx[i]=g[2]-'A';}
 srand48(atoi(v[2])*7919+id);double SEC=atof(v[3]);long LIM=atol(v[4]);int mk=atoi(v[5]),mb=atoi(v[6]);clock_t t0=clock();long q=0,H=0;
 while((clock()-t0)/(double)CLOCKS_PER_SEC<SEC){q++;int k=2+lrand48()%(mk-1);int bl[16];memset(t+N/2-6000,0,14000);int p0=N/2,p=p0;if(id==1)t[p++]=0;
  int B=2+lrand48()%mb;for(int i=0;i<k;i++){bl[i]=lrand48()%B;for(int j=0;j<bl[i];j++){t[p++]=1;t[p++]=0;}if(i<k-1){p++;t[p++]=1;t[p++]=1;p+=2;}}
  t[p++]=1;int s=4;if(id==1){p=p0;s=3;}long n;for(n=0;n<LIM;n++){int i=2*s+t[p];t[p]=w[i];p+=d[i];s=nx[i];if(s==6)break;if(p<N/2-5900||p>N/2+7900){n=LIM;}}
  if(n<LIM){H++;long sz=0;for(int i=0;i<k;i++)sz+=2*bl[i]+5;printf("%ld %ld :",sz,n);for(int i=0;i<k;i++)printf(" %d",bl[i]);puts("");}}
 fprintf(stderr,"id %d starts %ld halts %ld\n",id,q,H);}
