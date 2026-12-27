// Every small tape at the rare case of lean/NormalForm.lean: J = 6..18, N = 0, up to six numbers 0, 3, ..., 12 on the
// left, and the three right ends.  Runs each for 30000 steps; prints the ones that halt.  Four parts:
//   rare_small PART   (PART = 0..3)   prints: steps before the halt, right end (0: 6 6 a, 1: 6 b, 2: 6 6 b), J, list from the head out
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SZ 60000
static unsigned char T[SZ];
int main(int c,char**v){int part=atoi(v[1]);long lim=30000;const char*M="1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD";int w[12],m[12],nn[12];for(int i=0;i<12;i++){const char*t=M+7*(i/2)+3*(i%2);w[i]=t[0]-'0';m[i]=t[1]=='R'?1:-1;nn[i]=t[0]=='-'?-1:t[2]-'A';}
 const char*Z[3]={"663","63111133","663111133"};long id=0,H=0;int LO=0,HI=SZ;
 for(int n=0;n<=6;n++){long tot=1;for(int i=0;i<n;i++)tot*=5;for(long y=0;y<tot;y++){int l[8];long a=y;for(int i=0;i<n;i++){l[i]=3*(a%5);a/=5;}if(n&&!l[n-1])continue;
  for(int J=6;J<=18;J+=3)for(int z=0;z<3;z++){if(id++%4!=part)continue;memset(T+LO,0,HI-LO);int p=SZ/2,lo=p;
   int xs[10],nx=0;for(int i=n-1;i>=0;i--)xs[nx++]=l[i];xs[nx++]=0;xs[nx++]=J;for(int e=0;e<nx;e++){p++;for(int i=0;i<xs[e];i++){T[p+2]=1;p+=3;}}
   int q=p-2;for(const char*s=Z[z];*s;s++){q+=*s-'0';T[q]=1;}LO=lo;HI=q+2;int s=2;
   for(long i=0;i<lim&&p>4&&p<SZ-4;i++){int e=2*s+T[p];if(nn[e]<0){H++;printf("%ld z%d J%d l",i,z,J);for(int k=0;k<n;k++)printf(" %d",l[k]);printf("\n");break;}T[p]=w[e];p+=m[e];s=nn[e];if(p<LO)LO=p;if(p>=HI)HI=p+1;}}}}
 printf("END cases %ld halts %ld\n",id/4,H);}
