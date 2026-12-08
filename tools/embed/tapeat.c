#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){const char*M=v[1];unsigned long long n=strtoull(v[2],0,10);int nw[6][2],nm[6][2],nn[6][2];
for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*x=M+s*7+r*3;if(x[0]=='-'){nn[s][r]=-1;continue;}nw[s][r]=x[0]-'0';nm[s][r]=x[1]=='R'?1:-1;nn[s][r]=x[2]-'A';}
long L=1<<20;char*t=calloc(L,1);long p=L/2;int st=0;for(unsigned long long i=0;i<n;i++){int r=t[p];if(nn[st][r]<0)break;int ns=nn[st][r];t[p]=nw[st][r];p+=nm[st][r];st=ns;}
long a=0,b=L-1;while(!t[a])a++;while(!t[b])b--; if(p<a)a=p; if(p>b)b=p;
// RLE
printf("state %c head at %ld of [%ld..%ld]\n","ABCDEF"[st],p-a,0L,b-a);int cur=t[a],cnt=0;for(long i=a;i<=b;i++){if(i==p)printf("[H]");if(t[i]==cur)cnt++;else{printf("%d^%d ",cur,cnt);cur=t[i];cnt=1;}}printf("%d^%d\n",cur,cnt);}
