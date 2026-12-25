// rows from stdin ("cells"), head A on last cell with a 1 to its right; prints for each: parity of the head's displacement at blank checkpoints, as runs parity:count, with the number of visits to the left end between
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char b[4000000];static char*t;
int main(int c,char**v){long max=atol(v[1]);long M=60000000,O=2000000;t=malloc(M);
static const int W[6][2]={{1,1},{1,1},{1,0},{1,1},{1,0},{1,-1}},D[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{1,0}},N[6][2]={{1,0},{2,4},{3,3},{0,2},{5,4},{0,0}};
while(scanf("%s",b)==1){long n=strlen(b);memset(t,0,M);for(long i=0;i<n;i++)t[O+i]=b[i]-'0';t[O+n]=1;long p=O+n-1,p0=p,hi=O+n,s;int q=0,par=-1,vis=0,wasleft=0;long cnt=0;
 for(s=0;s<max;s++){int y=t[p];
  if(p<O+30){if(!wasleft){vis++;wasleft=1;}}else if(p>O+1500)wasleft=0;
  if(q==3&&!y&&p==hi+1&&!t[p-9]){int ok=1;for(int i=1;i<=8;i++)ok&=t[p-i];if(ok){int r=(p-1-p0)&1;if(r!=par){if(cnt)printf("%d:%ld@%d ",par,cnt,vis);par=r;cnt=0;}cnt++;}}
  if(q==5&&y){printf("HALT ");break;}
  t[p]=W[q][y];if(p>hi&&t[p])hi=p;p+=D[q][y];q=N[q][y];if(p<5||p>M-5)break;}
 printf("%d:%ld@%d\n",par,cnt,vis);fflush(stdout);}}
