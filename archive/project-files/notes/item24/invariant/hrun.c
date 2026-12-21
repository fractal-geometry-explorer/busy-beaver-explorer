#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<24)
static unsigned char t[SZ];
static char L[1<<20],R[1<<20];
int main(int argc,char**argv){ long long maxn=atoll(argv[1]); int id=0;
 while(scanf("%s %s",L,R)==2){ memset(t,0,SZ); long p=SZ/2-strlen(L); for(long i=0;L[i];i++)t[p+i]=L[i]-'0'; long h=SZ/2; if(strcmp(R,"-"))for(long i=0;R[i];i++)t[h+i]=R[i]-'0';
  p=h; int s=0; long long i; int halted=0;
  for(i=0;i<maxn;i++){int r=t[p]; if(N[s][r]<0){halted=1;break;} t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<1||p>=SZ-1)break;}
  if(halted) printf("%d HALT %lld\n",id,i); id++; }
}
