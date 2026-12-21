// busy.c FILE i0 i1 PRE: B = busiest C cell over [PRE, PRE+500k) steps from preov line i
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ]; long long vis[SZ];
static char s[100000], tstr[5000];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int i0=atoi(argv[2]),i1=atoi(argv[3]); long long PRE=atoll(argv[4]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<i0)continue; if(li>=i1)break;
    memset(tp,0,sizeof tp); memset(vis,0,sizeof vis);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos;
    for(long long t=0;t<PRE+500000;t++){ int c=tp[p]; if(q==5&&c)break; if(t>=PRE&&q==2)vis[p]++; tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; }
    int B=0; for(int k=0;k<SZ;k++) if(vis[k]>vis[B])B=k;
    printf("%d %d\n",li,B-OFF); fflush(stdout);
  }
}
