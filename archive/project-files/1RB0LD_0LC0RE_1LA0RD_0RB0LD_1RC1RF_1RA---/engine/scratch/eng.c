// eng.c FILE i0 i1 PRE POST: for each T line i0<=i<i1: run PRE steps (overflow + transient, logging LEFT and P2),
// then POST steps counting visits per cell; print the hub = cells visited >= POST/1000 times, with tape around.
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
  FILE*f=fopen(argv[1],"r"); int i0=atoi(argv[2]),i1=atoi(argv[3]); long long PRE=atoll(argv[4]),POST=atoll(argv[5]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<i0)continue; if(li>=i1)break;
    memset(tp,0,sizeof tp); memset(vis,0,sizeof vis);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int minp=OFF+lo; long long tov=-1;
    printf("== %d t=%.6s..e%d lo=%d len=%d\n",li,tstr,(int)strlen(tstr)-1,lo,L);
    for(long long t=0;t<PRE+POST;t++){
      int c=tp[p];
      if(q==5&&c==1){printf("HALT t=%lld\n",t);break;}
      if(q==2&&c==0&&tp[p+1]&&tp[p+2]){
        int lng=(tp[p-1]==1&&tp[p-2]==0&&tp[p-3]==1);
        printf("P2 %s dt=%lld a=%d\n",lng?"LONG":"short",t-tov,p-OFF);
      }
      if(t>=PRE)vis[p]++;
      tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c];
      if(p<minp){minp=p; tov=t;}
    }
    int a=-1,b=-1; for(int k=0;k<SZ;k++) if(vis[k]*1000>=POST){ if(a<0)a=k; b=k; }
    printf("ov at %lld; hub %d..%d (rel lo %d)\n",tov,a-OFF,b-OFF,a-minp);
    printf("  "); for(int k=a-40;k<a;k++)putchar('0'+tp[k]); printf(" ["); for(int k=a;k<=b;k++)putchar('0'+tp[k]); printf("] "); for(int k=b+1;k<b+41;k++)putchar('0'+tp[k]); printf("\n");
    printf("  visits:"); for(int k=a;k<=b;k++)printf(" %lld",vis[k]*1000/POST); printf("\n");
  }
}
