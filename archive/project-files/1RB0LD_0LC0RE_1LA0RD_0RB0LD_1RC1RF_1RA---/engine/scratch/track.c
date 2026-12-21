// track.c FILE idx STEPS WIN: every WIN steps print busiest (cell,state) in that window, min and max position
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ]; int vis[SZ][6];
static char s[100000], tstr[5000];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int idx=atoi(argv[2]); long long STEPS=atoll(argv[3]); int WIN=atoi(argv[4]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<idx)continue;
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int mn=p,mx=p; int glo=OFF+lo, ghi=OFF+lo+L-1;
    printf("t=%.5s..e%d lo=%d hi=%d pos=%d\n",tstr,(int)strlen(tstr)-1,lo,lo+L-1,pos);
    for(long long t=0;t<STEPS;t++){
      int c=tp[p]; if(q==5&&c){printf("HALT\n");return 0;}
      if(q==2&&c==0&&tp[p+1]&&tp[p+2]) printf("   P2%s at t=%lld a=%d\n",(tp[p-1]&&!tp[p-2]&&tp[p-3])?"LONG":"short",t,p-OFF);
      if(q==4&&c==1) printf("   E1 at t=%lld pos=%d\n",t,p-OFF);
      vis[p][q]++; tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; if(p<mn)mn=p; if(p>mx)mx=p;
      if(p<glo){glo=p;printf("   LEFTEND t=%lld lo=%d\n",t,p-OFF);} if(p>ghi){ghi=p;printf("   RIGHTEND t=%lld hi=%d\n",t,p-OFF);}
      if((t+1)%WIN==0){ int bc=0,bs=0; for(int k=mn;k<=mx;k++)for(int z=0;z<6;z++){if(vis[k][z]>vis[bc][bs]){bc=k;bs=z;}}
        printf("%9lld busiest %d%c (%d) range %d..%d\n",t+1,bc-OFF,'A'+bs,vis[bc][bs],mn-OFF,mx-OFF);
        for(int k=mn;k<=mx;k++)for(int z=0;z<6;z++)vis[k][z]=0; mn=mx=p; }
    }
    break;
  }
}
