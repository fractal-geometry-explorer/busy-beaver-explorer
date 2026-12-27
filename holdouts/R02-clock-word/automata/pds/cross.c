// trip on random L1 words; measure crossing-sequence lengths (max over boundaries), and tick starts
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char*TAB="1LB---1LC1LF1RD1LE1RB1RD0LB0LC1LA0RF";
int W[6][2],D[6][2],S[6][2];
#define N 200000
unsigned char tp[N]; int cr[N];
int main(int argc,char**argv){
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TAB+(s*2+b)*3; if(t[0]=='-'){S[s][b]=-1;continue;} W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;S[s][b]=t[2]-'A';}
  int nblk=atoi(argv[1]); int maxd=atoi(argv[2]); int pc=atoi(argv[3]); int trials=atoi(argv[4]); srand(atoi(argv[5]));
  long hist[64]={0}; long res[4]={0}; int gmax=0;
  for(int t=0;t<trials;t++){
    memset(tp,0,N); memset(cr,0,sizeof cr);
    int G=8,p=G+7; int nb=1+rand()%nblk;
    for(int i=0;i<nb;i++){ int last=(i==nb-1); int c= last || (rand()%100<pc); int m=rand()%(maxd+1); int len=4*m+(c?2:1); for(int k=0;k<len;k++)tp[p++]=1; p++; }
    int wl=p; int pos=G+6,st=5; long n=0; int r=-1;
    while(n<2000000000L){
      int b=tp[pos]; if(S[st][b]<0){r=3;break;}
      int d=D[st][b]; tp[pos]=W[st][b]; int ns=S[st][b];
      cr[d>0?pos:pos-1]++; pos+=d; st=ns; n++;
      if(pos<G){r=1;break;}
      if(pos==G&&st==4&&tp[G]==1){r=0;break;}
      if(pos>N-4){r=2;break;}
    }
    res[r<0?2:r]++;
    int mx=0; for(int i=G+7;i<N&&i<wl+50;i++) if(cr[i]>mx)mx=cr[i];
    if(mx>gmax)gmax=mx;
    int k=0; while((1<<k)<mx)k++; hist[k]++;
  }
  printf("nblk<=%d maxd %d pc %d: ret %ld exit %ld cap %ld halt %ld; max crossing %d; log2 hist:",nblk,maxd,pc,res[0],res[1],res[2],res[3],gmax);
  for(int k=0;k<32;k++) if(hist[k]) printf(" %d:%ld",k,hist[k]); printf("\n");
}
