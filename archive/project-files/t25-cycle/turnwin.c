#include <stdio.h>
#include <stdlib.h>
#define N (1<<25)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
// at big-scale turning points print: kind step state pos width leftwindow|rightwindow (K cells each side)
int main(int argc,char**argv){
  long long to=atoll(argv[1]); int H=atoi(argv[2]); int K=atoi(argv[3]);
  int h=N/2,s=0,lo=h,hi=h; int dir=1; int ext=h; long long ext_t=0; 
  // need config at extreme: store by re-simulating? simpler: record config when new extreme reached (copy window)
  static unsigned char win[4096]; int wst=0; long long wt=0; int wpos=0;
  for(long long i=0;i<to;i++){
    int r=t[h]; if(S[s][r]<0){printf("HALT %lld\n",i);return 0;}
    int newext = (dir==1 && h>ext) || (dir==-1 && h<ext);
    if(newext){ ext=h; ext_t=i; wst=s; wpos=h; for(int j=-K;j<K;j++){int p=h+j; win[j+K]=(p<lo||p>hi)?2:t[p];} }
    else if((dir==1 && h<ext-H)||(dir==-1 && h>ext+H)){
      printf("%s %lld %c %d %d ",dir==1?"max":"min",ext_t,'A'+wst,wpos-lo,hi-lo);
      for(int j=0;j<2*K;j++){ if(j==K)putchar('|'); putchar(win[j]==2?'_':'0'+win[j]);} putchar('\n');
      dir=-dir; ext=h; ext_t=i; wst=s; wpos=h; for(int j=-K;j<K;j++){int p=h+j; win[j+K]=(p<lo||p>hi)?2:t[p];}
    }
    t[h]=W[s][r]; h+=M[s][r]; s=S[s][r]; if(h<lo)lo=h; if(h>hi)hi=h;
  }
}
