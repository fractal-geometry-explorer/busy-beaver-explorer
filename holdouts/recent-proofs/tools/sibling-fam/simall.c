#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  const char*t=argv[1]; int st=argv[2][0]-'A'; long long N=atoll(argv[3]);
  int W[6][2],M[6][2],Q[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=t+s*7+b*3; if(p[2]=='-'){Q[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;Q[s][b]=p[2]-'A';}
  int SZ=1<<26; unsigned char*tp=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h;
  for(long long i=0;i<N;i++){
    int b=tp[h]; int q=Q[st][b]; if(q<0){printf("HALT %lld\n",i);return 0;}
    tp[h]=W[st][b]; h+=M[st][b]; st=q; if(h<lo)lo=h; if(h>hi)hi=h;
    if(h==lo && st==2 && tp[h]==0 && tp[h+1]==1 && tp[h+2]==0){
      // check (110)* 1111
      long long j=h+3;
      { printf("%lld ",i+1); for(long long k=h;k<=hi;k++)putchar('0'+tp[k]); putchar('\n'); }
    }
  }
  printf("done\n");
}
