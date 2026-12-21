#include <stdio.h>
#include <stdlib.h>
#define N (1<<23)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
// usage: dump STEPS EVERY -> "state left_outward right_outward" (trimmed), one line per sample
int main(int argc,char**argv){
  long long T=atoll(argv[1]),P=atoll(argv[2]); int h=N/2,s=0,lo=h,hi=h;
  static char buf[1<<20];
  for(long long i=0;i<T;i++){
    if(i%P==0){ int a=lo,b=hi; while(a<h&&!t[a])a++; while(b>=h&&!t[b])b--;
      int o=0; for(int j=h-1;j>=a;j--)buf[o++]='0'+t[j]; buf[o]=0; printf("%c %s ",'A'+s,o?buf:"-");
      o=0; for(int j=h;j<=b;j++)buf[o++]='0'+t[j]; buf[o]=0; printf("%s\n",o?buf:"-"); }
    int r=t[h]; if(S[s][r]<0){printf("HALT\n");return 0;}
    t[h]=W[s][r]; h+=M[s][r]; s=S[s][r]; if(h<lo)lo=h; if(h>hi)hi=h;
  }
}
