#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
// track: farthest 11 to the right of head (relative), farthest "000" to the left (relative), every 1 step (approx via sampling all steps for small runs)
int main(int argc,char**argv){
  long long to=atoll(argv[1]); int every=atoi(argv[2]);
  int h=N/2,s=0,lo=h,hi=h; int best11=0, best00=0, best000=0;
  for(long long i=0;i<to;i++){int r=t[h]; if(S[s][r]<0){printf("HALT %lld\n",i);return 0;} t[h]=W[s][r]; h+=M[s][r]; s=S[s][r]; if(h<lo)lo=h; if(h>hi)hi=h;
    if(i%every==0){
      for(int j=hi;j>h;j--) if(t[j]&&t[j-1]&&j-1>h){ if(j-1-h>best11){best11=j-1-h; printf("11 at +%d step %lld state %c\n",best11,i,'A'+s);} break;}
      for(int j=lo;j<h;j++) if(!t[j]&&!t[j+1]&&j+1<h && j>lo+2){ if(h-j>best00){best00=h-j; printf("00 at -%d step %lld\n",best00,i);} break;}
    }
  }
}
