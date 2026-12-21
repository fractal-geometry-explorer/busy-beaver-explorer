#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0,prev=-1,prevr=-1; long long cnt[4][2][8]={0}; // erase-start kind, leftrun parity
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==0&&r==1&&prev!=0){ // erase start: came from B (B1->A) or F (F0->1RA)
    long L=0; long i=h-1; while(t[i]==1){L++;i--;}
    long Z=0; i=h+1; while(t[i]==0&&i<=hi){Z++;i++;} int far=(i>hi);
    int kind = prev==1?0:(prev==5?1:2);
    cnt[kind][L%2][far?7:(Z<6?Z:6)]++;
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  prev=st; prevr=r;
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 const char*kn[3]={"fromB","fromF","other"};
 for(int a=0;a<3;a++)for(int b=0;b<2;b++){printf("%s leftrun%%2=%d:",kn[a],b); for(int z=0;z<8;z++) printf(" %lld",cnt[a][b][z]); printf("\n");}
}
