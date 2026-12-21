#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long H[4][4][2]={0}; // gap mod4, seglen mod4 (cells), whether seg preceded by a gap (vs head region)
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%101==0){ long e=hi; while(e>h&&!t[e])e--; long i=h+2;
   while(i<=e && !(t[i]==0&&t[i+1]==0)) i++; // skip to first gap
   while(i<=e){ long g0=i; while(t[i]==0)i++; long G=i-g0; long s0=i; while(i<=e && !(t[i]==0&&t[i+1]==0)) i++; long S=i-s0; if(i>e) break; // seg s0..i-1, then next gap at i
     long g1=i; long G2=0; while(t[g1]==0&&g1<=e){G2++;g1++;} if(g1>e) break;
     H[G2%4][S%4][G%4==0]++; }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 for(int g=0;g<4;g+=2)for(int s=0;s<4;s++) printf("gap after %%4=%d seglen%%4=%d : prevgap2mod4 %lld prevgap0mod4 %lld\n",g,s,H[g][s][0],H[g][s][1]);
}
