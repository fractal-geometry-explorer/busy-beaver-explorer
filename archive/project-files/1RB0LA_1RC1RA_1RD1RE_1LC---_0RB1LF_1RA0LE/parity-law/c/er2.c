#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0,prev=-1; int shown=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==0&&r==1&&prev==1&&shown<25){ shown++; printf("%10lld ",k); for(long q=h-25;q<h;q++)putchar('0'+t[q]); printf("[A]"); for(long q=h;q<=hi+1&&q<h+40;q++)putchar('0'+t[q]); printf("\n"); }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  prev=st; t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
}
