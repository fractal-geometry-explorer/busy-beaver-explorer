#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]); const char*pat=v[2];
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0,prev=-1; long long H[4]={0}; int L=strlen(pat); int shown=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==0&&r==0&&prev==1){ int ok=1; for(int j=0;j<L;j++) if(t[h+j]!=pat[j]-'0'){ok=0;break;}
    if(ok){ long j=h-1,B=0; while(t[j]==1){B++;j--;} H[B%4]++;
      if(shown<6){shown++; printf("%lld ",k); for(long q=h-30;q<h;q++)putchar('0'+t[q]); printf("[A]"); for(long q=h;q<h+30;q++)putchar('0'+t[q]); printf("\n");} } }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  prev=st; t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("%s: open run (incl B's) mod4 counts %lld %lld %lld %lld\n",pat,H[0],H[1],H[2],H[3]);
}
