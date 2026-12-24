// generic TM runner: prints tape as 1-run lengths at extreme visits. usage: fast TNF steps side(L/R/B) skip count
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int c,char**v){ char*t=v[1]; long long n=atof(v[2]); char side=v[3][0]; long skip=atol(v[4]), cnt=atol(v[5]);
 int W[6][2],D[6][2],S[6][2];
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=t+i*7+b*3; if(p[0]=='-'){S[i][b]=-1;continue;} W[i][b]=p[0]-'0';D[i][b]=p[1]=='R'?1:-1;S[i][b]=p[2]-'A';}
 long pos=N/2,lo=pos,hi=pos; int st=0; long ev=0;
 for(long long s=1;s<=n;s++){int r=tape[pos]; if(S[st][r]<0){printf("HALT %lld\n",s);return 0;}
  tape[pos]=W[st][r]; pos+=D[st][r]; st=S[st][r];
  if(pos<lo||pos>hi){ int isL=pos<lo; if(pos<lo)lo=pos; else hi=pos;
   if(side=='B'||(side=='L'&&isL)||(side=='R'&&!isL)){ ev++; if(ev>skip&&ev<=skip+cnt){
     printf("%lld %c %c:",s,isL?'L':'R','A'+st);
     // print as raw if v[6]
     if(c>6){ for(long i=lo;i<=hi;i++){ if(i==pos)putchar('['); putchar('0'+tape[i]); if(i==pos)putchar(']');} }
     else { long run=0; for(long i=lo;i<=hi+1;i++){ if(i<=hi&&tape[i])run++; else { printf(" %ld",run); run=0;} } }
     putchar('\n'); } if(ev>skip+cnt) return 0; }
  }}
 return 0;}
