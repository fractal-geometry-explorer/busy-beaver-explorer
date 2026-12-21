#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<24; unsigned char*t;
// count occurrences of a cell pattern on the right side beyond offset OFF from head, sampled; also report gap length histogram preceding seg with first defect offset
int main(int c,char**v){long long T=atoll(v[1]); const char*pat=v[2]; int OFF=atoi(v[3]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; int L=strlen(pat); long long n=0, samples=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%7==0){ samples++; for(long i=h+OFF;i<=hi;i++){ int ok=1; for(int j=0;j<L;j++) if(t[i+j]!=pat[j]-'0'){ok=0;break;} if(ok) n++; } }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("%s: %lld in %lld samples\n",pat,n,samples);
}
