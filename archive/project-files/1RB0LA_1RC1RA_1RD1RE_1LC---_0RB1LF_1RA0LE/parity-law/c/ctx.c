#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<24; unsigned char*t;
// count windows: state, left W cells (far->near), right W cells (near->far) ; print those matching pattern given
int main(int c,char**v){long long T=atoll(v[1]); int S=v[2][0]-'A'; const char*pat=v[3]; // pattern on right incl head, e.g. "011"
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long n=0; int L=strlen(pat); int shown=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==S){ int ok=1; for(int i=0;i<L;i++) if(pat[i]!='.' && t[h+i]!=pat[i]-'0'){ok=0;break;}
    if(ok){ n++; if(shown<10){shown++; printf("%10lld ",k); for(long q=h-25;q<h;q++)putchar('0'+t[q]); printf("[%c]",'A'+st); for(long q=h;q<h+40;q++)putchar('0'+t[q]); printf("\n");}}}
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("count %lld\n",n);
}
