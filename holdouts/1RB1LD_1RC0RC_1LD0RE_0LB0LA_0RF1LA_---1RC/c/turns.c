// The tapes at the turning points of COUNT consecutive trips from step FROM on: step, state, the 2,500 cells left of the
// head and the 300 cells from the head on.
//     gcc -O2 -o turns turns.c && ./turns 1e9 200 > turns.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SZ (1L<<22)
static unsigned char t[SZ];static long st[100000];
int main(int c,char**v){const char*M="1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC";long from=atof(v[1]);int K=atoi(v[2]);int cnt=0;
 for(int pass=0;pass<2;pass++){memset(t,0,SZ);long p=SZ/2,hi=p,turn=p,tn=0;int s=0,j=0,on=0;
  for(long n=0;;n++){if(pass&&n==st[j]){printf("%ld %c ",n,'A'+s);for(long i=p-2500;i<p;i++)putchar('0'+t[i]);putchar(' ');for(long i=p;i<p+300;i++)putchar('0'+t[i]);puts("");if(++j==K)return 0;}
   const char*e=M+s*7+t[p]*3;t[p]=e[0]-'0';p+=e[1]=='R'?1:-1;s=e[2]-'A';if(p<turn){turn=p;tn=n+1;}
   if(p>hi){if(turn<hi-60){if(on&&!pass){st[cnt++]=tn;if(cnt==K)break;}if(n>=from)on=1;}hi=p;turn=p;}}}}
