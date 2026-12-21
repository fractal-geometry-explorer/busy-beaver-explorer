// like resume, but print tape whenever state A reads 1 and left 6 cells are 000111 (prefilter) ; limit lines
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,1},{1,1},{1,1},{0,0},{1,0},{1,-1}};
static const int D[6][2]={{1,1},{-1,-1},{1,-1},{-1,-1},{-1,1},{-1,0}};
static const int S[6][2]={{1,0},{2,4},{0,3},{1,2},{5,4},{1,-1}};
#define SZ (1<<20)
unsigned char tape[SZ];
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]); long long maxl=atoll(argv[2]); long long skip=argc>3?atoll(argv[3]):0;
  char st_c; long long hidx; static char buf[SZ];
  if(scanf(" %c %lld %s",&st_c,&hidx,buf)!=3) return 1;
  int st=st_c-'A'; long long base=SZ/2; long long len=strlen(buf);
  for(long long i=0;i<len;i++) tape[base+i]=buf[i]-'0';
  long long h=base+hidx, lo=base, hi=base+len-1, lines=0;
  for(long long k=1;k<=maxs;k++){
    int r=tape[h]; if(S[st][r]<0){printf("HALT %lld\n",k);return 0;}
    int ns=S[st][r]; tape[h]=W[st][r]; h+=D[st][r]; st=ns;
    if(h<lo)lo=h; if(h>hi)hi=h;
    if(k>skip && st==0 && tape[h]==1 && tape[h-1]==1&&tape[h-2]==1&&tape[h-3]==1&&tape[h-4]==0&&tape[h-5]==0&&tape[h-6]==0){
      printf("%lld h=%lld ",k,h-base); for(long long x=lo;x<h;x++)putchar('0'+tape[x]); printf(" | "); for(long long x=h;x<=hi&&x<h+60;x++)putchar('0'+tape[x]); printf("\n");
      if(++lines>=maxl) return 0;
    }
  }
}
