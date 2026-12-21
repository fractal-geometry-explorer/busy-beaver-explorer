// simulate machine M (original naming) from blank; at sample times print state, left (outward from head), right (from head)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char t[N];
int main(int argc,char**argv){
  const char*m=argv[1]; long long T=atoll(argv[2]); long long every=atoll(argv[3]);
  int W[6][2],Mv[6][2],Nx[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=m+7*q+3*b; if(p[2]=='-'){Nx[q][b]=-1;continue;} W[q][b]=p[0]-'0';Mv[q][b]=p[1]=='R'?1:-1;Nx[q][b]=p[2]-'A';}
  long long h=N/2,lo=h,hi=h; int q=0;
  for(long long s=1;s<=T;s++){
    int b=t[h]; if(Nx[q][b]<0){printf("HALT %lld\n",s);return 0;}
    t[h]=W[q][b]; h+=Mv[q][b]; q=Nx[q][b]; if(h<lo)lo=h; if(h>hi)hi=h;
    if(s%every==0){ printf("%c ",'A'+q); for(long long i=h-1;i>=lo;i--)putchar('0'+t[i]); putchar('|'); for(long long i=h;i<=hi;i++)putchar('0'+t[i]); putchar('\n');}
  }
}
