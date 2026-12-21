// win START N : after START steps print N steps of: step pos state window(-20..+20 around head) 
#include <stdio.h>
#include <stdlib.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long st=atoll(v[1]),n=atoll(v[2]); int wd=argc>3?atoi(v[3]):20; int SZ=1<<24; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h; int s=0;
 for(long long k=1;k<=st+n;k++){int b=t[h]; t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b]; if(h<lo)lo=h;
  if(k>st){printf("%lld %ld %c ",k,h-lo,'A'+s); for(long q=h-wd;q<=h+wd;q++){if(q==h)putchar('[');putchar('0'+t[q]);if(q==h)putchar(']');} putchar('\n');}}
}
