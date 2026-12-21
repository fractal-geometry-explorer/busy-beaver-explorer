// rsnap STEPS EVERY: at each first-new-rightmost (after a left visit) print step, and tape parsed into v-tokens (01)^(k-1)111 -> k ; others raw in []
#include <stdio.h>
#include <stdlib.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long max=atoll(v[1]); long every=atol(v[2]); long long from=argc>3?atoll(v[3]):0;
 int SZ=1<<26; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0; long cnt=0; int lastL=1;
 for(long long k=1;k<=max;k++){int b=t[h]; if(Nx[s][b]<0){printf("HALT %lld\n",k);return 0;} t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b];
  if(h<lo){lo=h;lastL=1;}
  if(h>hi){hi=h; if(lastL){lastL=0; cnt++; if(cnt%every||k<from) continue; printf("%lld %c ",k,'A'+s);
    long i=lo; // raw until first token: we parse greedily: token = (01)^j 111 then next char
    while(i<=hi){ long j=i; int kk=0; while(j+1<=hi && t[j]==0&&t[j+1]==1 && !(j+3<=hi && t[j+2]==1)) {j+=2;kk++;}
       if(j+2<=hi && t[j]==0&&t[j+1]==1&&t[j+2]==1&&t[j+3]==1 && kk>=0){ printf("%d ",kk+1); i=j+4; continue;}
       // raw char
       printf("[%d]",t[i]); i++; }
    printf(" h=%ld\n",h-lo);}}
 }}
