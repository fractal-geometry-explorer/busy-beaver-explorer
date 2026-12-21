#include <stdio.h>
#include <stdlib.h>
#define N (1<<22)
unsigned char tape[N]; int W[6][2],M[6][2],S[6][2]; long long H[N];
int main(int argc,char**argv){const char*tm=argv[1]; long long a=atoll(argv[2]),b2=atoll(argv[3]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[2]=='-'){W[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}
  long long pos=N/2; int st=0;
  for(long long t=0;t<b2;t++){int b=tape[pos]; if(t>=a) H[(pos*6+st)*2+b - (long long)0]+=0, H[pos]+= (st==atoi(argv[4])&&b==atoi(argv[5]));
    if(W[st][b]<0){printf("HALT\n");return 0;} tape[pos]=W[st][b];pos+=M[st][b];st=S[st][b];}
  for(long long i=0;i<N;i++) if(H[i]) printf("%lld %lld\n",i-N/2,H[i]);
}
