/* near: run a machine from blank tape and count, each time the head is in state S reading 0, the next K cells to the
 * right (or, with a 5th argument L, to the left, nearest first) as a K-bit pattern.  usage: near MACHINE STEPS S K [L] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){ const char*m=v[1]; long long N=atoll(v[2]); int S0=v[3][0]-65, K=atoi(v[4]); int dir=(c>5&&v[5][0]==76)?-1:1;
 int W[8][2],D[8][2],S[8][2],ns=(strlen(m)+1)/7;
 for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*t=m+7*s+3*y; if(t[2]=='-'){S[s][y]=-1;}else{W[s][y]=t[0]-'0';D[s][y]=t[1]=='R'?1:-1;S[s][y]=t[2]-'A';}}
 long n=1L<<26; unsigned char*T=calloc(n,1); long p=n/2; int st=0; long long cnt[64]={0};
 for(long long i=0;i<N;i++){ int y=T[p]; if(st==S0&&y==0){int b=0; for(int k=1;k<=K;k++) b=b*2+T[p+k*dir]; cnt[b]++;}
   if(S[st][y]<0){printf("HALT %lld\n",i);break;} T[p]=W[st][y]; p+=D[st][y]; st=S[st][y]; if(p<2||p>n-10){printf("edge\n");break;} }
 for(int b=0;b<(1<<K);b++){ printf("%s%d ", "", b); for(int k=K-1;k>=0;k--) putchar('0'+((b>>k)&1)); printf(" %lld\n",cnt[b]); }
}
