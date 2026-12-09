// detect overflow wave entering the final solid stretch: A> 1 0 0 1 1^m (0 1^6)^k 0^inf ; print t pos m k
#include <stdio.h>
#include <stdlib.h>
#define N (1<<22)
unsigned char tape[N]; int W[6][2],M[6][2],S[6][2];
int main(int argc,char**argv){const char*tm=argv[1]; long long mx=atoll(argv[2]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[2]=='-'){W[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}
  long long pos=N/2,hi=pos; int st=0;
  for(long long t=0;t<mx;t++){
    int b=tape[pos];
    if(st==0&&b==1&&tape[pos+1]==0&&tape[pos+2]==0&&tape[pos+3]==1&&hi-pos<400){
      long long i=pos+4; long long m=0; while(tape[i]==1){m++;i++;}
      int k=0, ok=1; while(i<=hi){ if(tape[i]!=0){ok=0;break;} int c=0; i++; while(tape[i]==1){c++;i++;} if(c==0 && i>hi) break; if(c!=6){ok=0;break;} k++; }
      if(ok && k>=1) printf("%lld pos %lld m %lld m%%4 %lld k %d\n",t,pos-N/2,m,m%4,k);
    }
    if(W[st][b]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=W[st][b]; pos+=M[st][b]; st=S[st][b]; if(pos>hi)hi=pos;}
}
