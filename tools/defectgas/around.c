#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ char*m=argv[1]; long long a=atoll(argv[2]),b=atoll(argv[3]); int every=atoi(argv[4]); int w=atoi(argv[5]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1<<26; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0; long c=0;
  for(long long n=0;n<b;n++){int r=tp[p]; if(H[st][r]){printf("HALT\n");return 0;}
    if(n>=a && (n-a)%every==0){ if(!c) c=p; printf("%11lld %6ld ",n,p-lo); for(long x=c-w;x<c+w;x++) putchar(x==p?'A'+st:'0'+tp[x]); putchar('\n'); }
    tp[p]=W[st][r]; p+=D[st][r]; st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p; }
}
