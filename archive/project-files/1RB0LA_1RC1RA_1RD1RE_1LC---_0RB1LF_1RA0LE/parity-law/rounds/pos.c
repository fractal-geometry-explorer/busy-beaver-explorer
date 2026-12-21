// at D-turn samples: positions of irregular tokens: left blocks (index from head, index from left end), right tokens (chain index from head, from end)
#include <stdio.h>
#include <stdlib.h>
int N=1<<27;
int main(int c,char**v){long long T=atoll(v[1]); int show=atoi(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; int ns=0;
 long long every=T/show; long long last=-every; static long bl[1<<22]; static long ck[1<<22],cz[1<<22];
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0 && k-last>=every){ last=k;
    int nb=0; long i=h-1; while(1){ long e=i; while(i>=lo&&t[i])i--; long L=e-i; if(L==0)break; bl[nb++]=L; if(t[i-1]==0)break; i--; }
    int nc=0; long j=h; while(j<=hi&&t[j]==0)j++; long g=j-h;
    while(j<=hi){ long kk=1; while(t[j+1]==0&&t[j+2]==1){kk++; j+=2;} long z=j+1; while(z<=hi&&t[z]==0)z++;
       ck[nc]=kk; cz[nc]=(z>hi)?-1:z-j-1; nc++; if(z>hi)break; j=z; }
    printf("%lld nb=%d nc=%d g=%ld L:",k,nb,nc,g);
    for(int q=nb-1;q>=0;q--){ if(q==0||q==nb-1||bl[q]%4!=2) printf(" [%d]%ld",q,bl[q]); }
    printf("  R:");
    for(int q=0;q<nc;q++){ if(ck[q]%2==0||(cz[q]>=0&&cz[q]%4!=2)) printf(" [%d]k%ld,z%ld",q,ck[q],cz[q]); }
    printf("\n");
  }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
}
