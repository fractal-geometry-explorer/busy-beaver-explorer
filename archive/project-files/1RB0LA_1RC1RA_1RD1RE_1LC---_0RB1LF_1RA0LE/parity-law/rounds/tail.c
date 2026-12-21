// at D-turns: print last K chains exactly (k.z ... last$) when changed from previous print
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<26;
int main(int c,char**v){long long T=atoll(v[1]); int K=atoi(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; char prev[4000]="",buf[4000]; static long ks[100000],zs[100000];
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ long j=h; while(j<=hi&&t[j]==0)j++; int n=0;
    while(j<=hi){ long kk=1; while(t[j+1]==0&&t[j+2]==1){kk++; j+=2;} long z=j+1; while(z<=hi&&t[z]==0)z++;
      ks[n]=kk; zs[n]=(z>hi)?-1:z-j-1; n++; if(z>hi)break; j=z; }
    int p=0; for(int q=(n>K?n-K:0);q<n;q++){ if(zs[q]<0) p+=sprintf(buf+p,"%ld$",ks[q]); else p+=sprintf(buf+p,"%ld.%ld ",ks[q],zs[q]); }
    buf[p]=0; if(strcmp(buf,prev)){ printf("%lld n=%d: %s\n",k,n,buf); strcpy(prev,buf);} }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
}
