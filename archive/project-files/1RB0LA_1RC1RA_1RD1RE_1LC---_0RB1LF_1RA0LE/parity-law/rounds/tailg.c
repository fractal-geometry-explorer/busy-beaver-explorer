// at D-turns and S points? (D-turns only): strip generic prefix of R (k odd, z%4==2) and print abstract tail; also abstract L non-generic part
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<26;
int ak(long k,char*o){ if(k<=4) return sprintf(o,"%ld",k); return sprintf(o,"%s",k%2?"o":"e"); }
int az(long z,char*o){ if(z<=4) return sprintf(o,"%ld",z); return sprintf(o,"%s",z%4==2?"T":(z%4==0?"F":"?")); }
int main(int c,char**v){long long T=atoll(v[1]),T0=atoll(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; static long ks[100000],zs[100000]; char buf[4000];
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0&&k>=T0){ long j=h; while(j<=hi&&t[j]==0)j++; int n=0;
    while(j<=hi){ long kk=1; while(t[j+1]==0&&t[j+2]==1){kk++; j+=2;} long z=j+1; while(z<=hi&&t[z]==0)z++;
      ks[n]=kk; zs[n]=(z>hi)?-1:z-j-1; n++; if(z>hi)break; j=z; }
    int s0=0; for(int q=0;q<n;q++){ if(zs[q]>=0 && ks[q]%2==1 && zs[q]%4==2) s0=q+1; }
    // s0 = after last generic chain? we want longest generic prefix:
    int pre=0; while(pre<n && zs[pre]>=0 && ks[pre]%2==1 && zs[pre]%4==2) pre++;
    int p=0; for(int q=pre;q<n;q++){ p+=ak(ks[q],buf+p); if(zs[q]<0) p+=sprintf(buf+p,"$"); else { buf[p++]='.'; p+=az(zs[q],buf+p); buf[p++]=' '; } }
    buf[p]=0; printf("%s\n",buf); }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
}
