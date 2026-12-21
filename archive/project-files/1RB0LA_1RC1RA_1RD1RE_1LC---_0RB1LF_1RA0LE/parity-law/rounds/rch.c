// at D-turns: right side as chains: (k ones step 2, then gap z>=2 or '11' adjacency); print first KR chains abstractly
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<26; int X=6;
int ab(long v,char*o){ if(v<=X) return sprintf(o,"%ld",v); return sprintf(o,"%c%ld",'B',v%4);}
int main(int c,char**v){long long T=atoll(v[1]); int KR=atoi(v[2]); X=atoi(v[3]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; char buf[2000];
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ int p=0; long i=h-1; long e=i; while(t[i])i--; p+=sprintf(buf+p,"b"); p+=ab(e-i,buf+p);
    long j=h; while(j<=hi&&t[j]==0)j++; p+=sprintf(buf+p," g"); p+=ab(j-h,buf+p); buf[p++]=' ';
    for(int q=0;q<KR&&j<=hi;q++){ long kk=1; while(t[j+1]==0&&t[j+2]==1){kk++; j+=2;} // chain
       p+=sprintf(buf+p,"k"); p+=ab(kk,buf+p);
       if(t[j+1]==1){ p+=sprintf(buf+p,"= "); j+=1; continue;}
       long z=j+1; while(z<=hi&&t[z]==0)z++; if(z>hi){p+=sprintf(buf+p," END"); break;}
       p+=sprintf(buf+p," z"); p+=ab(z-j-1,buf+p); buf[p++]=' '; j=z; }
    buf[p]=0; puts(buf); }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
}
