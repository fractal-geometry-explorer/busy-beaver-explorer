// at D-turns: abstract window: last KL left blocks, g, first KR right runs; values: exact if <=X else X+ (v%4)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<26;
int X=6;
int ab(long v,char*o){ if(v<=X) return sprintf(o,"%ld",v); return sprintf(o,"%c%ld",'B',v%4);}
int main(int c,char**v){long long T=atoll(v[1]); int KL=atoi(v[2]),KR=atoi(v[3]); X=atoi(v[4]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; char buf[1000];
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ int p=0; long bl[64]; int nb=0; long i=h-1;
    while(nb<KL){ long e=i; while(i>=lo&&t[i])i--; if(e==i)break; bl[nb++]=e-i; if(t[i-1]==0) {bl[nb++]=-1;break;} i--; }
    for(int q=nb-1;q>=0;q--){ if(bl[q]<0) p+=sprintf(buf+p,"| "); else {p+=ab(bl[q],buf+p); buf[p++]=' ';}}
    long j=h; while(j<=hi&&t[j]==0)j++; p+=sprintf(buf+p,"[g"); p+=ab(j-h,buf+p); p+=sprintf(buf+p,"] ");
    for(int q=0;q<KR&&j<=hi;q++){ long e=j; while(e<=hi&&t[e]==t[j])e++; if(t[j]) p+=sprintf(buf+p,"%ld ",e-j); else {buf[p++]='_'; p+=ab(e-j,buf+p); buf[p++]=' ';} j=e; }
    buf[p]=0; puts(buf); }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
}
