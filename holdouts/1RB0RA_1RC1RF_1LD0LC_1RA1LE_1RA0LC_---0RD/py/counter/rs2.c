// rs2 STAPE NB EVERY : reflector at the left of STAPE (head D> on its first cell). prints S every EVERY bounces and whenever the head reaches a new right cell.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char t[N];
int w[6][2],d[6][2],n[6][2];
int main(int c,char**v){
  const char*tm="1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD";
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[0]=='-'){n[s][b]=-1;continue;} w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;n[s][b]=p[2]-'A';}
  long long NB=atoll(v[2]), every=atoll(v[3]);
  int base=N/2,p=base; for(const char*s=v[1];*s;s++) t[p++]=*s-'0';
  int hi=p-1, hi0=hi, pos=base, st=3; long long ex=1; int x0=base-1;
  for(;;){
    int b=t[pos]; if(n[st][b]<0){printf("HALT at bounce %lld\n",ex);return 0;}
    int dd=d[st][b]; t[pos]=w[st][b]; st=n[st][b]; int np=pos+dd; int exit=0, newr=0;
    if(np==x0){ if(st!=2){printf("entry state %c at bounce %lld\n",'A'+st,ex);return 0;} np=x0+1; st=3; exit=1; ex++; }
    if(np>hi){hi=np; newr=1;}
    pos=np;
    if((exit&&(ex%every==0||ex>=NB))||(newr&&hi>hi0)){ printf("%lld%s ",ex,newr?"R":""); int e=hi; while(e>base&&t[e]==0)e--; for(int q=base;q<=e;q++){ if(q==pos&&!exit)putchar('^'); putchar('0'+t[q]); } printf("\n"); }
    if(ex>=NB) return 0;
    if(hi>hi0+(c>4?atoi(v[4]):40)){printf("ran far right\n");return 0;}
  }
}
