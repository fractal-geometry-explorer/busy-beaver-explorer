/* Direct step-by-step runs of 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- from tapes with the machine's real front
   (bar of 189 words, waiting frontier, gate of 633 words) and a random SMALL nest behind it.  No fitted rule is used.
   Usage: smallnests TRIALS SEED MAXSTEPS LO HI [1]
     3 to 6 gates of LO..HI words, or with the last argument 1: a gate of LO..HI words between two of 30..69 words.
   Prints per trial "none" (no halt within MAXSTEPS, with the gate lengths on the last tape) or "HALT step ...".
   gcc -O3 -march=native -o smallnests smallnests.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N (1<<23)
static unsigned char t[N];
// 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---
static const char *T[6][2]={{"1RB","0LC"},{"0RC","0RF"},{"1RD","0LE"},{"1LA","1RA"},{"1LC","1RB"},{"0RB",0}};
static uint64_t x=88172645463325252ull; static unsigned R(unsigned n){x^=x<<13;x^=x>>7;x^=x<<17;return (x>>20)%n;}
static int p; static void put(const char*s){while(*s)t[p++]=*s++=='1';} static void rep(const char*s,int n){while(n-->0)put(s);}
int main(int c,char**v){if(c<6){puts("usage: smallnests TRIALS SEED MAXSTEPS LO HI [1]");return 1;}int iso=c>6;int trials=atoi(v[1]);x^=(uint64_t)atoi(v[2])*0x9E3779B97F4A7C15ull;double maxs=atof(v[3]);int lo=atoi(v[4]),hi=atoi(v[5]);
 int W[6][2],D[6][2],S[6][2];for(int q=0;q<6;q++)for(int s=0;s<2;s++)if(T[q][s]){W[q][s]=T[q][s][0]-'0';D[q][s]=T[q][s][1]=='R'?1:-1;S[q][s]=T[q][s][2]-'A';}else S[q][s]=-1;
 for(int k=0;k<trials;k++){memset(t,0,N);p=N/2-2000;rep("1110",189);put("1101");int h0=p;
  char d[600]="";put("001110");int fr=633;rep("0010",fr);put("0");int fl[16],nf=0;
  int m=iso?3:3+R(4);
  for(int i=0;i<m;i++){int n=(iso&&i!=1)?30+R(40):lo+R(hi-lo+1),f=R(2);sprintf(d+strlen(d),"%d/%d ",n,f);
    rep("0010",n);put("0");if(f)fl[nf++]=p;
    if(R(3)==0){int w=R(3);const char*P[3]={"00","011010","001110"};put(P[w]);sprintf(d+strlen(d),"w%d ",w);}
  }
  int cn=60+R(40);rep("0010",cn);const char*TL[7]={"011","001","0011","00011","010011","000011","001111"};int ti=R(7);put(TL[ti]);
  while(nf)t[fl[--nf]]=1;
  int q=1,h=h0;double st=0;int lim=0;
  for(;st<maxs;st++){int a=t[h];int nq=S[q][a];if(nq<0)break;t[h]=W[q][a];h+=D[q][a];q=nq;if(h<10||h>N-10){lim=1;break;}}
  if(lim)printf("LIMIT ");
  int e=N-1;while(e>0&&!t[e])e--;
  if(st<maxs&&!lim){printf("HALT %.0f start [%sC%d.%d] head %d from right end %d, tape: ",st+1,d,cn,ti,h-h0,e-h);for(int i=h-24;i<h+60;i++)putchar(i==h?'[':'0'+t[i]),(i==h?printf("%d]",t[i]):0);puts("");}
  else {printf("none [%sC%d.%d] end gates:",d,cn,ti);/* run lengths of 0010 on the final tape */
   for(int i=h0;i<e;){int n=0;while(!t[i]&&!t[i+1]&&t[i+2]&&!t[i+3]){n++;i+=4;}if(n)printf(" %d",n);else{i++;}}puts("");}
  fflush(stdout);}
}
