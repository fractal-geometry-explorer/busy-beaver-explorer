/* Direct runs of 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: one gate of 1..M words between two long gates, behind the
   machine's real front.  All flags, both parities of the neighbours, and at each of the two joints one of: nothing (w0),
   the marker (w1), a waiting phase (w2, w3, w4).  800 cases for each length.  No fitted rule is used.
   Usage: shortgate SHARD SHARDS MAXSTEPS M        (all cases: shortgate 0 1 5e7 4)
   gcc -O3 -march=native -o shortgate shortgate.c */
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
int main(int c,char**v){int sh=atoi(v[1]),of=atoi(v[2]);double maxs=atof(v[3]);int MM=atoi(v[4]);static const char*P[5]={"","001010","00","011010","001110"};
 int W[6][2],D[6][2],S[6][2];for(int q=0;q<6;q++)for(int s=0;s<2;s++)if(T[q][s]){W[q][s]=T[q][s][0]-'0';D[q][s]=T[q][s][1]=='R'?1:-1;S[q][s]=T[q][s][2]-'A';}else S[q][s]=-1;
 int k=0;
 for(int m=1;m<=MM;m++)for(int fm=0;fm<2;fm++)for(int pa=0;pa<2;pa++)for(int fa=0;fa<2;fa++)for(int pb=0;pb<2;pb++)for(int fb=0;fb<2;fb++)for(int w1=0;w1<5;w1++)for(int w2=0;w2<5;w2++,k++){if(k%of!=sh)continue;
  memset(t,0,N);p=N/2-2000;rep("1110",189);put("1101");int h0=p;char d[200];int fl[4],nf=0;
  put("001110");rep("0010",633);put("0");
  rep("0010",40+pa);put("0");if(fa)fl[nf++]=p;put(P[w1]);rep("0010",m);put("0");if(fm)fl[nf++]=p;put(P[w2]);rep("0010",50+pb);put("0");if(fb)fl[nf++]=p;
  int cn=70,ti=0;rep("0010",cn);put("011");sprintf(d,"A%d/%d w%d m%d/%d w%d B%d/%d ",40+pa,fa,w1,m,fm,w2,50+pb,fb);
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
