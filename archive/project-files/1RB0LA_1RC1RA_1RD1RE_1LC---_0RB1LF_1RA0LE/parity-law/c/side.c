#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// at every event (state S reading X), RLE of left side (outward) and right side (outward from head cell incl)
// histogram of (side, run index from head capped, symbol, length capped at 9 / mod4)
int N=1<<25; unsigned char*t;
long long H[2][4][2][64];
int main(int c,char**v){long long T=atoll(v[1]); int S=v[2][0]-'A', X=atoi(v[3]); int pr=c>4?atoi(v[4]):0;
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long ev=0;
 for(long long k=1;k<=T;k++){int r=t[h];
  if(st==S&&r==X){ ev++;
   // left: from h-1 down to lo
   for(int side=0;side<2;side++){ long i= side? h: h-1; int d= side?1:-1; int idx=0;
     while(side? i<=hi : i>=lo){ long j=i; int sym=t[i]; long L=0; while((side? j<=hi: j>=lo) && t[j]==sym){L++; j+=d;}
       int last = !(side? j<=hi: j>=lo);
       int ii= idx<2?idx:(last?3:2);
       int lc = L<48?L:48+(L%4);
       H[side][ii][sym][lc]++; idx++; i=j; }
   }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 const char*nm[4]={"first","second","middle","last"};
 for(int side=0;side<2;side++)for(int ii=0;ii<4;ii++)for(int sym=0;sym<2;sym++){ printf("%s %s %d:",side?"R":"L",nm[ii],sym); for(int l=0;l<64;l++) if(H[side][ii][sym][l]) { if(l<48) printf(" %d:%lld",l,H[side][ii][sym][l]); else printf(" big%%4=%d:%lld",l-48,H[side][ii][sym][l]);} printf("\n");}
 printf("events %lld\n",ev);
}
