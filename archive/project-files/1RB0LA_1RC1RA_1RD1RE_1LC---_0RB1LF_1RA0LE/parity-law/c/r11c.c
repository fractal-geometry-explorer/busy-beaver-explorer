#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long H[6][4][9][9]={0};
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%3==0){
   long e=hi; while(e>h&&!t[e])e--; long i=h+1;
   while(i<=e){ if(t[i]==1){ long j=i; while(t[j])j++; long L=j-i; if(L>=2 && i>h+1){ long a=0,q=i-1; while(q>h&&!t[q]){a++;q--;} int ah = (q==h); long b=0; q=j; while(q<=e&&!t[q]){b++;q++;} int be=(q>e);
        H[st][L<4?L:3][ah?8:(a<8?a:7)][be?8:(b<8?b:7)]++; } i=j;} else i++; }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 for(int s=0;s<6;s++)for(int L=2;L<4;L++)for(int a=0;a<9;a++)for(int b=0;b<9;b++) if(H[s][L][a][b]) printf("%c L=%d%s before=%s%d after=%s%d : %lld\n",'A'+s,L,L==3?"+":"",a==8?"head":"",a,b==8?"end":"",b,H[s][L][a][b]);
}
