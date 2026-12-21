#include <stdio.h>
#include <stdlib.h>
// collect (start parity, length mod 2) of internal 0-runs of length>=2 every K steps, relative to absolute position, and also relative to head pos
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]); long long K=atoll(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0;
 long long cnt[6][2][2][2]={0}; // state, (start-h)%2, len%2, run left of head?
 for(long long k=1;k<=T;k++){int r=t[h];
  if(k%K==0){
   long i=lo; while(i<=hi&&!t[i])i++; long j=hi; while(j>=lo&&!t[j])j--;
   long p=i; while(p<=j){ if(t[p]){p++;continue;} long q=p; while(!t[q])q++; long L=q-p; if(L>=2){ cnt[st][((p-h)%2+2)%2][L%2][p<h]++;} p=q;}
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 for(int s=0;s<6;s++)for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int l=0;l<2;l++) if(cnt[s][a][b][l]) printf("%c startpar%d lenpar%d %s: %lld\n",'A'+s,a,b,l?"left":"right",cnt[s][a][b][l]);
}
