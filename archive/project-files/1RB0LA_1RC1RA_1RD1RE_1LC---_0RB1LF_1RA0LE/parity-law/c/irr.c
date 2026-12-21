#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
void pr(long h,int st,long long k,const char*tag){ printf("%s %10lld ",tag,k); for(long q=h-40;q<h;q++)putchar('0'+t[q]); printf("[%c]",'A'+st); for(long q=h;q<h+40;q++)putchar('0'+t[q]); printf("\n"); }
int main(int c,char**v){long long T=atoll(v[1]); int maxshow=atoi(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0,prev=-1,prev2=-1; int shown=0; long long cnt[4]={0}; long long how[6][4]={0};
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==4&&r==0){ // E writes separator at h; block left of h
    long j=h-1,L=0; while(t[j]==1){L++;j--;}
    if(t[j]==0 && L>0){ cnt[L%4]++; how[prev][L%4]++;
      if(L%4==0 && shown<maxshow && k>1000){shown++; pr(h,st,k, prev==2?"fromC":"fromF");} }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  prev2=prev; prev=st; t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("closed block len mod4 at E-separator: %lld %lld %lld %lld\n",cnt[0],cnt[1],cnt[2],cnt[3]);
 for(int p=0;p<6;p++) printf("prev %c: %lld %lld %lld %lld\n",'A'+p,how[p][0],how[p][1],how[p][2],how[p][3]);
}
