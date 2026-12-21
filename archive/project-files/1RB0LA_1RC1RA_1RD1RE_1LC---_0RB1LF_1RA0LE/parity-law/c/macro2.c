#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
void show(long lo,long hi,long h,int st,long long k){
  printf("%9lld %c ",k,'A'+st); long i=lo; while(i<=hi){ if(i==h) printf("[%c]",'A'+st); int s=t[i]; long L=0; long j=i; while(j<=hi&&t[j]==s&&(j==i||j!=h)){L++;j++;}
    if(s) printf("%ld",L); else { if(L==1) printf("."); else printf("_%ld_",L);} i=j; }
  printf("\n"); }
int main(int c,char**v){long long a=atoll(v[1]), b=atoll(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0;
 for(long long k=0;k<=b;k++){int r=t[h];
  int ev = (st==3&&r==0) || (st==4&&r==0) || (st==5&&r==0) || (st==0&&r==0&&t[h+1]==0) ;
  if(k>=a && ev){ long l2=lo; while(l2<h&&!t[l2])l2++; long h2=hi; while(h2>h&&!t[h2])h2--; show(l2-1,h2+1,h,st,k);}
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
}
