// at each new left/right record print: step side, then the multiset summary: count of 1111110 words and lengths of 1-runs >= 20
#include <stdio.h>
#include <stdlib.h>
#define TW (1<<24)
static unsigned char t[TW];
int main(int c,char**v){const char*tm=v[1]; long long n=atoll(v[2]); int mir=atoi(v[3]); int every=atoi(v[4]);
 int W[6][2],M[6][2],N[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=tm+s*7+r*3; if(p[2]=='-'){N[s][r]=-1;} else {W[s][r]=p[0]-'0';M[s][r]=(p[1]=='R'?1:-1)*(mir?-1:1);N[s][r]=p[2]-'A';}}
 long long p=TW/2,lo=p,hi=p; int s=0; long long rec=0;
 for(long long i=0;i<n;i++){int r=t[p]; if(N[s][r]<0){printf("HALT %lld\n",i);return 0;} t[p]=W[s][r]; p+=M[s][r]; s=N[s][r];
  if(p>hi){hi=p; rec++; if(rec%every==0){ printf("%lld R:",i); long long q=lo; int words=0;
     while(q<=hi){ if(t[q]){ long long a=q; while(q<=hi&&t[q])q++; long long L=q-a; if(L==6&&q<=hi&&!t[q]){words++;} else { if(words){printf(" w%d",words);words=0;} if(L>=20)printf(" %lld",L);} } else q++; }
     if(words)printf(" w%d",words); printf("\n"); } }
  if(p<lo)lo=p; }
}
