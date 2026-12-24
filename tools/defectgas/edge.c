// edge: every visit of the head to the outermost visited cell on one side: state, and the K cells from the edge inward.
// usage: edge MACHINE STEPS SIDE(L|R) [K=12]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
#define MAXK 4096
struct {char key[64]; long long cnt,first;} tab[MAXK]; int nt=0;
int main(int argc,char**argv){ const char*m=argv[1]; long long N=(long long)atof(argv[2]); int side=argv[3][0]=='L'?-1:1; int K=argc>4?atoi(argv[4]):12;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<26; unsigned char*tp=calloc(L,1); long p=L/2,e=p; int st=0;
  for(long long n=0;n<N;n++){ int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    tp[p]=W[st][r]; int d=D[st][r]; st=S[st][r]; p+=d;
    if((side<0&&p<=e)||(side>0&&p>=e)){ char key[64]; int k=0; key[k++]= (p==e)?'=':'+'; key[k++]='A'+st; key[k++]=' ';
      long e0=e; for(int i=0;i<K;i++) key[k++]='0'+tp[e0-side*i]; key[k]=0; e=p;
      int j; for(j=0;j<nt;j++) if(!strcmp(tab[j].key,key))break; if(j==nt&&nt<MAXK){strcpy(tab[nt].key,key);tab[nt].cnt=0;tab[nt].first=n;nt++;} if(j<MAXK)tab[j].cnt++; } }
  for(int j=0;j<nt;j++)printf("%lld\t%lld\t%s\n",tab[j].cnt,tab[j].first,tab[j].key);
}
