// cross: each time the head crosses the cell at distance X from the left edge (edge = leftmost visited cell at that time), print direction, state and the W cells on each side.
// then summarize kinds and print the sequence of kind ids.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W_[6][2],D[6][2],S[6][2],H[6][2];
char keys[4096][200]; long long cnt[4096]; int nk=0;
int main(int argc,char**argv){ const char*m=argv[1]; long long N=(long long)atof(argv[2]),T0=(long long)atof(argv[3]); long X=atol(argv[4]); int Wd=atoi(argv[5]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W_[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<26; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0; static char seq[2000000]; int ns=0;
  for(long long n=0;n<N;n++){ int r=tp[p]; if(H[st][r]){printf("HALT\n");break;}
    int d=D[st][r]; tp[p]=W_[st][r]; st=S[st][r]; long q=p; p+=d; if(p<lo)lo=p; if(p>hi)hi=p;
    if(n<T0)continue;
    long b=lo+X; // boundary between b-1 and b
    if((q==b-1&&p==b)||(q==b&&p==b-1)){ char key[200]; int k=0; key[k++]=d>0?'>':'<'; key[k++]='A'+st; key[k++]=' ';
      for(long x=b-Wd;x<b;x++)key[k++]='0'+tp[x]; key[k++]='|'; for(long x=b;x<b+Wd;x++)key[k++]='0'+tp[x]; key[k]=0;
      int j; for(j=0;j<nk;j++)if(!strcmp(keys[j],key))break; if(j==nk&&nk<4096){strcpy(keys[nk],key);cnt[nk]=0;nk++;} if(j<4096){cnt[j]++; if(ns<1999999)seq[ns++]= j<26?'a'+j:(j<52?'A'+j-26:'#');} } }
  for(int j=0;j<nk&&j<60;j++)printf("%c %lld %s\n",j<26?'a'+j:(j<52?'A'+j-26:'#'),cnt[j],keys[j]); printf("kinds %d crossings %d\n",nk,ns);
  seq[ns]=0; printf("%.600s\n",seq);
}
