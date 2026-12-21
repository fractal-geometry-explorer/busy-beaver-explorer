// contexts in which the halting state is entered (reading 0): cells -K..K around head, plus distance to each end
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
#define K 7
typedef struct{char key[64];long long c;long long first;long dl,dr;} E; E tab[200000]; int ne=0;
int main(int argc,char**argv){
  char*m=argv[1]; long long N=atoll(argv[2]); int hs=-1;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;hs=i;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  int L=1<<24; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0;
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);return 0;}
    if(st==hs){char k[64];int j=0;for(int i=-K;i<=K;i++){ if(i==0){k[j++]='[';k[j++]='0'+tp[p];k[j++]=']';} else k[j++]='0'+tp[p+i];} k[j]=0;
      // ends class
      char key[80]; snprintf(key,80,"%s %c%c",k,(p-lo<K)?'L':'.',(hi-p<K)?'R':'.');
      int f=-1;for(int e=0;e<ne;e++)if(!strcmp(tab[e].key,key)){f=e;break;}
      if(f<0){f=ne++;strcpy(tab[f].key,key);tab[f].c=0;tab[f].first=n;} tab[f].c++; }
    tp[p]=W[st][r];p+=D[st][r];st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  for(int e=0;e<ne;e++) printf("%12lld %12lld %s\n",tab[e].c,tab[e].first,tab[e].key);
}
