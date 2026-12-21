#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  char*m=argv[1]; long long N=atoll(argv[2]); int KL=atoi(argv[3]),KR=atoi(argv[4]); int Q=argv[5][0]-'A', R=atoi(argv[6]);
  int w[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*t=m+s*7+r*3; if(t[0]=='-'){nx[s][r]=-1;continue;} w[s][r]=t[0]-'0';mv[s][r]=t[1]=='R'?1:-1;nx[s][r]=t[2]-'A';}
  int L=1<<22; unsigned char*tp=calloc(L,1); long p=L/2; int s=0;
  // hash table of strings
  int HS=1<<20; char**keys=calloc(HS,sizeof(char*)); long long*cnt=calloc(HS,8); long long*first=calloc(HS,8);
  char buf[256];
  for(long long i=0;i<N;i++){
    int r=tp[p];
    if(s==Q&&r==R){ int k=0; for(long j=p-KL;j<p;j++)buf[k++]='0'+tp[j]; buf[k++]='['; buf[k++]='0'+tp[p]; buf[k++]=']'; for(long j=p+1;j<=p+KR;j++)buf[k++]='0'+tp[j]; buf[k]=0;
      unsigned h=5381; for(char*c=buf;*c;c++)h=h*33+*c; h&=HS-1; while(keys[h]&&strcmp(keys[h],buf))h=(h+1)&(HS-1); if(!keys[h]){keys[h]=strdup(buf);first[h]=i;} cnt[h]++; }
    if(nx[s][r]<0){printf("HALT %lld\n",i);return 0;}
    tp[p]=w[s][r]; p+=mv[s][r]; s=nx[s][r];
  }
  for(int h=0;h<HS;h++)if(keys[h])printf("%s %lld %lld\n",keys[h],cnt[h],first[h]);
}
