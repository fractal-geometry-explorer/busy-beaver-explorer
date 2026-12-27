// plain sim of G13 machine A; at each E-stop (E on 0 with 1 right) print L tokenized: P<n> for (10)^n runs, '0' / '1' extra cells; and blocks
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int nx[6][2],wr[6][2],mv[6][2];
int main(int argc,char**argv){
  const char*M=argv[1]; long long N=atoll(argv[2]); long long every=argc>3?atoll(argv[3]):1;
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*t=M+7*s+3*r; if(t[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=t[0]-'0'; mv[s][r]=t[1]=='R'?1:-1; nx[s][r]=t[2]-'A';}
  int SZ=1<<22; unsigned char*T=calloc(SZ,1); int p=SZ/2,s=0,lo=p,hi=p; long long cnt=0;
  static char buf[1<<22];
  for(long long n=0;n<N;n++){
    int r=T[p];
    if(s==4&&r==0&&T[p+1]==1){ cnt++;
      if(cnt%every==0){
      int a=lo; while(a<p&&T[a]==0)a++;
      char*o=buf; o+=sprintf(o,"%lld L ",n);
      int i=a; while(i<p){ if(i+1<p&&T[i]==1&&T[i+1]==0){int k=0; while(i+1<p&&T[i]==1&&T[i+1]==0){k++;i+=2;} o+=sprintf(o,"P%d ",k);} else {o+=sprintf(o,"%d ",T[i]); i++;} }
      o+=sprintf(o,"| ");
      int j=p+1; while(j<=hi){int k=0; while(j<=hi&&T[j]==1){k++;j++;} if(k==0)break; o+=sprintf(o,"%d ",k); j++;}
      puts(buf);}
    }
    if(nx[s][r]<0){printf("HALT %lld\n",n);return 0;}
    T[p]=wr[s][r]; p+=mv[s][r]; s=nx[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
