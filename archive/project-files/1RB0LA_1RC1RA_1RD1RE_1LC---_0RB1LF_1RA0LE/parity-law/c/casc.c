#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0,prev=-1; long long H[4][6]={0}; long long blk[4]={0};
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==0&&r==0&&prev==0){ long i=h+1; long Z=0; while(t[i]==0&&i<=hi){Z++;i++;}
    int kind; if(i>hi) kind=5; else { int a=t[i],b=t[i+1],c2=t[i+2],d=t[i+3];
      if(b==0&&c2==0) kind=0; else if(b==0&&c2==1&&d==1) kind=1; else if(b==0&&c2==1&&d==0) kind=2; else if(b==1) kind=3; else kind=4; }
    H[(Z+400-3)%4][kind]++;
    long j=h-1, L=0; while(t[j]==1){L++;j--;} blk[L%4]++; }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  prev=st; t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("rows: (zeros-3) mod 4; cols: next is lone1+gap, 1011, 1010, 11.., other, end\n");
 for(int a=0;a<4;a++){printf("%d:",a); for(int b=0;b<6;b++) printf(" %lld",H[a][b]); printf("\n");}
 printf("block left of A at erase end, len mod4: %lld %lld %lld %lld\n",blk[0],blk[1],blk[2],blk[3]);
}
