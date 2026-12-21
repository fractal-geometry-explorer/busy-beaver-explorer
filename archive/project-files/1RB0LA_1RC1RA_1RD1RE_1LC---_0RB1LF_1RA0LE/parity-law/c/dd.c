#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long dpar[2]={0}, spar[2][2]={0}, epar[2][2]={0}; long long dh[20]={0};
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%11==0){ long e=hi; while(e>h&&!t[e])e--;
   // scan right part beyond h+2; segments = maximal stretches without 00
   long i=h+2; while(i<=e && !(t[i]==1 && t[i-1]==0)) i++;
   long segstart=-1, lastdef=-1;
   for(;i<=e;i++){
     if(t[i]==1 && t[i-1]==0 && (t[i-2]==0 || segstart<0)) { segstart=i; lastdef=-1; }
     if(t[i]==1 && t[i+1]==1 && t[i-1]==0){ // defect start
        if(segstart>=0){ if(lastdef>=0){ dpar[(i-lastdef)&1]++; long d=i-lastdef; dh[d<19?d:19]++;} else spar[0][(i-segstart)&1]++; }
        lastdef=i; }
   }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("defect-defect distance parity even %lld odd %lld\n",dpar[0],dpar[1]);
 printf("segstart-firstdefect parity even %lld odd %lld\n",spar[0][0],spar[0][1]);
 for(int d=0;d<20;d++) printf("%d:%lld ",d,dh[d]); printf("\n");
}
