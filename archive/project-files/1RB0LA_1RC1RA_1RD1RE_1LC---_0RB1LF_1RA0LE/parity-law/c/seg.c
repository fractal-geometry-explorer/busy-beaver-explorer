#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
long long H[4][5][4][4]; // gapbefore%4, firstdef offset%4 (4=none), seglen%4, gapafter%4
long long D2[4][4];// defect offsets from seg END mod 4 (last defect), with gap after mod 4
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%13==0){ long e=hi; while(e>h&&!t[e])e--;
   long i=h+3;
   // find first gap (>=2 zeros) beyond h+3
   while(i<=e && !(t[i]==0&&t[i+1]==0)) i++;
   while(i<=e){
     long g0=i; while(t[i]==0) i++; long gb=i-g0; if(i>e) break;
     long s0=i; long fd=-1, ld=-1; while(i<=e && !(t[i]==0&&t[i+1]==0)){ if(t[i]&&t[i+1]&&!t[i-1]) { if(fd<0) fd=i-s0; ld=i-s0;} i++; }
     long send=i-1; // last cell of seg (a 1)
     if(i>e) break; long g1=i; while(t[i]==0) i++; long ga=i-g1; if(i>e+1) break;
     long sl=send-s0+1;
     H[gb%4][fd<0?4:fd%4][sl%4][ga%4]++;
     if(ld>=0) D2[(send-ld)%4][ga%4]++;
     i=g1;
   }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 for(int a=0;a<4;a++)for(int b=0;b<5;b++)for(int s=0;s<4;s++)for(int d=0;d<4;d++) if(H[a][b][s][d]) printf("gapb%%4=%d firstdef%%4=%s seglen%%4=%d gapa%%4=%d : %lld\n",a,b==4?"none":(char[2]){'0'+b,0},s,d,H[a][b][s][d]);
 for(int a=0;a<4;a++)for(int d=0;d<4;d++) if(D2[a][d]) printf("lastdef-from-end%%4=%d gapa%%4=%d : %lld\n",a,d,D2[a][d]);
}
