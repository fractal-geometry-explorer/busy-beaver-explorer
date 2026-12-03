/* sweeplen: where does the head spend its motion?  Cuts the run into monotone sweeps at turning points with hysteresis H
   and reports, for the first and last quarter of STEPS, the log2 bin of sweep length that holds the median and the 90th
   percentile of all cell moves.  usage: sweeplen MACHINE STEPS H */
/* histogram of sweep lengths: turning points with hysteresis H */
#include <stdio.h>
#include <stdlib.h>
#define W (1<<24)
static unsigned char tape[W];
int main(int argc,char**argv){const char*M=argv[1];long long T=atoll(argv[2]);int H=atoi(argv[3]);
 int wr[8][2],dr[8][2],nx[8][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*x=M+7*s+3*r;wr[s][r]=x[0]-'0';dr[s][r]=x[1]=='R'?1:-1;nx[s][r]=(x[2]=='-')?-1:x[2]-'A';}
 long long p=W/2;int st=0;long long ext=p,last=p;int dir=1;long long hist[40]={0};long long steps[40]={0};long long hq[2][40]={{0}};
 for(long long k=0;k<T;k++){int r=tape[p];if(nx[st][r]<0)return 0;tape[p]=wr[st][r];p+=dr[st][r];st=nx[st][r];
  if(dir>0){ if(p>ext)ext=p; else if(p<=ext-H){ long long L=ext-last; int b=0;while((1LL<<(b+1))<=L)b++; hist[b]++; steps[b]+=L; if(k<T/4)hq[0][b]+=L; else if(k>=3*T/4)hq[1][b]+=L; last=ext; ext=p; dir=-1;} }
  else { if(p<ext)ext=p; else if(p>=ext+H){ long long L=last-ext; int b=0;while((1LL<<(b+1))<=L)b++; hist[b]++; steps[b]+=L; if(k<T/4)hq[0][b]+=L; else if(k>=3*T/4)hq[1][b]+=L; last=ext; ext=p; dir=1;} } }
 double a[2]={0,0},c[2]={0,0}; for(int q=0;q<2;q++){ double tot=0; for(int b=0;b<40;b++) tot+=hq[q][b]; double cum=0; int med=-1,p90=-1; for(int b=0;b<40;b++){cum+=hq[q][b]; if(med<0&&cum>=tot*.5)med=b; if(p90<0&&cum>=tot*.9)p90=b;} a[q]=med;c[q]=p90; }
 printf("%s  cell-moves median sweep length bin: first quarter 2^%g, last quarter 2^%g;  90%% bin: 2^%g -> 2^%g\n",M,a[0],a[1],c[0],c[1]); return 0; }
