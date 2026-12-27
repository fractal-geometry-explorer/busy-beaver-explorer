// Generic: log the tape at every major turn (head reverses after travelling >= G cells past the last major turn point).
// args: machine maxsteps G side(R = turns at right extreme / L / B both) mode(0 = full tape with head mark, 1 = diff vs previous same-side turn)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char tape[N],prev[N];
int main(int c,char**v){const char*m=v[1];double maxs=atof(v[2]);long G=atol(v[3]);char side=v[4][0];int mode=atoi(v[5]);
 int W[6][2],Mv[6][2],S[6][2];
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
  if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
 long p=N/2,lo=p,hi=p;int q=0;unsigned long long t=0;int dirn=1;long ext=p;long plo=0,phi=-1;
 // at a turn we want the configuration AT the extreme point: we detect it G steps late, so we keep a snapshot taken at the extreme
 static unsigned char snap[N]; long slo=0,shi=-1,sp=0;int sq=0;unsigned long long stt=0;
 while(t<maxs){int b=tape[p];int nq=S[q][b];if(nq<0){printf("HALT %llu\n",t);return 0;}
  tape[p]=W[q][b];p+=Mv[q][b];q=nq;t++;if(p<lo)lo=p;if(p>hi)hi=p;
  int newext=(dirn==1)?(p>ext):(p<ext);
  if(newext){ext=p; /* snapshot lazily: store only metadata; tape copy done at detection is wrong, so copy now (cost O(len)) only if tape is small */ 
     if(hi-lo<200000){ memcpy(snap,tape+lo,hi-lo+1); slo=lo;shi=hi;sp=p;sq=q;stt=t; } }
  else if((dirn==1&&ext-p>=G)||(dirn==-1&&p-ext>=G)){
     char sd=dirn==1?'R':'L';
     if(side=='B'||side==sd){
       if(mode==0){ printf("%llu %c %c ",stt,sd,'A'+sq); for(long i=slo;i<=shi;i++){ if(i==sp)putchar('|'); putchar('0'+snap[i-slo]);} if(sp>shi)putchar('|'); printf("\n"); }
       else{ long len=shi-slo+1,plen=phi-plo+1;
         if(plen>0){ // align absolute positions
           long a=slo<plo?slo:plo,bnd=shi>phi?shi:phi; long i=a; 
           #define PV(x) (((x)>=plo&&(x)<=phi)?prev[(x)-plo]:0)
           #define CV(x) (((x)>=slo&&(x)<=shi)?snap[(x)-slo]:0)
           while(i<=bnd&&PV(i)==CV(i))i++; long j=bnd; while(j>i&&PV(j)==CV(j))j--;
           printf("%llu %c %c head@%ld first@%ld last@%ld | ",stt,sd,'A'+sq,sp-slo,i-slo,j-slo);
           for(long x=i-6;x<=j+6;x++){ if(x==i)putchar(' '); putchar('0'+PV(x)); if(x==j)putchar(' ');} printf(" -> ");
           for(long x=i-6;x<=j+6;x++){ if(x==i)putchar(' '); putchar('0'+CV(x)); if(x==j)putchar(' ');} printf("\n"); }
         (void)len; }
       memcpy(prev,snap,shi-slo+1);plo=slo;phi=shi; }
     dirn=-dirn;ext=p; if(hi-lo<200000){ memcpy(snap,tape+lo,hi-lo+1); slo=lo;shi=hi;sp=p;sq=q;stt=t; } }
 }return 0;}
