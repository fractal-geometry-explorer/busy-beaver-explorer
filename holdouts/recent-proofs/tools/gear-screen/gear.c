// Gear screen: for a TM (both orientations) and every hub (qi,pre)->(qo,post), |pre|<=2,
// compute the single-call map phi on words of length 1..L, find cycles (gears),
// then measure how much of the real run's right half-tape at hub entries parses into cycle words.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define L 9
#define MAXN (1<<L)
int W[6][2],Dd[6][2],Nx[6][2],H[6][2];
static int phiw[L+1][MAXN], phik[L+1][MAXN];
int qi,qo,pl,pre[2],post[2];
int visit(int n,int w,int *ko){ // returns new word or -1
  int c[16]; for(int i=0;i<pl;i++)c[i]=pre[i]; for(int i=0;i<n;i++)c[pl+i]=(w>>(n-1-i))&1;
  int h=pl,s=qi,k=0,end=pl+n;
  for(int st=0;st<3000;st++){
    if(h==end){ if(s!=qi)return -1; for(int i=0;i<pl;i++) if(c[end-pl+i]!=pre[i]) return -1;
      if(end-pl<0) return -1; // hub cells must lie inside (pre region of outer counts)
      for(int i=0;i<pl;i++) c[end-pl+i]=post[i]; k++; h=end-pl-1; s=qo; if(h<0){ if(k>200)return -1;} continue;}
    if(h<0){ if(s!=qo) return -1; for(int i=0;i<pl;i++) if(c[i]!=post[i]) return -1;
      int r=0; for(int i=0;i<n;i++) r=r*2+c[pl+i]; *ko=k; return r;}
    int b=c[h]; if(H[s][b]) return -1; c[h]=W[s][b]; h+=Dd[s][b]; s=Nx[s][b];
  }
  return -1;
}
// run simulation tape
#define TS 200000
static unsigned char tape[TS];
int main(int argc,char**argv){
  char *m=argv[1]; long steps=atol(argv[2]);
  for(int mir=0;mir<2;mir++){
    for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=m+7*s+3*b; if(t[2]=='-'){H[s][b]=1;W[s][b]=1;Dd[s][b]=1;Nx[s][b]=0;}
      else{H[s][b]=0;W[s][b]=t[0]-'0';Dd[s][b]=(t[1]=='R'?1:-1)*(mir?-1:1);Nx[s][b]=t[2]-'A';}}
    for(qi=0;qi<6;qi++)for(qo=0;qo<6;qo++)for(pl=0;pl<=2;pl++)for(int pw=0;pw<(1<<pl);pw++)for(int qw=0;qw<(1<<pl);qw++){
      for(int i=0;i<pl;i++){pre[i]=(pw>>(pl-1-i))&1;post[i]=(qw>>(pl-1-i))&1;}
      // quick filter on length<=5
      int val=0; for(int n=1;n<=5;n++)for(int w=0;w<(1<<n);w++){int k; if(visit(n,w,&k)>=0)val++;}
      if(val<12) continue;
      int ncyc=0, letters=0, maxpass=0; char desc[4000]; desc[0]=0; int dl=0;
      static unsigned char isl[L+1][MAXN]; memset(isl,0,sizeof isl);
      int dbl=0,dig=0;
      for(int n=1;n<=L;n++){
        for(int w=0;w<(1<<n);w++){int k=0; phiw[n][w]=visit(n,w,&k); phik[n][w]=k;}
        static int seen[MAXN]; memset(seen,0,sizeof seen);
        for(int w=0;w<(1<<n);w++){ if(seen[w]) continue;
          // follow
          int x=w,len=0; while(len<=(1<<n)&&x>=0&&!(seen[x])){seen[x]=w+1;x=phiw[n][x];len++;}
          if(x>=0 && seen[x]==w+1){ // cycle containing x
            int y=x,cl=0,tp=0; do{isl[n][y]=1;tp+=phik[n][y];y=phiw[n][y];cl++;}while(y!=x);
            // primitive? skip if all cycle words split into shorter letters
            int prim=0; y=x; do{ int ok=0; for(int a=1;a<n;a++){int hi=y>>(n-a), lo=y&((1<<(n-a))-1); if(isl[a][hi]&&isl[n-a][lo]){ok=1;break;}} if(!ok)prim=1; y=phiw[n][y];}while(y!=x);
            if(!prim) continue;
            ncyc++;
            if(cl==1&&tp==2) dbl++;
            if(cl>=2&&tp>=1) dig++;
            if(dl<3500){ dl+=sprintf(desc+dl," [n%d c%d p%d:",n,cl,tp); y=x; do{ for(int i=n-1;i>=0;i--) desc[dl++]='0'+((y>>i)&1); desc[dl++]=','; y=phiw[n][y];}while(y!=x); desc[dl++]=']'; desc[dl]=0;}
          }
        }
      }
      if(!(dbl||dig)) continue;
      // run coverage
      memset(tape,0,TS); long pos=TS/2; int s=0; long lo=pos,hi=pos; long ev=0,full=0; double cov=0; long samp=0;
      for(long t=0;t<steps;t++){
        if(s==qi){ int okc=1; for(int i=0;i<pl;i++){ long p2=pos+(mir?(pl-i):-(pl-i)); if(tape[p2]!=pre[i]) {okc=0;break;}}
          if(okc){ ev++; if((ev&63)==1){ // parse right side (in run direction)
              long dir=mir?-1:1, p=pos; long endp=(mir?lo:hi); long total=(endp-pos)*dir+1; long covered=0;
              while((p-endp)*dir<=0){ int got=0; for(int n=L;n>=1;n--){ int w=0; for(int i=0;i<n;i++) w=w*2+tape[p+dir*i]; if(isl[n][w]){p+=dir*n;covered+=n;got=1;break;}} if(!got)break; }
              long rest=total-covered; if(rest<=10) full++; cov+= (double)covered/(total>0?total:1); samp++; }}}
        int b=tape[pos]; if(H[s][b]) break; tape[pos]=W[s][b]; pos+=Dd[s][b]; s=Nx[s][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos<5||pos>TS-5)break;
      }
      if(samp<20) continue;
      printf("%s mir%d hub %c",m,mir,'A'+qi); for(int i=0;i<pl;i++)printf("%d",pre[i]); printf("->%c",'A'+qo); for(int i=0;i<pl;i++)printf("%d",post[i]);
      printf(" ev%ld full%.3f cov%.3f dbl%d dig%d cyc%d |%s\n",ev,(double)full/samp,cov/samp,dbl,dig,ncyc,desc);
    }
  }
}
