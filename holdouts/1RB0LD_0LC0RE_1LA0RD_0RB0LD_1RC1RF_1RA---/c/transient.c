// transient.c (README "The overflow transient, cell by cell"): for each tape of `py/preov.py` (just before an
// overflow), the first time after the overflow that the tape has the shape `counting` (lean/Engine.lean) needs near
// the engine: head in C on an engine word 010/110/000/100 with a 1 on its left, the left part a chain in the WF grammar
// of Chain.lean (d0/M, d1/X1, d2/X2/P) for at least DEPTH cells (or to within 4 cells of the left end), the right part
// base-3 digits 010/110/100 and x2 blocks 1010 up to the end.  Cells deeper than DEPTH are only reached by carries.
// Prints that time (lset), the engine cell relative to the head at the start, and every long P2 after the overflow
// (time:cell relative to the start head).  Optional SNAPFILE: the whole tape at lset (S lines, for py/extra_one.py).
// usage: gcc -O2 -o transient c/transient.c && ./transient preov.txt FIRST LAST STEPS DEPTH [SNAPFILE]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 400000
#define OFF 150000
unsigned char tp[SZ];
static char s[300000], tstr[5000];
const char* LW[7][2]={{"1000","1010"},{"0110",0},{"0100","0101"},{"1",0},{"0001","0101"},{"101",0},{"1101",0}};
int GK[4][3]={{0,1,-1},{2,3,-1},{4,5,6},{-1,-1,-1}}; int GN[4][3]={{0,1,0},{1,2,0},{2,2,0},{0,0,0}};
static unsigned char reach[SZ];
int match(int endcell,const char*w){ int L=strlen(w); for(int k=0;k<L;k++) if(tp[endcell-L+1+k]!=w[k]-'0') return 0; return 1; }
int lparse(int lo,int e,int st0){ // returns cells parsed
  int n=e-lo+1; memset(reach,0,n+8); reach[0]=1<<st0; int best=0;
  for(int i=0;i<=n;i++){ if(!reach[i])continue; best=i;
    for(int st=0;st<4;st++) if(reach[i]>>st&1) for(int a=0;a<3;a++){ int kd=GK[st][a]; if(kd<0)continue;
      for(int v=0;v<2;v++){ const char*w=LW[kd][v]; if(!w)continue; int L=strlen(w); if(i+L>n)continue; if(match(e-i,w)) reach[i+L]|=1<<GN[st][a]; } } }
  return best;
}
int rparse(int st,int hi){ int i=st;
  while(i<=hi){ if(i+4<=hi+1 && tp[i]==1&&tp[i+1]==0&&tp[i+2]==1&&tp[i+3]==0){ i+=4; continue; }
    if(i+3<=hi+1 && ((tp[i]==0&&tp[i+1]==1&&tp[i+2]==0)||(tp[i]==1&&tp[i+1]==1&&tp[i+2]==0)||(tp[i]==1&&tp[i+1]==0&&tp[i+2]==0))){ i+=3; continue;}
    break; }
  return hi-i+1; }
FILE*snap=0;
int main(int argc,char**argv){ if(argc>6) snap=fopen(argv[6],"w");
  FILE*f=fopen(argv[1],"r"); int i0=atoi(argv[2]),i1=atoi(argv[3]); long long MAXT=atoll(argv[4]); int DEPTH=atoi(argv[5]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<i0)continue; if(li>=i1)break;
    memset(tp,0,sizeof tp);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int mn=OFF+lo, mx=OFF+lo+L-1; int B0=p;
    long long tov=-1, tset=-1, lastlp2=-1, nextchk=0; int B=-1,nlp2=0,np2=0,depth=-1,halt=0,lp2pos=0,lp2B=0; long long tback=-1; int Bcur=-1;
    char buf[4000]; buf[0]=0;
    for(long long t=0;t<MAXT;t++){
      int c=tp[p];
      if(q==5&&c){halt=1;break;}
      if(tov>=0 && q==2&&c==0&&tp[p+1]&&tp[p+2]){ int lg=tp[p-1]&&!tp[p-2]&&tp[p-3]; np2++; if(lg){nlp2++; lastlp2=t-tov; lp2pos=p; lp2B=Bcur;
          int n=sprintf(buf+strlen(buf)," LP2@%lld:%+d(B%+d)",t-tov,p-B0,Bcur<0?-9999:p-Bcur); (void)n;} }
      if(tov>=0 && tset<0 && t>=nextchk && q==2 && tp[p-1]==1){
        int w0=tp[p],w1=tp[p+1],w2=tp[p+2]; int ok=(w0==0&&w1==1&&w2==0)||(w0==1&&w1==1&&w2==0)||(w0==0&&w1==0&&w2==0)||(w0==1&&w1==0&&w2==0);
        if(ok){ int lo2=p-2-DEPTH-8; if(lo2<mn) lo2=mn; int d=lparse(lo2,p-2,0);
          if((d>=DEPTH || lo2+ (p-2-lo2+1-d) - mn <=4 ) && rparse(p+3,mx)<=1){ tset=t; B=p; depth=d; nextchk=t+1; if(snap){ fprintf(snap,"S %lld %d %d C 0 ",t-tov,mn-OFF,p-OFF); for(int k=mn;k<=mx;k++) fputc(48+tp[k],snap); fputc(10,snap);} }
          else nextchk=t+50;
        }
      }
      tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; if(p<mn){mn=p; tov=t;} if(p>mx)mx=p;
      if(tset>=0 && t>tset+200000) break;
    }
    printf("%d tov=%lld lset=%lld B0=%d B=%+d np2=%d nlp2=%d lastlp2=%lld halt=%d%s\n",li,tov,tset<0?-1:tset-tov,B0-OFF,B<0?-99999:B-B0,np2,nlp2,lastlp2,halt,buf);
    fflush(stdout);
  }
}
