// settle.c (README "The counting engine"): for each tape of `py/preov.py` (just before an overflow), run until the
// tape has exactly the shape of `counting` in lean/Engine.lean: head in C on the engine's first cell, the engine word
// 010/110/000/100 with a 1 on its left, left of that a chain of Chain.lean whose nearest region answers Q0 (d0 digits,
// M, d1 digits, X1, d2 digits, X2, P; at most 4 cells left over at the left end), right of the engine base-3 digits
// 010/110/100 and x2 blocks 1010 up to the end 1.  Checked every 2000 steps.  Prints the first such time after the
// overflow and the P2 windows (all/long) before and after it.
// usage: gcc -O2 -o settle c/settle.c && ./settle preov.txt FIRST LAST STEPS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ];
static char s[100000], tstr[5000];
// left words, written left-to-right as on the tape
const char* LW[7][2]={{"1000","1010"},{"0110",0},{"0100","0101"},{"1",0},{"0001","0101"},{"101",0},{"1101",0}};
// grammar: state 0=D0: d0(kind0)->0, m(1)->1 ; 1=D1: d1(2)->1, x1(3)->2 ; 2=D2a: d2(4)->2, x2(5)->3 ; 3=D2b: d2(4)->3, p(6)->0
int GK[4][2]={{0,1},{2,3},{4,5},{4,6}}; int GN[4][2]={{0,1},{1,2},{2,3},{3,0}};
static unsigned char reach[SZ];
int match(int endcell,const char*w){ int L=strlen(w); for(int k=0;k<L;k++) if(tp[endcell-L+1+k]!=w[k]-'0') return 0; return 1; }
// parse left part: cells [lo .. e] where e = b-2 ; returns remainder length (cells lo..), or -1
int lparse(int lo,int e,int st0){
  int n=e-lo+1; memset(reach,0,n+8); reach[0]=1<<st0; int best=0;
  for(int i=0;i<=n;i++){ if(!reach[i])continue; best=i;
    for(int st=0;st<4;st++) if(reach[i]>>st&1) for(int a=0;a<2;a++){ int kd=GK[st][a];
      for(int v=0;v<2;v++){ const char*w=LW[kd][v]; if(!w)continue; int L=strlen(w); if(i+L>n)continue; if(match(e-i,w)) reach[i+L]|=1<<GN[st][a]; } } }
  return n-best;
}
int rparse(int st,int hi,int*nx,int*nt){ // from cell st to hi; returns remainder length
  int i=st; *nx=0;*nt=0;
  while(i<=hi){ if(i+3<=hi+1 && ( (tp[i]==0&&tp[i+1]==1&&tp[i+2]==0) || (tp[i]==1&&tp[i+1]==1&&tp[i+2]==0) || (tp[i]==1&&tp[i+1]==0&&tp[i+2]==0)) ){
      // ambiguity with X=1010: prefer X if 1010 and the rest continues
      if(i+4<=hi+1 && tp[i]==1&&tp[i+1]==0&&tp[i+2]==1&&tp[i+3]==0){ i+=4; (*nx)++; continue; }
      i+=3; (*nt)++; continue; }
    if(i+4<=hi+1 && tp[i]==1&&tp[i+1]==0&&tp[i+2]==1&&tp[i+3]==0){ i+=4; (*nx)++; continue; }
    break; }
  return hi-i+1;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int i0=atoi(argv[2]),i1=atoi(argv[3]); long long MAXT=atoll(argv[4]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<i0)continue; if(li>=i1)break;
    memset(tp,0,sizeof tp);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int mn=OFF+lo, mx=OFF+lo+L-1; int lo0=mn;
    long long tov=-1, tset=-1, nextchk=0; int np2=0,nlp2=0,np2a=0,nlp2a=0; int B=-1, rem=-1, rrem=-1,nx=0,nt=0,halt=0;
    for(long long t=0;t<MAXT;t++){
      int c=tp[p];
      if(q==5&&c){halt=1;break;}
      if(q==2&&c==0&&tp[p+1]&&tp[p+2]){ int lg=tp[p-1]&&!tp[p-2]&&tp[p-3]; if(tset<0){np2++;nlp2+=lg;} else {np2a++;nlp2a+=lg;} }
      if(tov>=0 && tset<0 && t>=nextchk && q==2 && tp[p-1]==1){
        int w0=tp[p],w1=tp[p+1],w2=tp[p+2]; int ok=(w0==0&&w1==1&&w2==0)||(w0==1&&w1==1&&w2==0)||(w0==0&&w1==0&&w2==0)||(w0==1&&w1==0&&w2==0);
        if(ok){ nextchk=t+2000;
          int r=lparse(mn,p-2,0);
          int rr=rparse(p+3,mx,&nx,&nt);
          if(r<=4 && rr<=1){ tset=t; B=p; rem=r; rrem=rr; }
        }
      }
      tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; if(p<mn){mn=p; tov=t;} if(p>mx)mx=p;
    }
    printf("%d e%d halt=%d tov=%lld settle=%lld dt=%lld B=%d lrem=%d rrem=%d nX=%d nT=%d P2before=%d/%d P2after=%d/%d lo=%d\n",li,(int)strlen(tstr)-1,halt,tov,tset,tset-tov,B-OFF,rem,rrem,nx,nt,np2,nlp2,np2a,nlp2a,mn-OFF);
    fflush(stdout);
  }
}
