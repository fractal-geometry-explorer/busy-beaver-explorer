/* Per phase of T45: at every letter boundary of the phase-start word, the crossing sequence after the normal
   B/E pairs (coded c=>B<C f=>E<F a=>A<F g=>E<C, other as [XY]), the number f of normal pairs, and each letter's
   (j, x) at the phase start and content at the next phase start.  usage: sigc STEPS */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *M="1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE";
int Tw[6][2],Tm[6][2],Ts[6][2];
#define N (1<<17)
unsigned char tape[N]; long pos=N/2; int st=0; long lo=N/2,hi=N/2;
#define MAXK 2048
long B[MAXK+2]; int J[MAXK],X[MAXK]; int nk; int bidx[N];
long long nf[MAXK+1]; int norm[MAXK+1]; char *sq[MAXK+1]; int sl[MAXK+1]; char pend[MAXK+1];
void step(){int b=tape[pos];if(Tw[st][b]<0){printf("HALT\n");exit(1);}tape[pos]=Tw[st][b];pos+=Tm[st][b];st=Ts[st][b];if(pos<lo)lo=pos;if(pos>hi)hi=pos;}
long long lastv=-10; long long t=0; long lastL=-100;
int visit(){ if(pos==lo && st==4 && t-lastv>2){ lastv=t; long L=0; while(tape[pos+1+L]==1)L++; int isnew=(L!=lastL+2); lastL=L; return 1+isnew;} return 0; }
int main(int argc,char**argv){
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*q=M+7*i+3*b;if(q[2]=='-'){Tw[i][b]=-1;continue;}Tw[i][b]=q[0]-'0';Tm[i][b]=q[1]=='R'?1:-1;Ts[i][b]=q[2]-'A';}
  long long LIM=atoll(argv[1]);
  for(int k=0;k<=MAXK;k++)sq[k]=malloc(1<<16);
  memset(bidx,-1,sizeof bidx);
  if(argc>2){ /* synthetic start: E> 0 1 0 W at a fresh tape, W = argv[2] */
    pos=N/2; st=4; tape[pos+1]=1; tape[pos+2]=0; for(int q=0;argv[2][q];q++)tape[pos+3+q]=argv[2][q]-'0'; hi=pos+3+strlen(argv[2])-1; lo=pos; lastv=0; lastL=1;
    LIM=atoll(argv[1]); }
  else while(t<LIM){ step(); t++; if(visit()==2 && t>=900) break; }
  while(t<LIM){
    long i=pos+1; while(tape[i]==1)i++; long w0=i+1;
    nk=0; B[0]=w0; long x=w0;
    while(nk<MAXK){ if(x>hi||tape[x]!=1||x+1>hi)break; long k=x+2; while(k<=hi&&tape[k]==1)k++; long r=k-(x+2); if(k>hi||r%2==0)break; J[nk]=(r+1)/2; X[nk]=tape[x+1]; x=k+1; B[++nk]=x;}
    for(int k=0;k<=nk;k++){bidx[B[k]]=k;nf[k]=0;norm[k]=1;sl[k]=0;sq[k][0]=0;pend[k]=0;}
    printf("PHASE %lld letters %d end ",t,nk); for(long c=B[nk];c<=hi;c++)putchar('0'+tape[c]); putchar('\n');
    long long t0=t;
    while(t<LIM){
      int b=tape[pos]; long old=pos; int mv=Tm[st][b];
      step(); t++;
      if(mv==1 && bidx[pos]>=0){int k=bidx[pos]; pend[k]="ABCDEF"[st];}
      if(mv==-1 && bidx[old]>=0){int k=bidx[old]; char a="ABCDEF"[st], c=pend[k];
         if(norm[k] && c=='B' && a=='E') nf[k]++; else { norm[k]=0; char o;
           if(c=='B'&&a=='C')o='c'; else if(c=='E'&&a=='F')o='f'; else if(c=='A'&&a=='F')o='a'; else if(c=='E'&&a=='C')o='g'; else if(c=='B'&&a=='E')o='n'; else o='?';
           if(sl[k]<(1<<16)-8){ if(o=='?') sl[k]+=sprintf(sq[k]+sl[k],"[%c%c]",c,a); else {sq[k][sl[k]++]=o; sq[k][sl[k]]=0;} } } }
      int v=visit(); if(v==2) break;
    }
    for(int k=0;k<=nk;k++){
      if(k<nk){ printf("L %d %d %lld %s ",J[k],X[k],nf[k],sq[k][0]?sq[k]:"-"); for(long c=B[k];c<B[k+1];c++)putchar('0'+tape[c]); putchar('\n'); }
      else printf("E %lld %s\n",nf[k],sq[k][0]?sq[k]:"-");
    }
    for(int k=0;k<=nk;k++)bidx[B[k]]=-1;
    fflush(stdout);
    if(argc>3) break;
  }
}
