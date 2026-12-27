// passlev: the level of every leftward pass at the step it starts (the head reverses from right to left by a real
// left move of a left-arriving state), with levels as in cpslev (0 = halts, k = turns back at a cell whose arrivals
// have lowest level k-1, J = reaches fresh tape or deeper than J).  Histogram by level and how the pass ended.
// Levels are computed from the tape left of the head at that moment.   usage: passlev M STEPS J [T0]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2]; int J; int larr[6]; int TS=-1,TR=-1;
#define TURN(s,r) (TS<0||((s)==TS&&(r)==TR))
unsigned char*tp; long lo,hi;
typedef struct{signed char v[6];} V;
static V stepv(V prev,int c){ V o; int mn=J; for(int s=0;s<6;s++) if(larr[s]&&prev.v[s]<mn) mn=prev.v[s];
  for(int s=0;s<6;s++){ if(H[s][c]) o.v[s]=0; else if(D[s][c]<0) o.v[s]=prev.v[S[s][c]]; else o.v[s]= 1+mn<J?1+mn:J; } return o; }
int main(int argc,char**argv){ const char*m=argv[1]; long long N=(long long)atof(argv[2]); J=atoi(argv[3]); long long T0=argc>4?(long long)atof(argv[4]):0; if(argc>5){TS=argv[5][0]-65;TR=argv[5][1]-48;}
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  for(int i=0;i<6;i++)for(int r=0;r<2;r++) if(!H[i][r]&&D[i][r]<0) larr[S[i][r]]=1;
  if(getenv("LMASK")){ for(int i=0;i<6;i++)larr[i]=0; for(const char*q=getenv("LMASK");*q;q++)larr[*q-'A']=1; }
  V vb; for(int s=0;s<6;s++)vb.v[s]=J; for(int it=0;it<20;it++){ V n; for(int s=0;s<6;s++){ if(H[s][0]) n.v[s]=0; else if(D[s][0]<0) n.v[s]=vb.v[S[s][0]]; else n.v[s]=J; } vb=n; }
  long L=1L<<27; tp=calloc(L,1); long p=L/2; lo=hi=p; int st=0; long hist[32]={0}; long long first[32]; memset(first,-1,sizeof first); int pd=1; long maxscan=0;
  V*lab=malloc(sizeof(V)*4096);
  for(long long n=0;n<N;n++){ int r=tp[p]; int d=D[st][r]; int ns=S[st][r]; tp[p]=W[st][r];
    if(n>=T0 && d<0 && pd>0 && TURN(st,r)){ // a leftward move after a rightward one: pass starts; new head cell p-1 in state ns
      // level of arrival (p-1, ns): compute labels from the edge up to p-1 -- but only the last cells matter if the zone is dead: scan from the edge, cap work
      long x0=lo; long len=p-1-x0+1; int lev;
      if(len>400){ // far from the edge: start from the "safe" vector 3000 cells back (levels there are J unless structure is deeper; report separately)
        V q; for(int s=0;s<6;s++)q.v[s]=J; for(long x=p-1-400;x<=p-1;x++) q=stepv(q,tp[x]); lev=q.v[ns]+16; }
      else { V q=vb; for(long x=x0;x<=p-1;x++) q=stepv(q,tp[x]); lev=q.v[ns]; }
      hist[lev]++; if(first[lev]<0)first[lev]=n; if(getenv("SHOW")&&lev<16) printf("%lld:%ld:%d ",n-T0,p-1-lo,lev); }
    st=ns; p+=d; if(p<lo)lo=p; if(p>hi)hi=p; pd=d; }
  printf("passes by level at start (near = within 400 cells of the edge, exact; far = levels relative to a safe cell 400 back):\n");
  for(int i=0;i<=J;i++) if(hist[i]) printf("  near level %d%s: %ld (first at step %lld)\n",i,i==J?"+":"",hist[i],first[i]);
  for(int i=0;i<=J;i++) if(hist[16+i]) printf("  far  level %d%s: %ld (first at step %lld)\n",i,i==J?"+":"",hist[16+i],first[16+i]); }
