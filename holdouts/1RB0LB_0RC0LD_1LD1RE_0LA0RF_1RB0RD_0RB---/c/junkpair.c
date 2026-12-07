// junkpair.c: the deficit word pass (same rules as piperun.c), one line per round r: r, d (stop of round r minus stop of
// round r-1, in cells), w (the tokens of round r-1 after its last doubler token D: A = 000, B = 100), the block type
// round r wrote where it read D, the count n it brought there (-1 if above 2^40), junk flag (stop followed by a 1),
// the offset of that block before D (1 or 2) and whether it began with a 0.  Read by py/junkmargin.py.
// usage: gcc -O2 -o junkpair c/junkpair.c && ./junkpair ROUNDS > pair.txt   (400,000 rounds: about 25 minutes)
// deficit word pass, logs per round r: tail of round r-1 after its last doubler token (w), and the count
// round r brings to the block that reads that doubler token.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef struct {long pos; char ty; long n; int z;} Tok;
int main(int argc,char**argv){
  long R=atol(argv[1]); long N=1L<<28; uint8_t*T=calloc(N,1); long F0=N/2; T[F0]=1;
  long M=N/3; Tok*pt=malloc(M*sizeof(Tok)),*ct=malloc(M*sizeof(Tok)); long np=0,nc;
  long prevstop=F0;
  for(long r=1;r<=R;r++){
    long F=F0-2*r; T[F]=1;T[F+1]=0;
    long p=F,e=0,c=0; nc=0; long nin=1; int z=0;
    for(;;){
      if(e<62&&c==(1L<<e))break;
      uint8_t*w=T+p; long n= e<40? (1L<<e)-c : -1;
      if(w[0]==0){ if(!z){nin=n;z=1;} w[0]=1;c++; continue;}
      if(!z) nin=n;
      if(w[2]==0){ int b= e==0?0:!(c&1); w[0]=b;w[1]=0; ct[nc++]=(Tok){p,b?'B':'A',nin,z}; if(e>0){e--;c/=2;} p+=3;}
      else if(w[1]==0&&w[3]==0){ ct[nc++]=(Tok){p,'D',nin,z}; e++;c*=2;p+=4;}
      else if(w[1]==0){ w[0]=0;w[2]=0;w[3]=1;c++; z=1; continue;}
      else { printf("111 round %ld\n",r); return 0;}
      z=0;
    }
    if(r>2){
      // last D of previous round
      long iD=np-1; while(iD>=0&&pt[iD].ty!='D')iD--;
      char wbuf[64]; int wl=0; for(long i=iD+1;i<np&&wl<60;i++) wbuf[wl++]=pt[i].ty; wbuf[wl]=0;
      // block of round r reading token iD: start at pos-1 or pos-2
      long n=-2; char bty='-'; int dd=0,zz=0;
      for(long k=nc-1;k>=0;k--){ long d=pt[iD].pos-ct[k].pos; if(d==1||d==2){n=ct[k].n;bty=ct[k].ty;dd=d;zz=ct[k].z;break;} if(ct[k].pos<pt[iD].pos-3)break;}
      printf("%ld %ld %s %c %ld %d %d %d\n",r,p-prevstop,wl?wbuf:"_",bty,n,T[p+1],dd,zz);
    }
    memcpy(pt,ct,nc*sizeof(Tok)); np=nc; prevstop=p;
  }
}
