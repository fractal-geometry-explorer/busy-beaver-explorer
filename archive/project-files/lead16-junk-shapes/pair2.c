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
      long iB=iD+1; while(iB<np&&pt[iB].ty!='B')iB++;
      long m=-2,cn=-2; char cty='-'; int cz=0,cdd=0;
      if(iB<np){ m=pt[iB].n; for(long k=nc-1;k>=0;k--){ long d2=pt[iB].pos-ct[k].pos; if(d2==1||d2==2){cn=ct[k].n;cty=ct[k].ty;cz=ct[k].z;cdd=d2;break;} if(ct[k].pos<pt[iB].pos-3)break;} }
      printf("%ld %ld %s %c %ld %d %d %d | %ld %d %c %ld %d %d\n",r,p-prevstop,wl?wbuf:"_",bty,n,T[p+1],dd,zz, m,pt[iB<np?iB:0].z,cty,cn,cz,cdd);
    }
    memcpy(pt,ct,nc*sizeof(Tok)); np=nc; prevstop=p;
  }
}
