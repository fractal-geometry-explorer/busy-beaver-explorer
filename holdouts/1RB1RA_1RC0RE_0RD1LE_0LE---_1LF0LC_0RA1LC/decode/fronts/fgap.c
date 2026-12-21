// Front census for 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (stack model, rules as in py/stack.py). Usage: fgap N K
// runs N macro steps; at every K-th trip start (after 2,000 trips) splits the word into runs of 13, separators 14 and fronts,
// and tallies the number of 13s between front k and front k+1 (body only: the right-end tail is skipped).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// stack model; at every pass start parse M (top first) into tokens X=13, Y=14, other=front char.
// front clusters = maximal runs of other chars. For consecutive clusters record gap = #X tokens between, and #Y.
#define CAP (1L<<28)
int *L,*M; long nl,nm;
static inline int mget(long i){ return (nm-1-i>=0)?M[nm-1-i]:0; }
long hist[64][64]; // [k front index capped 63][gapX capped 63]
long minx[64]; long passes=0;
int main(int argc,char**argv){ long N=atol(argv[1]); long K=atol(argv[2]); L=malloc(4*CAP); M=malloc(4*CAP);
  for(int i=0;i<64;i++)minx[i]=1L<<40;
  int mode=2; nl=0; L[nl++]=1; nm=0; M[nm++]=3; M[nm++]=1; long nfmax=0;
  for(long n=0;n<N;n++){
    if(mode==0){ int t=mget(0);
      if(t>=2){ M[nm-1]=t-2; M[nm++]=1; mode=1; }
      else if(t==1){ int u=mget(1); nm-=2; if(nm<0)nm=0; L[nl++]=u+1; }
      else { int c=mget(1); if(c>=1){ nm--; if(nl)L[nl-1]++; else L[nl++]=0; mode=2;}
        else { int c2=mget(2); if(c2==0){ nm-=3; if(nm<0)nm=0; M[nm++]=1; if(nl)L[nl-1]++; else L[nl++]=0; mode=1;}
          else { printf("HALT-BR at %ld\n",n); return 0; } } }
      continue; }
    int c=M[nm-1];
    if(mode==1){
      if(nl==0){ nm--; L[nl++]=c; mode=0; passes++;
        if(passes>2000 && passes%K==0){
          long bot=0; while(bot<nm&&M[bot]==0)bot++;
          long tailstart=bot; for(long j=bot;j+3<nm;j++){ if(M[j+3]==1&&M[j+2]==3&&M[j+1]==1&&M[j]==3){tailstart=j;break;} }
          long i=nm-1; int k=-1; long gx=0; int infront=0;
          while(i>=tailstart){
            if(i-1>=bot && M[i]==1 && (M[i-1]==3||M[i-1]==4)){ if(infront){infront=0;} if(M[i-1]==3)gx++; i-=2; continue; }
            if(!infront){ infront=1; if(k>=0){ int kk=k>63?63:k; long g=gx>63?63:gx; hist[kk][g]++; if(gx<minx[kk])minx[kk]=gx; } k++; gx=0; }
            i--;
          }
          if(k+1>nfmax)nfmax=k+1;
        }
        continue;}
      int a=L[nl-1];
      if(a==1){ nl--; M[nm-1]=c+3; }
      else { L[nl-1]=a-2; M[nm-1]=c+2; mode=2; }
    } else {
      if(nl==0){ nm--; L[nl++]=c+1; mode=0; passes++; continue;}
      int a=L[nl-1];
      if(a<=1){ nl--; M[nm++]=(a==0?1:2); mode=1; }
      else { L[nl-1]=a-2; M[nm++]=1; }
    }
  }
  printf("passes %ld |M| %ld max fronts %ld\n",passes,nm,nfmax);
  for(int k=0;k<20;k++){ long tot=0; for(int g=0;g<64;g++)tot+=hist[k][g]; if(!tot)continue; printf("gap after front %d: min %ld  n=%ld  small:",k,minx[k],tot); for(int g=0;g<6;g++)printf(" %d:%ld",g,hist[k][g]); printf("\n"); }
}
