// build: gcc -O2 -o /tmp/xpath tools/defectgas/xpath.c
// usage: xpath MACHINE L|R STEPS XSTATE : at every off-rhythm turn at a pre-primed cluster, the 111s (maximal runs of three
// 1s) that were on the tape between the pair and the turning head's origin when the head set out from its origin.
// origin = the cell where the head last turned left after at least 8 steps of net rightward travel (as in xchain.py)
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2]; unsigned char*tp; long long *lc;
int is3(long s){return !tp[s-1]&&tp[s]&&tp[s+1]&&tp[s+2]&&!tp[s+3];}
int main(int argc,char**argv){ char*m=argv[1]; int mir=argv[2][0]=='R'; long long N=atoll(argv[3]); int X=argv[4][0]-'A';
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=(t[1]=='R'?1:-1)*(mir?-1:1);S[i][r]=t[2]-'A';}
  long L=1L<<28; tp=calloc(L,1); lc=calloc(L,8); long p=L/2,lo=p,origin=p; int st=0,ld=0,run=0; long long cnt=0,hit=0,on=0,built=0;
  long o3[512]; int no3=0; char osnap[200];
  for(long long n=0;n<N;n++){int r=tp[p];
    if(st==X&&r==1&&ld==-1&&!tp[p+1]&&!tp[p-4]&&!tp[p-3]&&tp[p-2]&&tp[p-1]){ cnt++; int any=0; long long last=-1; for(long y=p-4;y<=p;y++) if(lc[y]>last) last=lc[y]; if(last>=on) built++;
      for(int i=0;i<no3;i++) if(o3[i]>p&&o3[i]<origin-8){ if(!any) printf("%lld wall+%ld origin +%ld (set out %lld ago): 111 at",n,p-lo,origin-p,n-on); any=1; printf(" +%ld",o3[i]-p);}
      if(any){hit++; printf("\n");} }
    if(H[st][r]){printf("HALT %lld\n",n);return 0;}
    int w=W[st][r],d=D[st][r]; if(w!=r) lc[p]=n; tp[p]=w;
    if(d!=ld){ if(ld==1&&run>=8){ origin=p; on=n; no3=0; for(long s=p-1;s>p-400&&s>lo;s--) if(is3(s)&&no3<512) o3[no3++]=s; } run=0; }
    run++; ld=d; p+=d; st=S[st][r]; if(p<lo)lo=p; }
  fprintf(stderr,"%lld turns, %lld with a 111 between the pair and the origin when the head set out, %lld with the cluster changed after the head set out\n",cnt,hit,built);
}
