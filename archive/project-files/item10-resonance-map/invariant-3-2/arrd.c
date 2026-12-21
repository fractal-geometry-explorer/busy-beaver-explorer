// Arrival events: at each sweep start, the first even block after the gadget (the first runner) and the blocks
// right after it.  Types: 1 = "2 0" (runner next to a frozen fused runner), 2 = "2 2 0", 3 = "2 1 0", 9 = "2 2 x" (x!=0, plain merge).
// When the next emission comes, print: type cyc d=cycles-to-emission step runnerCell firstWallCell(first non-3 block after gadget)
#include <stdio.h>
#include <stdlib.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1L<<26)
static unsigned char t[N];
#define MP 64
long pc[MP],pt[MP],pr[MP],pw[MP],ps[MP]; int np=0;
int DUMP=1; int main(int argc,char**argv){ int s=atoi(argv[1]); int s0=s; double lim_=atof(argv[2]); long lim=(long)lim_; long p=N/2,lo=p,hi=p,cyc=0;
  for(long k=0;k<lim;k++){ int x=t[p]; int nx=Nx[s][x]; if(nx<0){printf("HALT %ld\n",k);return 0;} t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; if(p>hi)hi=p;
    if(s==5&&t[p-1]==1&&!t[p-2]&&!t[p-3]){ int ok=1; for(long i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;} if(!ok) continue; cyc++;
      long q=p-1; int b0=0; while(t[q]){b0++;q++;} q++; long q1=q; int b1=0; while(t[q]){b1++;q++;} q++;
      if(b0==4&&b1==2){ for(int i=0;i<np;i++){ printf("%ld %ld %ld %ld %ld %ld\n",pt[i],pc[i],cyc-pc[i],ps[i],pr[i],pw[i]); if(DUMP&&(pt[i]==1||pt[i]==2)&&cyc-pc[i]<=2){ char fn[128]; sprintf(fn,"dump/s%ld_%d_%ld_d%ld.txt",pt[i],s0,cyc,cyc-pc[i]); FILE*f=fopen(fn,"w"); for(long c=p-1;c<=hi+1;c++) fputc('0'+t[c],f); fputc(10,f); fclose(f);} } np=0; continue; }
      // find first even block after gadget
      long qa=q1; long fw=-1; int e=-1; long ec=-1;
      while(qa<hi+2){ long s0=qa; int b=0; while(t[qa]){b++;qa++;} qa++; if(b!=3&&fw<0) fw=s0-(p-1); if(b%2==0){ e=b; ec=s0-(p-1); break;} }
      if(e!=2) continue;
      int n1=0; while(t[qa]){n1++;qa++;} qa++; int n2=0; while(t[qa]){n2++;qa++;}
      int ty=0; if(n1==0) ty=1; else if(n1==2&&n2==0) ty=2; else if(n1==1&&n2==0) ty=3; else if(n1==2) ty=9;
      if(ty&&np<MP){ pt[np]=ty; pc[np]=cyc; ps[np]=k; pr[np]=ec; pw[np]=fw; np++; }
    } }
  fprintf(stderr,"END %ld cycles\n",cyc);
}
