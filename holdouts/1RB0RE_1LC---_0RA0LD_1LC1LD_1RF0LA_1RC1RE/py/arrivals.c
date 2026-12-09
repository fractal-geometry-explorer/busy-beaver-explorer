// Arrivals at frozen particles (README, "Why the 3/2 map is Collatz-hard").  At each sweep start, look at the first
// runner (first even block after the gadget) and the blocks right after it: type 1 = "2 0" (the runner touches a
// frozen fused runner), 2 = "2 2 0", 3 = "2 1 0", 9 = "2 2 x" with x != 0 (an ordinary merge).  At the next emission
// print one line per arrival: type, cycle, d = cycles from the arrival to that emission, step, the runner's start
// cell and the first non-background block's cell (both from the gadget).  A halt needs d = 1 at a type-1 arrival
// (frozen 2 0), then d = 2 at a type-2 arrival (frozen 1 0), ...  With DUMP=1 the whole tape at the emission after a
// type-1 or type-2 arrival with d <= 2 is written to dump/s<type>_<start>_<cycle>_d<d>.txt (input of ensemble.c).
// usage: gcc -O2 -o arrivals arrivals.c && ./arrivals START STEPS > arr.txt    (START 0 = A, 5 = F twin, 3 = D mirror)
#include <stdio.h>
#include <stdlib.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1L<<26)
static unsigned char t[N];
#define MP 64
long pc[MP],pt[MP],pr[MP],pw[MP],ps[MP]; int np=0;
int DUMP=0; int main(int argc,char**argv){ if(getenv("DUMP")) DUMP=1; int s=atoi(argv[1]); int s0=s; double lim_=atof(argv[2]); long lim=(long)lim_; long p=N/2,lo=p,hi=p,cyc=0;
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
