// Ensemble around a frozen "2 0" of the run (README, "Why the 3/2 map is Collatz-hard").  Input: a tape written by
// arrivals.c (DUMP=1) at the emission that froze a 2 0.  Sample 0 is the tape itself; every other sample changes each
// background run between the new runner and the 2 0 by -1, 0 or +1 blocks (kept >= 1) and runs the machine until the
// 2 0 is gone.  Output: the histogram of d (cycles from a runner's arrival next to the 2 0 to the next emission; 199 =
// no runner arrived) and the deepest stage seen at that place at an emission: 2 0 only, 1 0, 0 0, halt.
// usage: gcc -O2 -o ensemble ensemble.c && ./ensemble dump/s1_5_1311874_d1.txt 2000 7 1 5000   (FILE SAMPLES SEED PERTURB MAXCYCLES)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1L<<21)
#define OFF (1L<<18)
static unsigned char t[N]; static char buf[1<<22];
int nb; int B[1<<20];
static unsigned long long rs=88172645463325252ULL; static unsigned rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (unsigned)rs; }
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); if(!fgets(buf,sizeof buf,f)) return 1; fclose(f); int L=strlen(buf); while(L&&buf[L-1]<'0')L--;
  long S=atol(argv[2]); rs^=atol(argv[3])*2654435761ULL; int pert=atoi(argv[4]); long MAXC=atol(argv[5]);
  // blocks
  nb=0; { int k=0; for(int i=0;i<L;i++){ if(buf[i]=='1') k++; else { B[nb++]=k; k=0; } } }
  int ti=-1; for(int i=2;i+1<nb;i++) if(B[i]==2&&B[i+1]==0){ti=i;break;}
  if(ti<0){ fprintf(stderr,"no 2 0\n"); return 1; }
  long cnt[8]={0}; static long dh[200];
  static int B2[1<<20];
  for(long smp=0;smp<S;smp++){
    int n2=0; for(int i=0;i<nb;i++){ if(pert && smp>0 && i>=2 && i<ti && B[i]==3 && (i==2||B[i-1]!=3)){ // start of a background run
        int j=i; while(j<ti&&B[j]==3) j++; int run=j-i; int r=(int)(rnd()%3)-1; int nr=run+r; if(nr<1) nr=1; for(int k=0;k<nr;k++) B2[n2++]=3; i=j-1; continue; }
      if(i==ti) { /*mark*/ }
      B2[n2++]=B[i]; }
    // target index in B2
    int t2=-1; for(int i=2;i+1<n2;i++) if(B2[i]==2&&B2[i+1]==0){t2=i;break;}
    memset(t,0,N); long q=OFF; long tc=0; for(int i=0;i<n2;i++){ if(i==t2) tc=q; for(int k=0;k<B2[i];k++) t[q++]=1; t[q++]=0; }
    long hi=q, p=OFF+1, lo=OFF; int s=5; long cyc=0; int stage=2, seen220=0; int res=0; long arr=-1,dd=-1;
    for(long k=0;;k++){ int x=t[p]; int nx=Nx[s][x]; if(nx<0){ res=5; break; } t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; if(p>hi)hi=p; if(p<4||p>N-4){res=-1;break;}
      if(s==5&&t[p-1]==1&&!t[p-2]&&!t[p-3]){ int ok=1; for(long i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;} if(!ok) continue; cyc++; if(cyc>MAXC){res=0;break;}
        long qq=p-1; int b0=0; while(t[qq]){b0++;qq++;} qq++; int b1=0; while(t[qq]){b1++;qq++;}
        if(!(b0==4&&b1==2)&&arr<0){ long qa=qq+1; while(qa<hi+2){ long s0=qa; int b=0; while(t[qa]){b++;qa++;} qa++; if(b%2==0){ if(b==2&&qa==tc&&t[tc]&&t[tc+1]&&!t[tc+2]) arr=cyc; break;} } }
        if(cyc>1&&b0==4&&b1==2&&arr>=0&&dd<0){ dd=cyc-arr; }
        if(cyc>1&&b0==4&&b1==2){ // emission: inspect window
          long a=tc-14; while(a>0&&t[a-1]) a--; // align to block start
          int wb[16],nw=0; long c=a; while(c<tc+14&&nw<16){ int b=0; while(t[c]){b++;c++;} c++; wb[nw++]=b; }
          int z=0,st=0; for(int i=0;i<nw;i++){ if(wb[i]==0) z=1; if(i+1<nw&&wb[i+1]==0){ if(wb[i]==2&&st<2) st=2; if(wb[i]==1&&st<3) st=3; if(wb[i]==0&&st<4) st=4; if(wb[i]==2&&i>0&&wb[i-1]==2) seen220=1; } }
          if(getenv("DBG")&&smp==0){ fprintf(stderr,"cyc %ld:",cyc); for(int i=0;i<nw;i++) fprintf(stderr," %d",wb[i]); fprintf(stderr,"\n"); }
          if(st>stage) stage=st;
          if(!z){ res=stage; break; } } } }
    if(res==5) stage=5; if(res==0) stage=0;
    cnt[stage]++; if(seen220) cnt[6]++; if(dd>=0&&dd<200) dh[dd]++; else dh[199]++;
    if(smp==0) printf("unperturbed: stage %d%s\n",stage,seen220?" (2 2 0 seen)":"");
  }
  printf("d:"); for(int i=0;i<200;i++) if(dh[i]) printf(" %d:%ld",i,dh[i]); printf("\n"); printf("%s samples %ld: timeout %ld | 2 0 only %ld | 1 0 %ld | 0 0 %ld | halt %ld | (2 2 0 seen %ld)\n",argv[1],S,cnt[0],cnt[2],cnt[3],cnt[4],cnt[5],cnt[6]);
}
