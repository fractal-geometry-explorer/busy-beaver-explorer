// orbit.c M SIDE(L|R: the block side, event = new extreme on that side) P CAP K MAXEV [PRINTN]
// Plain simulation, but at each event the periodic block next to that end is cut down by K words whenever it has
// more than CAP+K words.  Prints state hashes for the first PRINTN events; looks for a cycle of the state
// (state, cells outside the block) with Brent's method.  CAP=0: never cut.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N (1<<26)
static uint8_t *tape;
static uint64_t hashr(uint64_t h,long a,long b){ for(long j=a;j<=b;j++){h^=tape[j];h*=1099511628211ULL;} return h; }
int main(int argc,char**argv){
  const char*m=argv[1]; int side=argv[2][0]; int P=atoi(argv[3]); long CAP=atol(argv[4]); long K=atol(argv[5]); uint64_t maxev=strtoull(argv[6],0,10);
  long pn=argc>7?atol(argv[7]):0;
  int W[6][2],D[6][2],S[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=m+s*7+b*3; if(p[0]=='-'){W[s][b]=1;D[s][b]=1;S[s][b]=6;}else{W[s][b]=p[0]-'0';D[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}}
  tape=calloc(N,1); long pos=N/2,lo=pos,hi=pos; int st=0; uint64_t t=0, ev=0; long removed=0;
  uint64_t bh=0, bev=0, pw=1; long bremoved=0; uint64_t bt=0; long maxsoup=0;
  for(;;){
    int b=tape[pos]; int ns=S[st][b]; if(ns==6){printf("HALT steps %llu events %llu removed %ld\n",(unsigned long long)t,(unsigned long long)ev,removed);return 0;}
    tape[pos]=W[st][b]; pos+=D[st][b]; st=ns; t++;
    if(pos<lo||pos>hi){
      int left=pos<lo; if(left)lo=pos; else hi=pos;
      if(pos<1000||pos>N-1000){ // recentre
        long len=hi-lo+1; long nlo=N/2-len/2; memmove(tape+nlo,tape+lo,len); 
        if(nlo>lo){memset(tape+lo,0,nlo-lo);} else {memset(tape+nlo+len,0,lo-nlo);}
        pos+=nlo-lo; hi+=nlo-lo; lo=nlo; }
      if((left&&side=='L')||(!left&&side=='R')){
        ev++;
        long i,run=0,s0,k; uint64_t h=1469598103934665603ULL^(uint64_t)st; long words, soup;
        if(side=='L'){
          for(i=lo;i+P<=hi;i++){ if(tape[i]==tape[i+P])run++; else run=0; if(run>=6*P)break; }
          if(i+P>hi){ h=hashr(h,lo,hi); words=0; soup=hi-lo+1; }
          else { s0=i-run+1; k=i; while(k+P<=hi && tape[k]==tape[k+P])k++;  // periodic stretch s0 .. k+P-1
            words=(k+P-s0)/P; long e=s0+words*P; // block = s0 .. e-1
            if(CAP && words>CAP+K){ long sh=K*P; memmove(tape+lo+sh,tape+lo,s0-lo+P); memset(tape+lo,0,sh); lo+=sh; pos+=sh; s0+=sh; removed+=K; words-=K; }
            h=hashr(h,lo,s0+P-1); h^=0x9e3779b97f4a7c15ULL; h=hashr(h,e-P,hi); soup=hi-e+1; }
        } else {
          for(i=hi;i-P>=lo;i--){ if(tape[i]==tape[i-P])run++; else run=0; if(run>=6*P)break; }
          if(i-P<lo){ h=hashr(h,lo,hi); words=0; soup=hi-lo+1; }
          else { s0=i+run-1; k=i; while(k-P>=lo && tape[k]==tape[k-P])k--;  // periodic stretch k-P+1 .. s0
            words=(s0-(k-P))/P; long e=s0-words*P; // block = e+1 .. s0
            if(CAP && words>CAP+K){ long sh=K*P; memmove(tape+s0-P+1-sh,tape+s0-P+1,hi-(s0-P+1)+1); memset(tape+hi-sh+1,0,sh); hi-=sh; pos-=sh; s0-=sh; removed+=K; words-=K; }
            h=hashr(h,s0-P+1,hi); h^=0x9e3779b97f4a7c15ULL; h=hashr(h,lo,e+P); soup=e-lo+1; }
        }
        if(soup>maxsoup)maxsoup=soup;
        if((long)ev<=pn) printf("%llu %016llx %ld %ld\n",(unsigned long long)ev,(unsigned long long)h,words+removed,soup);
        if(ev>1000 && h==bh){ printf("CYCLE? event %llu equals event %llu (period %llu events), words then %ld now %ld (growth %ld), steps %llu .. %llu\n",(unsigned long long)ev,(unsigned long long)bev,(unsigned long long)(ev-bev),bremoved,words+removed,words+removed-bremoved,(unsigned long long)bt,(unsigned long long)t); return 0; }
        if(ev==pw){ bh=h; bev=ev; bremoved=words+removed; bt=t; pw*=2; fprintf(stderr,"ev %llu steps %llu words %ld soup %ld maxsoup %ld\n",(unsigned long long)ev,(unsigned long long)t,words+removed,soup,maxsoup); }
        if(ev>=maxev){ printf("no cycle in %llu events, steps %llu words %ld maxsoup %ld\n",(unsigned long long)ev,(unsigned long long)t,words+removed,maxsoup); return 0; }
      }
    }
  }
}
