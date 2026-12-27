// Every row of up to J single defects (far apart, gaps mod 4) left of a pair 00 1 00 that has just been made (README, section 12).
//   g++ -O3 -o /tmp/rows holdouts/halving-cascade/c/rows.cpp && /tmp/rows LAW J PART PARTS     (1 14 in 4 parts: 40 s each)
// LAW 1: only rows in which the ground right of each 0000 keeps the rule, LAW 0: all rows.  A defect is chosen only when the head comes to it.
// Kinds: 0 a run of 2, 2 a run of 4, 10 to 13 the pair in its four stages.  Printed for a halt: gap mod 4 and o (run of 2) or Z (0000), nearest first.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
struct D{signed char g,k;};
struct St{D L[40],R[40];int nl,nr;int V,p,g,right,stage,fresh,lastV;char ch[40];};
int law,J;long long cnt[7][40];long long shown=0;int part,parts;long long nodes=0;
static void run(St s){
  D*L=s.L,*R=s.R;
  while(true){
    if(s.right){D&b=R[s.nr-1];for(int i=0;i<(b.g&3);i++){s.p^=s.V;s.V^=1;}s.g=(s.g+b.g)&3;b.g=0;int k=b.k;
      if(k>=10){ if(s.p){cnt[s.stage][s.fresh]++;return;} s.stage++; if(k==13){cnt[4][s.fresh]++; if(shown++<6){printf("HALT nearest first:");for(int i=0;i<s.fresh;i++)printf(" %d%c",s.ch[i]/2,s.ch[i]&1?'Z':'o');puts("");}return;}
        if(k==10){s.V=1;s.g=(s.g+3)&3;b={0,11};}else if(k==11)b={2,12};else b={1,13}; s.right=0;continue;}
      if(s.p){L[s.nl++]={(signed char)s.g,(signed char)k};s.g=0;s.nr--;s.V^=1;s.p=0;}
      else{s.right=0;if(s.V){if(k)b={2,0};else{b={1,0};R[s.nr-2].g=(R[s.nr-2].g+3)&3;}}else{s.V=1;s.g=(s.g+3)&3;b={0,2};R[s.nr-2].g=(R[s.nr-2].g+3)&3;}}
    }else{ s.V^=s.g&1;R[s.nr-1].g=(R[s.nr-1].g+s.g)&3;
      if(s.nl==1){ // choose the next defect left of the outermost: its gap first
        if(s.fresh>=J){cnt[5][0]++;return;}
        // lastV: arrival value of the outermost defect = 1 - colour
        for(int gp=0;gp<4;gp++)for(int k=0;k<=2;k+=2){int col=s.lastV^(gp&1);if(k&&(col||(law&&gp!=(s.lastV?3:2))))continue;
          St t=s;for(int i=t.nl;i>0;i--)t.L[i]=t.L[i-1];t.nl++;t.L[0]={0,(signed char)k};t.L[1].g=gp;t.lastV=1-col;t.ch[t.fresh]=gp*2+(k?1:0);t.fresh++;
          if(t.fresh==5){ if((nodes++)%parts!=part)continue; }
          D d=t.L[--t.nl];t.g=d.g;
          if(t.V){t.g=(t.g+3)&3;t.R[t.nr-1].g=(t.R[t.nr-1].g+1)&3;t.R[t.nr++]={0,0};}
          else{t.L[t.nl++]=d.k?D{(signed char)t.g,0}:D{(signed char)((t.g+3)&3),0};t.g=d.k?2:1;t.right=1;t.p=0;t.V=0;}
          run(t);}
        return;}
      D d=L[--s.nl];s.g=d.g;
      if(s.V){s.g=(s.g+3)&3;R[s.nr-1].g=(R[s.nr-1].g+1)&3;R[s.nr++]={0,0};}
      else{L[s.nl++]=d.k?D{(signed char)s.g,0}:D{(signed char)((s.g+3)&3),0};s.g=d.k?2:1;s.right=1;s.p=0;s.V=0;}
    }}
}
int main(int c,char**v){law=atoi(v[1]);J=atoi(v[2]);part=atoi(v[3]);parts=atoi(v[4]);
 for(int gp=0;gp<4;gp++)for(int k=0;k<=2;k+=2){int col=gp&1;if(k&&(col||(law&&gp!=2)))continue;St s;memset(&s,0,sizeof s);s.R[0]={0,10};s.nr=1;s.L[0]={0,(signed char)k};s.nl=1;s.g=gp;s.fresh=1;s.lastV=1-col;s.ch[0]=gp*2+(k?1:0);run(s);}
 printf("law %d J %d open %lld halts",law,J,cnt[5][0]);long long h=0;for(int i=0;i<40;i++){if(cnt[4][i])printf(" %d:%lld",i,cnt[4][i]);h+=cnt[4][i];}
 long long s3=0;for(int i=0;i<40;i++)s3+=cnt[3][i];printf(" total %lld, passed after three %lld\n",h,s3);}
