// halt.cpp: rebuild the tape of a saved list state (jump.cpp / startlist.cpp format, e.g. the fail.bin of a run
// whose astep failed), run the Pascal table 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF from it in its state E (the
// right-turn state), report every break (state B with a 1 under the head or one cell right: TwinE.lean's Break, in
// this table's names) and the halt; with TWIN=<table> H2=<steps>, then run that table on from the halting
// configuration in its state D (the slow twin, which at a break B> 1 writes 0 and goes on, TwinE.lean break_one).
//   g++ -O3 -march=native -o halt halt.cpp && ./halt fail.bin 10000000000
//   TWIN=1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA H2=30000000000 ./halt fail.bin 10000000000
#define main startlist_main
#include "startlist.cpp"
#undef main
int main(int argc,char**argv){ BS st; Ctr c0; load(argv[1],st,c0); byt::St x=byt::St(); 
  // toByte is defined after core? use the same as jump
  x.k=st.k; auto toNF=[](const BV&v){ byt::V o(v.n); for(size_t i=0;i<v.n;i++) o[i]=v.get(v.n-1-i); return o; };
  x.w=toNF(st.w); x.O=toNF(st.O); x.s=toNF(st.s); x.p=st.p; x.r=st.r; x.zk=st.zk;
  if(x.k==0){ x.O.clear(); x.zk=0; } if(x.k==1) x.zk=0; if(x.k==2){ x.s.clear(); x.r=0; if(!x.zk) x.O.clear(); }
  byt::V L,R; byt::cfgOf(x,L,R); long SZ=(long)(L.size()+R.size())*4+(1L<<22);
  vector<unsigned char> t(SZ,0); long h=SZ/2; for(size_t i=0;i<L.size();i++) t[h-1-i]=L[i]; for(size_t i=0;i<R.size();i++) t[h+i]=R[i];
  const char*M=byt::M; printf("table %s\n",M); long long ones=0; for(auto v:t) ones+=v;
  int s=4; long long H=atoll(argv[2]), nb=0;
  for(long long i=0;i<H;i++){ int cc=t[h];
    if(s==1 && (t[h]||t[h+1])){ nb++; if(nb<=5) printf("break %lld at step %lld: B> %d %d (head %ld)\n",nb,i,t[h],t[h+1],h); }
    const char*q=M+s*7+cc*3; if(q[0]=='-'){ printf("halt at step %lld in state %c reading %d; ones on tape %lld\n",i,'A'+s,cc,ones);
      const char*T=getenv("TWIN"); if(!T) return 0; long long H2=atoll(getenv("H2")); int u=3; long long o2=ones; long lo=h,hi=h;
      for(long long j=0;j<H2;j++){ int c2=t[h]; const char*q2=T+u*7+c2*3; if(q2[0]=='-'){ printf("twin halts %lld steps after the break, in state %c reading %d; ones %lld\n",j,'A'+u,c2,o2); return 0; }
        int w2=q2[0]-'0'; o2+=w2-c2; t[h]=w2; h+=q2[1]=='R'?1:-1; u=q2[2]-'A'; lo=min(lo,h); hi=max(hi,h); if(h<2||h>=SZ-2){ puts("tape end"); return 0;} }
      printf("twin: no halt in %lld steps after the break; head range %ld..%ld\n",H2,lo,hi); return 0; }
    int w=q[0]-'0'; ones+=w-cc; t[h]=w; h+=q[1]=='R'?1:-1; s=q[2]-'A'; }
  puts("no halt"); }
