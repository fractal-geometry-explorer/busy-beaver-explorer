// farpar: FAR closure (tools/far/farclosure.h) with a hand-shaped automaton on the edge side of a sweeper.
// The edge side is read from the blank far end toward the head.  DFA state = (the first PZ cells after the first 1,
// kept exactly; the last NW cells; parity of the number of 0s so far if PAR; parity class of the first block of
// two or more 1s if GUARD).   usage: farpar MACHINE EDGE(L|R) NW PZ PAR GUARD [maxEvents]
#include "../far/farclosure.h"
using namespace std;
int main(int argc,char**argv){ string m=argv[1]; bool edgeL=argv[2][0]=='L'; int NW=atoi(argv[3]),PZ=atoi(argv[4]),PAR=atoi(argv[5]),GUARD=atoi(argv[6]); long long maxE=argc>7?atoll(argv[7]):200000000;
  FarTM tm; tm.ns=6; for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){tm.n[i][r]=-1;tm.w[i][r]=0;tm.d[i][r]=1;continue;} tm.w[i][r]=t[0]-'0'; tm.d[i][r]=(t[1]=='R'?1:-1)*(edgeL?-1:1); tm.n[i][r]=t[2]-'A'; }
  // state: string  prefix|window|z|g|run   (run = current run of 1s capped at 2, needed for the guard)
  vector<string> st; unordered_map<string,long long> id; st.push_back(""); id[""]=0; long long cnt=1;
  auto delta=[&](long long r,long long b)->long long{ if(r==0&&b==0)return 0;
    string s=st[r]; string pre,win; int z=0,g=0,run=0,nz=0;
    if(!s.empty()){ size_t a=s.find('|'),b2=s.find('|',a+1); pre=s.substr(0,a); win=s.substr(a+1,b2-a-1); z=s[b2+1]-'0'; g=s[b2+2]-'0'; run=s[b2+3]-'0'; }
    if((int)pre.size()<PZ) pre+=char('0'+b);
    win+=char('0'+b); if((int)win.size()>NW) win=win.substr(win.size()-NW);
    if(b==1){ if(run<2)run++; if(run==2&&g==0&&GUARD) g=1+((z+1)&1); } // block index = zeros so far + 1
    else { run=0; if(PAR||GUARD) z^=1; }
    if(!PAR&&!(GUARD&&g==0)) z=0;
    string k=pre+"|"+win+"|"+char('0'+z)+char('0'+g)+char('0'+run);
    auto it=id.find(k); if(it!=id.end())return it->second; id[k]=cnt; st.push_back(k); return cnt++; };
  FarResult R=far_closure(tm,delta,maxE,50000000,&cnt);
  printf("NW=%d PZ=%d PAR=%d GUARD=%d: status %d (0 closed, 1 halt reachable, 2 limit), %lld events, %lld DFA states\n",NW,PZ,PAR,GUARD,R.status,R.events,cnt);
}
