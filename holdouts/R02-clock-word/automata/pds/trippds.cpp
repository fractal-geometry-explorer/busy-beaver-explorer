// Trip lemma for the T14 pair as pushdown reachability (post* with summaries).
// Left of the head: the exact tape (the stack).  Right of the head: K cells exactly (head cell first) and the
// state of the L1 automaton on everything beyond them.  Cells that leave the window are fed to the L1 automaton,
// cells that enter it are guessed from the automaton (every predecessor).
// usage: trippds TABLE K [Z Y NZ J0]     env STOP=1: stop at the first abstract halt
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t U;
int TW[6][2],TD[6][2],TS[6][2]; int K; U MASK;
const int NQ=11,QX=10;
int l1(int q,int b){ if(q==QX) return QX; if(q==0) return b?2:0;
  if(q>=1&&q<=4){int n=q-1; if(b) return 1+(n+1)%4; return n==2?5:QX;}
  if(q==5) return b?7:QX; int n=q-6; if(b) return 6+(n+1)%4; return (n==1||n==2)?5:QX; }
bool l1acc(int q){ return q==3||q==7||q==8; }
vector<int> l1pred[NQ][2];
// control c = (((s*16+q)*64+len)<<K)|win ; head = c*16+g.  The window holds len <= K known cells, head cell first.
inline U mkc(int s,int q,int len,U w){ return ((U)((s*16+q)*64+len)<<K)|w; }
inline int cs(U c){ return (c>>K)/1024; } inline int cq(U c){ return ((c>>K)/64)%16; } inline int cl(U c){ return (c>>K)%64; } inline U cw(U c){ return c&MASK; }
inline void pushr(int&q,int&len,U&w,int y){ if(len==K){ q=l1(q,(w>>(K-1))&1); len--; } w=((w<<1)|y)&MASK; len++; }
int NZ=6,BOT; inline int cellv(int g){return g==1;}
struct PH{ size_t operator()(const pair<U,U>&p) const { return p.first*0x9E3779B97F4A7C15ull ^ (p.second+0x7F4A7C15)*0xC2B2AE3D27D4EB4Full; } };
struct Info{ vector<U> ret, incl, callers; };
unordered_map<U,Info> H; deque<U> wl; unordered_set<pair<U,U>,PH> retS,inclS,callS; deque<pair<U,U>> rq;
long nhalt=0,nwrong=0,nout=0,nret=0,nexit=0,nx=0; int ZS=5,YS=4,J0=6; vector<U> badH[5];
void addHead(U h){ if(H.find(h)==H.end()){ H[h]; wl.push_back(h);} }
void addRet(U h,U c){ if(retS.insert({h,c}).second){ H[h].ret.push_back(c); rq.push_back({h,c}); } }
void addIncl(U from,U to){ if(inclS.insert({from,to}).second){ H[from].incl.push_back(to); vector<U> v=H[from].ret; for(U c:v) addRet(to,c); } }
void retEvent(U h,U c){ int g=h%16;
  if(g>=2&&g<BOT){ int below=(g==2)?BOT:g-1; addHead(c*16+below); }
  vector<U> cal=H[h].callers; for(U hc:cal){ U h3=c*16+hc%16; addHead(h3); addIncl(h3,hc); }
  vector<U> inc=H[h].incl; for(U h2:inc) addRet(h2,c); }
void addCall(U callee,U caller){ if(callS.insert({callee,caller}).second){ H[callee].callers.push_back(caller); vector<U> v=H[callee].ret; for(U c:v){ U h3=c*16+caller%16; addHead(h3); addIncl(h3,caller);} } }
string show(U h){ int g=h%16; U c=h/16; static const char*qn[]={"B","L0","L1","L2","L3","S","R0","R1","R2","R3","X"}; string w; for(int i=0;i<cl(c);i++) w+=char('0'+((cw(c)>>i)&1));
  char buf[200]; snprintf(buf,200,"left %s | %c> %s | beyond %s",g==BOT?"wall":g>=2?"0(region)":g?"1":"0",'A'+cs(c),w.c_str(),qn[cq(c)]); return buf; }
int main(int argc,char**argv){
  const char*TAB=argv[1]; K=atoi(argv[2]); MASK=(K==64)?~0ull:((1ull<<K)-1);
  if(argc>3) ZS=argv[3][0]-'A'; if(argc>4) YS=argv[4][0]-'A'; if(argc>5) NZ=atoi(argv[5]); if(argc>6) J0=atoi(argv[6]);
  BOT=2+NZ;
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TAB+(s*2+b)*3; if(t[0]=='-'){TS[s][b]=-1;continue;} TW[s][b]=t[0]-'0';TD[s][b]=t[1]=='R'?1:-1;TS[s][b]=t[2]-'A';}
  for(int q=0;q<NQ;q++)for(int b=0;b<2;b++) l1pred[l1(q,b)][b].push_back(q);
  // initial right sides: prc (one 0, known) then an unread word of L1: beyond = any accepting state
  for(int f=0;f<NQ;f++) if(l1acc(f)) addHead(mkc(ZS,f,1,0)*16+(1+NZ));
  size_t ninit=H.size(); bool STOP=getenv("STOP")!=0; long it=0;
  while(!wl.empty()||!rq.empty()){
    if(!rq.empty()){ auto [h,c]=rq.front(); rq.pop_front(); retEvent(h,c); continue; }
    if(STOP&&nhalt) break;
    if(++it%2000000==0) fprintf(stderr,"heads %zu ret-pairs %zu halts %ld\n",H.size(),retS.size(),nhalt);
    U h=wl.front(); wl.pop_front(); int g=h%16; U c=h/16; int s=cs(c),q=cq(c),len=cl(c); U w=cw(c);
    if(q==QX){ nx++; if(badH[4].size()<5) badH[4].push_back(h); continue; }
    int need=(g==BOT&&s==YS)?J0+1:1;      // cells that must be known
    if(len>0&&g==BOT&&s==YS&&!(w&1)) need=1;
    if(len<need){ // read one more cell from the unread part: every predecessor of q
      for(int xb=0;xb<2;xb++) for(int qp:l1pred[q][xb]){ U h2=mkc(s,qp,len+1,w|((U)xb<<len))*16+g; addHead(h2); addIncl(h2,h); }
      continue; }
    int b=w&1;
    if(g==BOT&&s==YS&&b==1){ nret++; bool ok=true; for(int i=0;i<J0;i++) if(!((w>>i)&1)) ok=false; if((w>>J0)&1) ok=false;
      if(!ok){ nwrong++; if(badH[2].size()<5) badH[2].push_back(h); continue; }
      int f=q; for(int i=len-1;i>J0;i--) f=l1(f,(w>>i)&1);
      if(!l1acc(f)){ nout++; if(badH[3].size()<5) badH[3].push_back(h);} continue; }
    if(TS[s][b]<0){ nhalt++; if(badH[1].size()<5) badH[1].push_back(h); continue; }
    int wr=TW[s][b],d=TD[s][b],s2=TS[s][b];
    if(d>0){ U h2=mkc(s2,q,len-1,w>>1)*16+wr; addHead(h2); addCall(h2,h); }
    else { if(g==BOT){ nexit++; continue; } int q2=q,l2=len-1; U w2=w>>1; pushr(q2,l2,w2,wr); pushr(q2,l2,w2,cellv(g)); addRet(h,mkc(s2,q2,l2,w2)); }
  }
  printf("K=%d initial %zu heads %zu  returns %ld  exits %ld | HALT %ld  wrong-return %ld  return-outside-L1 %ld  beyond-invalid %ld\n",K,ninit,H.size(),nret,nexit,nhalt,nwrong,nout,nx);
  static const char*kn[]={"","halt","wrong return","return outside L1","invalid beyond the window"};
  for(int k=1;k<5;k++) for(U h:badH[k]) printf("  %s: %s\n",kn[k],show(h).c_str());
  return (nhalt||nwrong||nout||nx)?1:0;
}
