// CPS closure on a run-length-abstracted tape (v2).
// A stack is the half tape read from the head outward. Symbols: '0','1' cells; block letters = an alternating
// run of 4*c cells (top bit t), c exact for c<K and "c>=K" for the last class; 'Z' = blank rest of the tape.
// Canonical form: every maximal alternating run of length L>=4 below a wall is  (L mod 4 cells) on top of a block.
// usage: rlcps MACHINE n K [maxcfg] [dumpfile] [startfile]
#include <bits/stdc++.h>
using namespace std;
typedef string str; typedef unsigned long long u64; typedef unsigned int u32;
int n,K; int W[6][2],D[6][2],S[6][2];
inline bool lit(char c){return c=='0'||c=='1';}
inline bool isblk(char c){return c>='a'&&c<='z';}
inline char mkblk(int t,int c){return 'a'+(c-1)*2+t;}
inline int bt(char b){return (b-'a')&1;} inline int bc(char b){return (b-'a')/2+1;}
inline char fl(char c){return c=='0'?'1':'0';}
struct Side{
  unordered_map<str,string> succ;                 // (n-1)-prefix -> next symbols
  unordered_map<str,vector<u32>> wait;            // prefix -> memo keys depending on it
  unordered_map<str,u32> id; vector<str> win;     // interned windows
  vector<vector<pair<char,u32>>> popr; vector<char> popok;
  vector<vector<u32>> pushr[2]; vector<char> pushok[2];
  vector<vector<u32>> cfgs;                       // configs having this window on this side
} G[2];
int curside; u32 curkey; // memo key being computed: win*4 + kind(0 pop,1 push0,2 push1)
deque<u32> dirty[2];
u32 intern(int sd,const str& w){ auto it=G[sd].id.find(w); if(it!=G[sd].id.end())return it->second; u32 i=G[sd].win.size(); G[sd].id[w]=i; G[sd].win.push_back(w);
  G[sd].popr.emplace_back(); G[sd].popok.push_back(0); for(int b=0;b<2;b++){G[sd].pushr[b].emplace_back();G[sd].pushok[b].push_back(0);} G[sd].cfgs.emplace_back(); return i; }
void addgram(int sd,const str& w){ str p=w.substr(0,n-1); string& s=G[sd].succ[p];
  if(s.find(w[n-1])==string::npos){ s.push_back(w[n-1]); auto it=G[sd].wait.find(p);
    if(it!=G[sd].wait.end()){ for(u32 k:it->second) dirty[sd].push_back(k); } } }
void addall(int sd,const str& raw){ for(size_t i=0;i+n<=raw.size();i++) addgram(sd,raw.substr(i,n)); }
string succs(int sd,const str& p){ auto& v=G[sd].wait[p]; if(v.empty()||v.back()!=curkey) v.push_back(curkey);
  auto it=G[sd].succ.find(p); return it==G[sd].succ.end()?string():it->second; }
void extend(int sd,const str& w,int k,vector<str>& out){
  if(k==0||w.back()=='Z'){out.push_back(w);return;}
  if((int)w.size()<n-1){ fprintf(stderr,"short window %s\n",w.c_str()); exit(1);} 
  string s=succs(sd,w.substr(w.size()-(n-1))); for(char y:s) extend(sd,w+y,k-1,out); }
void push(int sd,char c,const str& w,vector<str>& out){
  if(c=='0'&&w[0]=='Z'){out.push_back(w);return;}
  str s=c+w; size_t r=1; while(r<s.size()&&r<5&&lit(s[r])&&s[r]!=s[r-1]) r++;
  if(r>=5){fprintf(stderr,"noncanonical %s\n",s.c_str());exit(1);}
  if(r==4){
    if(isblk(s[4]) && bt(s[4])!=s[3]-'0'){ int c2=min(bc(s[4])+1,K); vector<str> ex; extend(sd,w,3,ex);
      for(auto&e:ex){ str t; t.push_back(mkblk(c-'0',c2)); t+=e.substr(4); out.push_back(t);} return; }
    vector<str> ex; extend(sd,w,2,ex);
    for(auto&e:ex){ str t; t.push_back(mkblk(c-'0',1)); t+=e.substr(3); out.push_back(t);} return; }
  out.push_back(s);
}
void pop(int sd,const str& w,vector<pair<char,str>>& out){
  char t=w[0]; if(t=='Z'){out.push_back({'0',w});return;}
  if(lit(t)){ vector<str> ex; extend(sd,w,1,ex); for(auto&e:ex) out.push_back({t,e.substr(1)}); return; }
  char b='0'+bt(t); int c=bc(t); str rest=w.substr(1); str l3; l3.push_back(fl(b)); l3.push_back(b); l3.push_back(fl(b));
  if(c<K){ if(c==1) out.push_back({b,l3+rest}); else out.push_back({b,l3+mkblk(bt(t),c-1)+rest}); }
  else { out.push_back({b,l3+t+rest}); if(K>1) out.push_back({b,l3+mkblk(bt(t),K-1)+rest}); else out.push_back({b,l3+rest}); }
}
str trunc(const str& s){return s.size()>(size_t)n?s.substr(0,n):s;}
// memo computation; returns true if result changed
bool compute(int sd,u32 key){ u32 w=key>>2; int kind=key&3; curside=sd; curkey=key; str ws=G[sd].win[w];
  if(kind==0){ vector<pair<char,str>> ps; pop(sd,ws,ps); vector<pair<char,u32>> res;
    for(auto&p:ps){ addall(sd,p.second); res.push_back({p.first,intern(sd,trunc(p.second))}); }
    sort(res.begin(),res.end()); res.erase(unique(res.begin(),res.end()),res.end());
    bool ch=res!=G[sd].popr[w]||!G[sd].popok[w]; G[sd].popr[w]=res; G[sd].popok[w]=1; return ch; }
  int b=kind-1; vector<str> pu; push(sd,'0'+b,ws,pu); vector<u32> res;
  for(auto&x:pu){ addall(sd,x); res.push_back(intern(sd,trunc(x))); }
  sort(res.begin(),res.end()); res.erase(unique(res.begin(),res.end()),res.end());
  bool ch=res!=G[sd].pushr[b][w]||!G[sd].pushok[b][w]; G[sd].pushr[b][w]=res; G[sd].pushok[b][w]=1; return ch; }
struct Cfg{u32 l,r; unsigned char s,d; u32 parent;};
vector<Cfg> cf; unordered_map<u64,u32> cmap; deque<u32> work; vector<char> inq;
inline u64 key(int s,int d,u32 l,u32 r){ return ((u64)(s*2+d)<<56) ^ ((u64)l<<28) ^ (u64)r; }
void addcfg(int s,int d,u32 l,u32 r,u32 par){ u64 k=key(s,d,l,r); if(cmap.count(k))return; u32 i=cf.size(); cmap[k]=i; cf.push_back({l,r,(unsigned char)s,(unsigned char)d,par}); inq.push_back(1); work.push_back(i);
  G[0].cfgs[l].push_back(i); G[1].cfgs[r].push_back(i); }
str show(u32 i){ Cfg&c=cf[i]; str L=G[0].win[c.l]; reverse(L.begin(),L.end()); str R=G[1].win[c.r]; str h; h.push_back('A'+c.s);
  return c.d? L+" "+h+"> "+R : L+" <"+h+" "+R; }
void flush_dirty(){ bool any=true; while(any){ any=false; for(int sd=0;sd<2;sd++) while(!dirty[sd].empty()){ any=true; u32 k=dirty[sd].front(); dirty[sd].pop_front();
      u32 w=k>>2; int kind=k&3; bool ok= kind==0? G[sd].popok[w] : G[sd].pushok[kind-1][w]; if(!ok) continue;
      if(compute(sd,k)) for(u32 c:G[sd].cfgs[w]) if(!inq[c]){inq[c]=1;work.push_back(c);} } } }
int main(int argc,char**argv){
  const char*Mc=argv[1]; n=atoi(argv[2]); K=atoi(argv[3]); size_t maxcfg=argc>4?atof(argv[4]):5e7;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=Mc+7*i+3*r; if(t[2]=='-'){S[i][r]=-1;continue;} W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:0;S[i][r]=t[2]-'A';}
  if(argc>6){ FILE*f=fopen(argv[6],"r"); char st[8],dr[8]; static char L[1<<16],R[1<<16];
    while(fscanf(f,"%7s %7s %65535s %65535s",st,dr,L,R)==4){ str l=L,r=R; addall(0,l); addall(1,r); addcfg(st[0]-'A',dr[0]=='>',intern(0,trunc(l)),intern(1,trunc(r)),0xffffffffu);} fclose(f);
  } else addcfg(0,1,intern(0,"Z"),intern(1,"Z"),0xffffffffu);
  long long it=0; long long haltc=-1;
  while(!work.empty()&&haltc<0){
    u32 ci=work.front(); work.pop_front(); inq[ci]=0; it++;
    Cfg c=cf[ci]; int d=c.d,s=c.s; u32 x=d?c.r:c.l, o=d?c.l:c.r;
    if(!G[d].popok[x]) compute(d,x<<2);
    // iterate over a copy since memo may change during flush
    vector<pair<char,u32>> ps=G[d].popr[x];
    for(auto&p:ps){ int r=p.first-'0'; if(S[s][r]<0){haltc=ci;break;}
      int w=W[s][r],d2=D[s][r],s2=S[s][r]; int tg=1-d2; u32 base= tg==d? p.second : o;
      if(!G[tg].pushok[w][base]) compute(tg,(base<<2)|(w+1));
      vector<u32> pu=G[tg].pushr[w][base];
      for(u32 y:pu){ if(tg==d){ if(d) addcfg(s2,d2,o,y,ci); else addcfg(s2,d2,y,o,ci); }
                     else { if(tg==0) addcfg(s2,d2,y,p.second,ci); else addcfg(s2,d2,p.second,y,ci); } } }
    flush_dirty();
    if(cf.size()>maxcfg){ printf("GIVEUP configs %zu winL %zu winR %zu\n",cf.size(),G[0].win.size(),G[1].win.size()); return 2; }
    if(it%5000000==0) fprintf(stderr,"it %lld cfgs %zu work %zu winL %zu winR %zu\n",it,cf.size(),work.size(),G[0].win.size(),G[1].win.size());
  }
  if(haltc>=0){ printf("HALT reachable in abstraction after %zu configs; path (latest first):\n",cf.size()); u32 i=haltc; int k=0; while(i!=0xffffffffu&&k<400){ printf("  %s\n",show(i).c_str()); i=cf[i].parent; k++; } return 1; }
  size_t gl=0,gr=0; for(auto&p:G[0].succ) gl+=p.second.size(); for(auto&p:G[1].succ) gr+=p.second.size();
  printf("CLOSED, no halt: configs %zu, windows L %zu R %zu, n-grams L %zu R %zu\n",cf.size(),G[0].win.size(),G[1].win.size(),gl,gr);
  if(argc>5&&strcmp(argv[5],"-")){ FILE*f=fopen(argv[5],"w"); fprintf(f,"n %d K %d\n",n,K);
    for(int sd=0;sd<2;sd++) for(auto&p:G[sd].succ) for(char y:p.second) fprintf(f,"G%d %s%c\n",sd,p.first.c_str(),y);
    for(auto&c:cf) fprintf(f,"C %c %c %s %s\n",'A'+c.s,c.d?'>':'<',G[0].win[c.l].c_str(),G[1].win[c.r].c_str()); fclose(f);}
  return 0;
}
