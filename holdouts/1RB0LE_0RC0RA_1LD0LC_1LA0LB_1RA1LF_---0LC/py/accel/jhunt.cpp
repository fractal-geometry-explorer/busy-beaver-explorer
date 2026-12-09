// S-event hunt for 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC.
// Iterates the jump map J on the left region P (hierarchical memo, as py/accel/acc.cpp JUMP mode) until a
// special jump; then computes the S event by direct simulation and the next level's P; repeats.
// Checkpoint contract of /mnt/project-files/tools/longrun: state in $LR_CKPT/state.txt (atomic rename).
// Usage: jhunt <P-file> <level>   (the start file is used only when no checkpoint exists)
#include <bits/stdc++.h>
#include <unistd.h>
using namespace std;
typedef unsigned __int128 u128;
static int W[6][2],D[6][2],NS[6][2];
enum {OK=0, EXIT=1, HALT=2, SPECIAL=3, TIMEOUT=4};
static const string RS="111111111010111111111010100000010111", RS2="111111111010111111111010101011101110";
static long long simsteps=0, simevents=0; static double deadline=1e18; static bool timeup=false;
static double now(){ return chrono::duration<double>(chrono::system_clock::now().time_since_epoch()).count(); }
string u2s(u128 v){ if(!v)return "0"; string s; while(v){s+=char('0'+(int)(v%10)); v/=10;} reverse(s.begin(),s.end()); return s;}
u128 s2u(const string&s){ u128 v=0; for(char c:s) if(c>='0'&&c<='9') v=v*10+(c-'0'); return v; }
int jevent(string &x){
  static vector<unsigned char> tape; int l=x.size();
  tape.assign(l+RS.size()+8,0);
  for(int i=0;i<l;i++)tape[i]=x[i]-'0';
  for(size_t i=0;i<RS.size();i++)tape[l+i]=RS[i]-'0';
  int pos=l+RS.size()-12, st=2; long long t=0; simevents++;
  while(1){ int r=tape[pos]; int ns=NS[st][r];
    if(ns<0){simsteps+=t; return HALT;}
    tape[pos]=W[st][r]; pos+=D[st][r]; st=ns; t++;
    if(pos<0){simsteps+=t; return EXIT;}
    if(pos>=(int)(l+RS.size())) break;
    if(t>1000000000LL){fprintf(stderr,"long jump\n"); exit(7);} }
  simsteps+=t;
  if(st!=0) return SPECIAL;
  for(size_t i=0;i<RS2.size();i++) if(tape[l+i]!=RS2[i]-'0') return SPECIAL;
  for(int i=0;i<l;i++) x[i]='0'+tape[i];
  return OK;
}
struct Res{ u128 c; string x; int st; };
static vector<unordered_map<string,Res>> memo; static size_t memobytes=0, memocap=6000000000ULL; static long long clears=0;
static const int L0=8;
Res G(int lev, const string &x0){
  if(lev<(int)memo.size()){ auto it=memo[lev].find(x0); if(it!=memo[lev].end()) return it->second; }
  Res R; R.c=0; R.x=x0;
  if(lev==0){
    while(1){ if((simevents&1023)==0 && now()>deadline) timeup=true;
      if(timeup){R.st=TIMEOUT; return R;}
      string y=R.x; int s=jevent(y); if(s!=OK){R.st=s;break;} R.x=y; R.c++; }
  } else {
    int lb=L0<<(lev-1); int la=x0.size()-lb;
    while(1){
      Res r=G(lev-1,R.x.substr(la));
      R.c+=r.c; R.x.replace(la,lb,r.x);
      if(r.st==TIMEOUT){R.st=TIMEOUT; return R;}
      if(r.st!=EXIT){R.st=r.st;break;}
      if(timeup || now()>deadline){timeup=true; R.st=TIMEOUT; return R;}
      string y=R.x; int s=jevent(y);
      if(s!=OK){R.st=s;break;}
      R.x=y; R.c++;
    }
  }
  if(memocap && memobytes>memocap){ for(auto&m:memo) unordered_map<string,Res>().swap(m); memobytes=0; clears++; }
  if(lev>=(int)memo.size()) memo.resize(lev+1);
  memo[lev][x0]=R; memobytes += 3*x0.size()+160;
  return R;
}
// ---- S event by direct simulation of carry events (as py/accel/chain.py) ----
const char*XU[2]={"111110","111011"}; const char*YU[4]={"111011","111010","111111","111110"};
string cstr(const vector<int>&ds){string s; for(int i=ds.size()-1;i>=0;i--) s+= (i%2==0)?XU[ds[i]]:YU[ds[i]]; return s;}
bool parseR(const string&s0, string&L, vector<int>&ds, int&n){
  size_t p=s0.find('1'); if(p==string::npos) return false; string t=s0.substr(p);
  n=0; while(t.size()>=6 && t.compare(t.size()-6,6,"010111")==0){t.resize(t.size()-6);n++;}
  if(n==0) return false; t+="010111"; n--;
  if(t.size()<11 || t.compare(t.size()-11,11,"11111010111")!=0) return false;
  t.resize(t.size()-11); ds.clear();
  while(t.size()>=6){ string u=t.substr(t.size()-6); int f=-1;
    if(ds.size()%2==0){for(int i=0;i<2;i++)if(u==XU[i])f=i;} else {for(int i=0;i<4;i++)if(u==YU[i])f=i;}
    if(f<0)break; ds.push_back(f); t.resize(t.size()-6);}
  L=t; return true;}
// returns 0 S found (Lout, info), 1 halt, 2 other failure
int sevent(string L, int m, int n, long long maxe, string&Lout, string&info){
  vector<int> ones(m); for(int i=0;i<m;i++) ones[i]= i%2==0?1:3;
  for(long long e=0;e<maxe;e++){
    string s=string(64,'0')+L+cstr(ones)+"111110"+"10111"; for(int i=0;i<n;i++)s+="010111";
    int N=s.size()*2+100000; vector<unsigned char> tape(N,0);
    for(size_t i=0;i<s.size();i++)tape[i]=s[i]-'0';
    int pos=s.size(),hi=pos,st=1,c=0; long long t=0; bool done=false;
    while(!done){int r=tape[pos];int ns=NS[st][r];
      if(ns<0){char b[200]; snprintf(b,200,"HALT in carry event %lld at step %lld, cell %d of %zu",e,t,pos,s.size()); info=b; return 1;}
      tape[pos]=W[st][r];pos+=D[st][r];st=ns;t++;
      if(pos<2||pos>=N-2){info="ran off the window"; return 2;}
      if(pos>hi){hi=pos; if(st==1){ c++; string cur(pos,'0'); for(int i=0;i<pos;i++)cur[i]='0'+tape[i];
          string L2; vector<int> ds; int n2; if(parseR(cur,L2,ds,n2)){
            if(c!=3){ char b[300]; snprintf(b,300,"S at carry %lld, %d sweeps, %lld steps, new wall %d, new counter %zu units starting",e,c,t,n2,ds.size());
              info=b; for(size_t i=0;i<ds.size()&&i<6;i++) info+=" "+to_string(ds[i]); Lout=L2; return 0;}
            L=L2; done=true; }
          if(c>40){info="no phase R after 40 sweeps"; return 2;} } } }
  }
  info="no S event"; return 2;
}
string nextP(const string&L){ // P = everything before the first run of >=5 blocks
  string B="111111111010", B5; for(int i=0;i<5;i++)B5+=B;
  size_t a=L.find('1'); if(a==string::npos) return ""; size_t p=L.find(B5,a); if(p==string::npos) return ""; return L.substr(a,p-a);
}
// ---- checkpoint ----
struct State{ int level; string P; u128 jumps; vector<string> hist; string status; };
string ckdir(){ const char*c=getenv("LR_CKPT"); return c?c:"."; }
void save(const State&S){
  string f=ckdir()+"/state.txt", tmp=f+".tmp";
  FILE*o=fopen(tmp.c_str(),"w"); fprintf(o,"status %s\nlevel %d\njumps %s\nP %s\n",S.status.c_str(),S.level,u2s(S.jumps).c_str(),S.P.c_str());
  for(auto&h:S.hist) fprintf(o,"hist %s\n",h.c_str()); fflush(o); fsync(fileno(o)); fclose(o); rename(tmp.c_str(),f.c_str());
  string pf=ckdir()+"/PROGRESS", pt=pf+".tmp"; o=fopen(pt.c_str(),"w");
  size_t h=std::hash<string>()(S.P);
  fprintf(o,"%s level %d jumps %s Plen %zu Phash %016zx memo-clears %lld\n",S.status.c_str(),S.level,u2s(S.jumps).c_str(),S.P.size(),h,clears); fclose(o); rename(pt.c_str(),pf.c_str());
}
bool load(State&S){
  ifstream in(ckdir()+"/state.txt"); if(!in) return false; string k,v; S.hist.clear();
  while(in>>k){ getline(in,v); if(!v.empty()&&v[0]==' ')v=v.substr(1);
    if(k=="status")S.status=v; else if(k=="level")S.level=stoi(v); else if(k=="jumps")S.jumps=s2u(v); else if(k=="P")S.P=v; else if(k=="hist")S.hist.push_back(v);} return true; }
int main(int argc,char**argv){
  const char*M="1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC";
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*g=M+7*s+3*r; if(g[0]=='-'){NS[s][r]=-1;continue;} W[s][r]=g[0]-'0';D[s][r]=g[1]=='R'?1:-1;NS[s][r]=g[2]-'A';}
  if(getenv("MEMCAP")) memocap=(size_t)atoll(getenv("MEMCAP"));
  double hard=getenv("LR_DEADLINE")? atof(getenv("LR_DEADLINE"))-120 : 1e18;
  int maxlevel= getenv("MAXLEVEL")? atoi(getenv("MAXLEVEL")) : 1000;
  State S;
  if(!load(S)){ ifstream in(argv[1]); in>>S.P; S.level=atoi(argv[2]); S.jumps=0; S.status="running"; save(S); }
  if(S.status!="running"){ printf("finished: %s\n",S.status.c_str()); return 0; }
  while(S.level<maxlevel){
    timeup=false; deadline=min(hard, now()+300);
    int levels=1; while((L0<<(levels-1)) < (int)S.P.size()+64) levels++;
    int top=L0<<(levels-1);
    string x=string(top-S.P.size(),'0')+S.P;
    Res r=G(levels-1,x);
    S.jumps+=r.c; size_t p=r.x.find('1'); S.P= p==string::npos? "": r.x.substr(p);
    if(r.st==TIMEOUT || r.st==EXIT){ save(S); if(now()>hard){ for(;;) sleep(60); } continue; }  /* past the deadline: checkpoint saved, wait for the wrapper */   // EXIT: the window grows on the next round
    if(r.st==HALT){ S.status="HALT"; S.hist.push_back("level "+to_string(S.level)+": HALT inside a jump after "+u2s(S.jumps)+" jumps"); save(S); printf("HALT\n"); return 0; }
    // SPECIAL: S event, computed twice with different block counts, counters and walls
    string B="111111111010", Q="1111101010", L1,L2,i1,i2; string bb; for(int i=0;i<20;i++)bb+=B; string bb2=bb; for(int i=0;i<10;i++)bb2+=B;
    int a=sevent(S.P+bb+Q,9,4,100000,L1,i1);
    int b=sevent(S.P+bb2+Q,13,10,100000,L2,i2);
    string h="level "+to_string(S.level)+": special jump after "+u2s(S.jumps)+" jumps, P length "+to_string(S.P.size())+"; "+i1;
    if(a==1){ S.status="HALT"; S.hist.push_back(h+" (S event halts)"); save(S); printf("HALT at S\n"); return 0; }
    string P1=nextP(L1), P2=nextP(L2);
    if(a!=0||b!=0||P1.empty()||P1!=P2){ S.status="ANOMALY"; S.hist.push_back(h+" | second check: "+i2+" | next P differs or missing"); save(S); printf("anomaly\n"); return 0; }
    S.hist.push_back(h+"; next P length "+to_string(P1.size()));
    {string f=ckdir()+"/P"+to_string(S.level+1)+".txt", t=f+".tmp"; FILE*o=fopen(t.c_str(),"w"); fprintf(o,"%s\n",P1.c_str()); fclose(o); rename(t.c_str(),f.c_str());}
    S.level++; S.P=P1; S.jumps=0;
    for(auto&m:memo) unordered_map<string,Res>().swap(m); memobytes=0;
    save(S);
    fprintf(stderr,"%s\n",S.hist.back().c_str());
  }
  S.status="MAXLEVEL"; save(S); return 0;
}
