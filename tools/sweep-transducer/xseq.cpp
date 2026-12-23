// Sweep transducer learner: split run into sweeps (hysteresis H), record crossing
// sequences per boundary inside each sweep, emit transducer transitions.
#include <bits/stdc++.h>
using namespace std;
int NS; int W[8][2],MV[8][2],NX[8][2];
void parse(const string&s){int st=0,i=0;NS=0;
 for(size_t p=0;p<s.size();){ if(s[p]=='_'){p++;continue;}
  for(int r=0;r<2;r++){ string t=s.substr(p,3);p+=3;
   if(t[2]=='-'){W[st][r]=1;MV[st][r]=1;NX[st][r]=-1;}else{W[st][r]=t[0]-'0';MV[st][r]=t[1]=='R'?1:-1;NX[st][r]=t[2]-'A';}}
  st++;} NS=st;}
int main(int argc,char**argv){
 string tm=argv[1]; long long N=atoll(argv[2]); int H=atoi(argv[3]); long long minlen=argc>4?atoll(argv[4]):20;
 parse(tm);
 const int SZ=1<<24; vector<unsigned char> tape(SZ,0); long long pos=SZ/2; int st=0;
 // window state
 int dir=1; long long ext=pos, exttime=0;
 // per-step log of crossings in current window: (boundary, state after crossing, direction)
 struct Ev{long long t; long long b; char s; signed char d; unsigned char rd; long long cell;};
 vector<Ev> ev; ev.reserve(1<<20);
 vector<pair<long long,unsigned char>> firstread; // per step: cell read
 // we keep log of (cell, readsym) per step to get first-read in window
 vector<long long> cellv; vector<unsigned char> readv, wrv; cellv.reserve(1<<20); readv.reserve(1<<20);
 long long wstart=0; // index into logs for window start
 map<string,int> sid; vector<string> sname;
 int TK=getenv("TURNK")?atoi(getenv("TURNK")):0; int BK=getenv("BACK")?1:0; static map<string,pair<long long,long long>> TS[2][33];
 auto id=[&](const string&s){auto it=sid.find(s);if(it!=sid.end())return it->second;int k=sname.size();sid[s]=k;sname.push_back(s);return k;};
 // transitions per direction: key (lseq,in) -> map (out,rseq)->count
 map<tuple<int,int,int>, map<pair<int,int>,long long>> T, B;
 long long nsweep[2]={0,0}, ncells[2]={0,0};
 // turn tiles: (direction of the arriving sweep, its crossing sequence beside the turning cell, symbol before) -> (symbol after, crossing sequence of the leaving sweep)
 map<tuple<int,int,int>, map<pair<int,int>,long long>> CAP; bool prevOK=false; int prevSeq=0; long long prevCell=0;
 map<tuple<int,int,int>,long long> startc, endc; // (dir, start seq at first boundary)
 long long t=0; bool halted=false;

 // log arrays with absolute step index; window boundaries in step index
 long long logbase=0; // step index of cellv[0]
 long long winT0=0;
 auto process=[&](long long T0,long long T1,long long lo,long long hi,int d){
   // steps T0..T1-1 ; positions in [lo,hi]
   if(hi-lo<minlen){ prevOK=false; return; }
   unordered_map<long long,string> seq; unordered_map<long long,int> firstin, lastw; 
   for(long long k=T0;k<T1;k++){ long long c=cellv[k-logbase]; unsigned char r=readv[k-logbase];
     if(!firstin.count(c)) firstin[c]=r; lastw[c]=wrv[k-logbase]; }
   { size_t j0=lower_bound(ev.begin(),ev.end(),T0,[](const Ev&e,long long v){return e.t<v;})-ev.begin();
     for(size_t j=j0;j<ev.size()&&ev[j].t<T1;j++) seq[ev[j].b]+=ev[j].s; }
   // boundary b = between cell b-1 and b
   nsweep[d>0?0:1]++;
   if(TK){ auto inp=[&](long long c)->char{ return '0'+(firstin.count(c)?firstin[c]:tape[c]); };
     if(d>0){ for(long long c=lo+1;c<=hi;c++){ auto it=seq.find(c); if(it==seq.end()||it->second.empty()) continue; char q=it->second[0];
         string w,b; for(int j=0;j<TK;j++){ w+=inp(c+j); b+=inp(c-1-j);} 
         for(int k: {2,4,8,16,24,32}){ if(k>TK) break; auto &v=TS[0][k][string(1,q)+(BK?b.substr(0,k):string())+"|"+w.substr(0,k)]; (c==hi?v.second:v.first)++; } } }
     else { for(long long c=hi-1;c>=lo;c--){ auto it=seq.find(c+1); if(it==seq.end()||it->second.empty()) continue; char q=it->second[0];
         string w,b; for(int j=0;j<TK;j++){ w+=inp(c-j); b+=inp(c+1+j);}
         for(int k: {2,4,8,16,24,32}){ if(k>TK) break; auto &v=TS[1][k][string(1,q)+(BK?b.substr(0,k):string())+"|"+w.substr(0,k)]; (c==lo?v.second:v.first)++; } } } }
   static long long pk=getenv("PATHS")?atoll(getenv("PATHS")):0; static FILE*pf=pk?fopen("paths.txt","w"):nullptr;
   bool dump = pf && ((nsweep[0]+nsweep[1])%pk==0);
   if(dump){ fprintf(pf,"%c %lld %lld %lld",d>0?'R':'L',T0,lo,hi);
     if(d>0){ for(long long c=lo+1;c<hi;c++){ int in=firstin.count(c)?firstin[c]:tape[c]; int out=lastw.count(c)?lastw[c]:in; fprintf(pf," %d:%d%d",id(seq[c]),in,out);} fprintf(pf," E%d:%d",id(seq[hi]),firstin.count(hi)?firstin[hi]:tape[hi]); }
     else { for(long long c=hi-1;c>lo;c--){ int in=firstin.count(c)?firstin[c]:tape[c]; int out=lastw.count(c)?lastw[c]:in; fprintf(pf," %d:%d%d",id(seq[c+1]),in,out);} fprintf(pf," E%d:%d",id(seq[lo+1]),firstin.count(lo)?firstin[lo]:tape[lo]); }
     fprintf(pf,"\n"); }
   { long long tc = d>0? lo: hi, tb = d>0? lo+1: hi;   // this sweep starts on the cell where the one before turned
     if(prevOK && prevCell==tc && firstin.count(tc) && seq.count(tb)) CAP[{d>0?1:0, prevSeq, firstin[tc]}][{lastw[tc], id(seq[tb])}]++;
     long long eb = d>0? hi: lo+1; prevOK = seq.count(eb)>0; if(prevOK){ prevSeq=id(seq[eb]); prevCell = d>0? hi: lo; } }
   if(d>0){ for(long long c=lo+1;c<hi;c++){ int L=id(seq[c]), R=id(seq[c+1]); int in=firstin.count(c)?firstin[c]:tape[c]; int out=lastw.count(c)?lastw[c]:in;
       T[{0,L,in}][{out,R}]++; B[{0,R,in}][{out,L}]++; ncells[0]++; }
     startc[{0,id(seq[lo+1]),0}]++;
   } else { for(long long c=hi-1;c>lo;c--){ int L=id(seq[c+1]), R=id(seq[c]); int in=firstin.count(c)?firstin[c]:tape[c]; int out=lastw.count(c)?lastw[c]:in;
       T[{1,L,in}][{out,R}]++; B[{1,R,in}][{out,L}]++; ncells[1]++; }
     startc[{1,id(seq[hi]),0}]++;}
 };
 long long lastturnT=0, lastturnPos=pos;
 for(t=0;t<N;t++){
   int r=tape[pos]; if(NX[st][r]<0){halted=true;break;}
   cellv.push_back(pos); readv.push_back(r); wrv.push_back(W[st][r]);
   tape[pos]=W[st][r]; long long np=pos+MV[st][r]; int ns=NX[st][r];
   long long b = MV[st][r]>0? pos+1: pos; // boundary index between b-1 and b
   ev.push_back({t,b,(char)('A'+ns),(signed char)MV[st][r],0,0});
   pos=np; st=ns;
   if(pos<2||pos>SZ-3){fprintf(stderr,"tape overflow\n");break;}
   if(dir>0){ if(pos>ext){ext=pos;exttime=t+1;} else if(pos<ext-H){ process(lastturnT,exttime,lastturnPos,ext,1); lastturnT=exttime; lastturnPos=ext; dir=-1; ext=pos; exttime=t+1;} }
   else { if(pos<ext){ext=pos;exttime=t+1;} else if(pos>ext+H){ process(lastturnT,exttime,ext,lastturnPos,-1); lastturnT=exttime; lastturnPos=ext; dir=1; ext=pos; exttime=t+1;} }
   // trim logs older than lastturnT
   if(cellv.size()>(1u<<22) ){ long long cut=lastturnT; if(cut>logbase){ size_t k=cut-logbase; cellv.erase(cellv.begin(),cellv.begin()+k); readv.erase(readv.begin(),readv.begin()+k); wrv.erase(wrv.begin(),wrv.begin()+k); logbase=cut;
        size_t j=0; while(j<ev.size()&&ev[j].t<cut) j++; ev.erase(ev.begin(),ev.begin()+j);} }
   // also trim ev periodically
 }
 // Note: process() uses tape at time of call == tape at exttime only approx: we call at detection time (some steps later, < H moves). Output symbols near the far end may be overwritten; mark caveat.
 printf("steps %lld halted %d sweepsR %lld sweepsL %lld cellsR %lld cellsL %lld seqs %zu\n",t,halted,nsweep[0],nsweep[1],ncells[0],ncells[1],sname.size());
 // determinism
 int nondetR=0,nondetL=0; set<int> usedR,usedL;
 for(auto&kv:T){ int d=get<0>(kv.first); if(kv.second.size()>1){ (d?nondetL:nondetR)++; }
   (d?usedL:usedR).insert(get<1>(kv.first)); for(auto&o:kv.second) (d?usedL:usedR).insert(o.first.second);}
 int nr=0,nl=0; for(auto&kv:T) (get<0>(kv.first)?nl:nr)++;
 printf("keysR %d keysL %d statesR %zu statesL %zu nondetR %d nondetL %d\n",nr,nl,usedR.size(),usedL.size(),nondetR,nondetL);
 {int a=0,b=0; for(auto&kv:B) if(kv.second.size()>1) (get<0>(kv.first)?b:a)++; printf("backward nondetR %d nondetL %d\n",a,b);}
 if(TK){ for(int d=0;d<2;d++) for(int k: {2,4,8,16,24,32}){ if(k>TK) break; long long amb=0,ambturn=0,turns=0; int nk=0; for(auto&kv:TS[d][k]){ turns+=kv.second.second; if(kv.second.first&&kv.second.second){nk++;amb+=kv.second.first; ambturn+=kv.second.second;} }
     printf("TK %c %d conflicts %d turns_in_conflict %lld of %lld\n", d?'L':'R', k, nk, ambturn, turns); }
   if(getenv("TURNSHOW")){ int k=atoi(getenv("TURNSHOW")); for(int d=0;d<2;d++) for(auto&kv:TS[d][k]) if(kv.second.second) printf("TW %c %s cont %lld turn %lld\n", d?'L':'R', kv.first.c_str(), kv.second.first, kv.second.second);} }
 if(getenv("DUMP")){ for(size_t k=0;k<sname.size();k++) printf("S %zu %s\n",k,sname[k].c_str()); for(auto&kv:CAP){ auto [d,L,in]=kv.first; for(auto&o:kv.second) printf("C %c %s %d -> %d %s  x%lld\n", d?'L':'R', sname[L].c_str(), in, o.first.first, sname[o.first.second].c_str(), o.second);} for(auto&kv:T){ auto [d,L,in]=kv.first; for(auto&o:kv.second) printf("T %c %s %d -> %d %s  x%lld\n", d?'L':'R', sname[L].c_str(), in, o.first.first, sname[o.first.second].c_str(), o.second);} }
}
