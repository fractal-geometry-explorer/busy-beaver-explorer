// One left-end visit to a row of whole units, for all rows at once, of any length and with any middles.
// Each gap is one that two colliding units leave (function least; the table of closepairs.cpp); outside the row the tape alternates.
// The head comes from the left once, in either phase.
//
// Method.  Look at one boundary between two cells.  Its history is the list of states in which the head has crossed it so far, right
// and left in turn.  What the part on the left sends next depends only on the history, and so does the answer of the part on the right.
// So a boundary needs, for each kind of cell on its two sides, the pairs (history, next state) that some row makes possible.
// The program computes the least such sets that agree at every cell.  The rows are the words of a finite automaton (function next),
// so there are finitely many kinds of cells.  A history that would get longer than LIMIT crossings is dropped and counted.
// Exact up to that: a left part and a right part that fit the same history can be put together, so each result belongs to a real row.
//
// usage: onevisit LIMIT [KIND BEFORE GAP AFTER]   build: g++ -O3 -std=c++17 -o onevisit onevisit.cpp
//        onevisit check N                         compares the rows of the automaton with a direct list, up to N cells
//   GAPS=file in the environment: smallest gaps from a file instead (realunits.py --gaps), gaps then exact up to 15 cells
//   with KIND: one lone piece stands somewhere in the row: KIND 0 = 00, 1 = 11, 3 = 0000; BEFORE = unit in front of it: 0 = 11100, 1 = other
//   units ending in 100, 2 = units ending in 0000; GAP = cells in front of it, 8 to 11 mean that and 4k more;
//   AFTER = cells behind it, the same way; -1 any, 99 nothing follows
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static const int W[6][2]={{1,0},{1,0},{0,0},{1,0},{1,-1},{0,1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}}, S[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static const int PS[4]={0,0,1,3}, PB[4]={1,0,1,0};
// smallest gap between whole units a, b (kind 2 or 4 = zeros at the end, middle), for a gap of r mod 4; -1: does not occur
static int least(int a,int am,int b,int bm,int r){
  if(a==2){ if(bm==0) return r?2:am==0?-1:b==2?4:0; if(bm==2) return r?(b==2?2:-1):am==0?4:0; return r?-1:0; }
  if(bm==0) return r?6:b==2?4:0; if(bm==2&&b==2) return r?2:4; return r?2:-1; }
// A kind of cell.  k: OUTL outside on the left, ONE one of the three ones, MID middle, ZERO zeros at the end, GAP, PIECE the lone piece, OUTR behind the row.
// b: its bit.  ONE, MID, ZERO: x = set of units still possible (bit 3*(four zeros)+min(middle/2,2)), y = place.
// GAP: x = unit before (0, 1, 2 as BEFORE; 3: the lone piece), y = cells since then, 8..11 mod 4.
enum { GAP, ONE, MID, ZERO, OUTR, OUTL, PIECE };
struct Cell{ int k,x,y,b; bool past; bool operator<(const Cell&o)const{ return tie(k,x,y,b,past)<tie(o.k,o.x,o.y,o.b,o.past); } };
static int CAP=8, TB[36]; static bool FILE_; static int KIND=-1,BEFORE,PGAP,AFTER;
static int follow(int a,int g){ if(a==3) return AFTER<0||AFTER==g?63:0; if(g&1) return 0; int r=0; for(int u=0;u<6;u++){ int z=FILE_?TB[a*12+u*2+g%4/2]:least(a==2?4:2,a==0?0:2,u/3?4:2,u%3*2,g%4); if(z>=0&&g>=z) r|=1<<u; } return r; }
static vector<Cell> next(const Cell&c){ vector<Cell> r; auto put=[&](int k,int x,int y,int b,bool past){ r.push_back({k,x,y,b,past}); };
  auto open=[&](int a,int g){                                       // after a unit or piece of kind a and g cells: a unit, the piece, the end, or one more cell
    if(!c.b) if(int m=follow(a,g)) put(ONE,m,0,1,c.past);
    if(KIND>=0&&!c.past&&a==BEFORE&&g==PGAP&&c.b!=(KIND==1)) put(PIECE,KIND,0,KIND==1,true);
    if(g) put(OUTR,0,0,1-c.b,false); put(GAP,a,g>=CAP+3?CAP+(g+1)%4:g+1,1-c.b,c.past); };
  const int none=1|8, two=7, mid2=2|16, more=4|32;
  switch(c.k){
    case OUTL: put(OUTL,0,0,1-c.b,false); if(!c.b) put(ONE,63,0,1,false); break;
    case OUTR: put(OUTR,0,0,1-c.b,false); break;
    case ONE: if(c.y<2) put(ONE,c.x,c.y+1,1,c.past); else { if(c.x&none) put(ZERO,c.x&none,0,0,c.past); if(c.x&~none) put(MID,c.x&~none,1,0,c.past); } break;
    case MID: if(c.y&1) put(MID,c.x,c.y+1,1,c.past); else { int m=c.x&(c.y==2?mid2:more); if(m) put(ZERO,m,0,0,c.past); if(c.x&more) put(MID,c.x&more,c.y>=6?5:c.y+1,0,c.past); } break;
    case ZERO: if(c.y==0) put(ZERO,c.x,1,0,c.past); else if(c.y==1){ if(c.x&~two) put(ZERO,c.x&~two,2,0,c.past); if(c.x&two) open(c.x&1?0:1,0); } else if(c.y==2) put(ZERO,c.x,3,0,c.past); else open(2,0); break;
    case GAP: open(c.x,c.y); break;
    case PIECE: if(c.y<(c.x==3?3:1)) put(PIECE,c.x,c.y+1,c.b,true); else open(3,0); break; }
  return r; }
static int check(int N){ set<string> A,B; auto done=[](const Cell&c){ return (c.k==ZERO&&((c.y==1&&(c.x&7))||c.y==3)); };
  function<void(const Cell&,string&)> go=[&](const Cell&c,string&s){ s.push_back('0'+c.b); if((int)s.size()<=N){ if(done(c)) A.insert(s); for(auto&z:next(c)) if(z.k!=OUTR) go(z,s); } s.pop_back(); };
  string e; go({ONE,63,0,1,false},e);
  function<void(string,int,int)> list=[&](string s,int a,int am){ if((int)s.size()>N) return; if(a) B.insert(s); for(int u=2;u<=4;u+=2) for(int m=0;m<=N;m+=2) for(int g=0;g<=(a?N:0);g+=2){ if((int)s.size()+g+m+3+u>N) break; if(a){ int z=least(a,am,u,min(m,4),g%4); if(z<0||g<z) continue; }
        string t=s; for(int q=0;q<g;q++) t.push_back(t.back()=='0'?'1':'0'); t+="111"; for(int q=0;q<m;q++) t.push_back('0'+q%2); list(t+string(u,'0'),u,m); } };
  list("",0,0); printf("rows of at most %d cells: automaton %zu, direct list %zu, %s\n",N,A.size(),B.size(),A==B?"the same":"DIFFERENT"); return A!=B; }
struct Key{ int x,h; bool operator==(const Key&o)const{ return x==o.x&&h==o.h; } }; struct KeyH{ size_t operator()(const Key&k)const{ u64 z=((u64)k.x<<32|(unsigned)k.h)*0x9E3779B97F4A7C15ULL; return z^z>>32; } };
struct Wait{ int site,bs,hl,hr; bool operator==(const Wait&o)const{ return site==o.site&&bs==o.bs&&hl==o.hl&&hr==o.hr; } };   // bs = 2*bit + (head is on the right)
struct WaitH{ size_t operator()(const Wait&k)const{ u64 z=((u64)k.hl<<32|(unsigned)k.hr)*0x9E3779B97F4A7C15ULL; z^=z>>31; z=(z+k.site*8+k.bs)*0xBF58476D1CE4E5B9ULL; return z^z>>29; } };
int main(int c,char**v){ if(c<2) return 1; if(const char*n=getenv("GAPS")){ ifstream f(n); FILE_=true; CAP=16; for(int&x:TB){ if(!(f>>x)) return 1; if(x>=16) x=16+x%4; } }
  if(string(v[1])=="check") return check(c>2?atoi(v[2]):40); int LIMIT=atoi(v[1]); if(c>5){ KIND=atoi(v[2]); BEFORE=atoi(v[3]); PGAP=atoi(v[4]); AFTER=atoi(v[5]); }
  struct Hist{ int from,state,len; }; vector<Hist> H{{-1,-1,0}}; unordered_map<u64,int> HM; auto push=[&](int h,int s){ auto r=HM.emplace((u64)h*8+s,(int)H.size()); if(r.second) H.push_back({h,s,H[h].len+1}); return r.first->second; };
  map<Cell,int> id; vector<Cell> C; auto num=[&](const Cell&x){ auto r=id.emplace(x,(int)C.size()); if(r.second) C.push_back(x); return r.first->second; };
  num({OUTL,0,0,0,false}); vector<pair<int,int>> E; for(size_t i=0;i<C.size();i++) for(auto&z:next(Cell(C[i]))) { int y=num(z); E.push_back({(int)i,y}); }   // boundaries: kinds of the cells on both sides
  vector<vector<int>> out(C.size()); for(size_t e=0;e<E.size();e++) out[E[e].first].push_back(e); vector<pair<int,int>> site; for(size_t e=0;e<E.size();e++) for(int f:out[E[e].second]) site.push_back({(int)e,f});  // a cell with its two boundaries
  unordered_map<Key,int,KeyH> from[2]; unordered_map<Key,vector<int>,KeyH> asks[2];   // [0] what comes from the left at (boundary, history), [1] from the right; states as bits
  unordered_map<Wait,int,WaitH> seen; vector<Wait> Q; vector<pair<int,int>> todo; long halts=0,dropped=0; vector<Wait> bad;
  unordered_map<Wait,array<int,3>,WaitH> why;   // (boundary, state and side, history) -> the cell that sent it first and its histories
  auto wait=[&](const Wait&k){ if(!seen.emplace(k,(int)Q.size()).second) return; int n=Q.size(), r=k.bs&1; Q.push_back(k); Key q{r?site[k.site].second:site[k.site].first,r?k.hr:k.hl}; asks[r][q].push_back(n); auto it=from[r].find(q); if(it!=from[r].end()) for(int s=0;s<6;s++) if(it->second>>s&1) todo.push_back({n,s}); };
  auto send=[&](int r,int e,int h,int s,const Wait*k){ int&m=from[r][{e,h}]; if(m>>s&1) return; m|=1<<s; if(k) why[{e,s*2+r,h,0}]={k->site,k->hl,k->hr}; auto it=asks[r].find({e,h}); if(it!=asks[r].end()) for(int n:it->second) todo.push_back({n,s}); };
  for(size_t e=0;e<E.size();e++) if(C[E[e].first].k==OUTL&&C[E[e].second].k==OUTL) for(int j=0;j<4;j++) if(PB[j]==C[E[e].second].b) send(0,e,0,PS[j],0);
  for(size_t i=0;i<site.size();i++) wait({(int)i,C[E[site[i].first].second].b*2,0,0});
  while(todo.size()){ auto x=todo.back(); todo.pop_back(); Wait k=Q[x.first]; int s=x.second,b=k.bs>>1,e=site[k.site].first,f=site[k.site].second; (k.bs&1?k.hr:k.hl)=push(k.bs&1?k.hr:k.hl,s);
    if(S[s][b]<0){ if(!halts++) bad.push_back(k); continue; } int n=W[s][b],t=S[s][b]; bool r=D[s][b]>0; if(H[r?k.hr:k.hl].len>=LIMIT){ dropped++; continue; }
    if(r){ send(0,f,k.hr,t,&k); int h=push(k.hr,t); const Cell&y=C[E[f].second]; // behind the row a head in a phase of the trip goes right for ever and comes back over the same cells
      if(y.k==OUTR&&C[E[f].first].k==OUTR) for(int j=0;j<4;j++) if(PS[j]==t&&PB[j]==y.b) send(1,f,h,y.b?2:1,0);
      k.hr=h; } else { send(1,e,k.hl,t,&k); k.hl=push(k.hl,t); }
    k.bs=n*2+r; wait(k); }
  printf("kinds of cells %zu, boundaries %zu; no place crossed more than %d times: %zu states, HALTS %ld, histories cut at the limit %ld\n",C.size(),E.size(),LIMIT,Q.size(),halts,dropped); 
  if(bad.size()){ // put a row together: the last thing that came over a boundary names the next cell and what that cell had seen
    Wait k=bad[0]; string L,R; auto bit=[&](int i){ return char('0'+C[E[site[i].first].second].b); }; string mid(1,bit(k.site));
    for(int e=site[k.site].first,h=k.hl;;){ if(H[h].len%2==0) h=H[h].from; if(h<=0) break; auto it=why.find({e,H[h].state*2,H[h].from,0}); if(it==why.end()) break; if(C[E[e].first].k==OUTL) break; L+=bit(it->second[0]); h=it->second[1]; e=site[it->second[0]].first; }
    int f=site[k.site].second; for(int h=k.hr;;){ if(H[h].len%2==1) h=H[h].from; if(h<=0) break; auto it=why.find({f,H[h].state*2+1,H[h].from,0}); if(it==why.end()) break; R+=bit(it->second[0]); h=it->second[2]; f=site[it->second[0]].second; }
    // the head has not been further right: complete the unit it is in
    for(int c=E[f].first;C[c].k!=OUTR&&C[c].k!=GAP&&!(C[c].k==ZERO&&(C[c].y==3||(C[c].y==1&&(C[c].x&7))));){ auto z=next(Cell(C[c])); c=num(z[0]); if(C[c].k==OUTR) break; R+=char('0'+C[c].b); }
    reverse(L.begin(),L.end()); printf("a row that halts (a cell in brackets where it halts): %s(%s)%s\n",L.c_str(),mid.c_str(),R.c_str()); } }
