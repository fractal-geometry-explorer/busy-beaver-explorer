/* Which strings stand left of the gaps of the old row, pattern by pattern?  (README, section "Most of the old row is one pattern".)

   g++ -O2 -o gaps gaps.cpp
   ./gaps first 12      the first pattern (a string K and two digits), for both parities of every gap, from an unknown string on: which strings occur and what each does
   ./gaps equal 60      K, then the same swept digit 0 to 60 times: A or B is a slow round (11 words for 2 digits, 27 for 4)
   ./gaps second 3      3 times the second pattern between pieces of the first one

   The crossings are run cell by cell with blocks of 40 or 41 words (short ones as they are); a string left of a gap is followed carry by carry as if the gap had no end.
   whole_row.cpp uses these functions for the whole old row.
   The first pattern gives the strings that lean/Pattern.lean proves. */
#include <bits/stdc++.h>
using namespace std; typedef string S;
// machine 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---
static const char*T="1RB1LA1RC1RE1RD0RD1LA1RC1RF0LE1RA---";
const S uL="110101",wL="11010101",pk="1000111110",pk1="0000111110",Z12="000000000000",cA="11111110000";
struct Tr{char w,d;int s;}; static Tr tr[6][2]; static bool tinit=[]{for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=T+q*6+b*3;tr[q][b]={p[0],p[1],p[2]-'A'};}return true;}();
// L: left cells, back = nearest.  R: right cells, back = head cell.
struct W{vector<char>L,R;int q;};
static bool startsR(const W&w,const S&p){if(w.R.size()<p.size())return false;for(size_t i=0;i<p.size();i++)if(w.R[w.R.size()-1-i]!=p[i])return false;return true;}
// run until exit: 'R' right exit, 'L' left exit (cell written and state changed, left cell missing), 'H' halt, 'F' fuel
static char run(W&w,long&f){while(true){if(w.R.empty())return 'R';if(f--<=0)return 'F';char c=w.R.back();Tr t=tr[w.q][c-'0'];if(w.q==5&&c=='1')return 'H';w.q=t.s;if(t.d=='R'){w.R.pop_back();w.L.push_back(t.w);}else{w.R.back()=t.w;if(w.L.empty())return 'L';w.R.push_back(w.L.back());w.L.pop_back();}}}
static W mk(const S&l,const S&r,int q){W w;w.L.assign(l.rbegin(),l.rend());w.R.assign(r.rbegin(),r.rend());w.q=q;return w;}
static S left(const W&w){return S(w.L.rbegin(),w.L.rend());}
static S right(const W&w){return S(w.R.rbegin(),w.R.rend());}
// closed window, carry must return right in D; "" + ok flag
static bool closed(const S&a,S&o){W w=mk(a,pk,4);long f=20000000;if(run(w,f)!='R'||w.q!=3)return false;o=left(w);return true;}
// as=[1]: one packet leaves behind after 1 word, then back with nothing
static bool one(const S&a,S&o){W w=mk(a+uL,pk,4);long f=20000000;if(run(w,f)!='L'||w.q!=4||!startsR(w,pk1))return false;w.R.resize(w.R.size()-pk1.size());w.q=3;f=20000000;if(run(w,f)!='R'||w.q!=3)return false;o=left(w);return true;}
static bool pre(const S&p,const S&s){return s.compare(0,p.size(),p)==0;}
static bool markOf(const S&a){static unordered_map<S,bool>M;auto it=M.find(a);if(it!=M.end())return it->second;bool r=false;S b,c,d,e;
 if(closed(a,b)&&pre(uL,b)){b=b.substr(6);if(closed(b,c)&&pre(uL+uL,c)){c=c.substr(12);if(closed(c,d)&&pre(uL,d)){d=d.substr(6);if(one(d,e)&&e==uL+uL+a)r=true;}}}
 if(M.size()>3000000)M.clear();return M[a]=r;}
static bool inkOk(const S&a){static unordered_map<S,bool>M;auto it=M.find(a);if(it!=M.end())return it->second;S e;bool r=one(a,e)&&e==uL+a;if(M.size()>3000000)M.clear();return M[a]=r;}
// one carry on r: depth reached (first left exit in full window = too deep), and the cuts i where the head leaves for the first time in E with pk1 at its right
struct Pr{int depth;bool ok;S out;vector<int>cuts;};
static Pr probe(const S&r){Pr p;W w=mk(r,pk,4);long f=100000000;size_t mn=w.L.size();size_t n=mn;p.ok=false;
 while(!w.R.empty()&&f-->0){char c=w.R.back();Tr t=tr[w.q][c-'0'];if(w.q==5&&c=='1')break;w.q=t.s;if(t.d=='R'){w.R.pop_back();w.L.push_back(t.w);}else{w.R.back()=t.w;
   // the head now moves left past the cut n - L.size()
   if(w.L.size()<=mn){int cut=n-w.L.size();if(w.L.size()<mn||cut==0||true){if(w.L.size()==mn&&(p.cuts.empty()||p.cuts.back()<cut)&&w.q==4&&startsR(w,pk1))p.cuts.push_back(cut);}}
   if(w.L.empty()){mn=0;p.depth=n+1;return p;}w.R.push_back(w.L.back());w.L.pop_back();if(w.L.size()<mn)mn=w.L.size();}}
 if(w.R.empty()&&w.q==3)p.ok=true;p.depth=n-mn;p.out=left(w);return p;}
static char peel(S&s,int*kk=0,S*what=0){size_t k=0;while(s.size()>=k*6+6&&s.compare(k*6,6,uL)==0)k++;if(!k)return 0;S r=s.substr(k*6);
 Pr p0=probe(r+uL);
 if(p0.ok&&pre(uL,p0.out)){S b=p0.out.substr(6);int d=p0.depth;// lengths of the mark: a -> b (one u less) -> c (two) -> d (one)
  // sizes: |uL|+|b| = |a|+0 (a carry keeps the number of cells left of the head, minus none, plus 10 cells of the packet)
  Pr p1=probe(b);if(p1.ok&&pre(uL+uL,p1.out)){S c=p1.out.substr(12);Pr p2=probe(c);if(p2.ok&&pre(uL,p2.out)){S e=p2.out.substr(6);Pr p3=probe(e);
   int o1=(int)b.size()-(int)r.size()-6,o2=(int)c.size()-(int)r.size()-6,o3=(int)e.size()-(int)r.size()-6;
   int lo=max(d,max(p1.depth-o1,p2.depth-o2));
   for(int x:p3.cuts){int i=x-o3-6;if(i<lo||i<0||i>(int)r.size())continue;if(i<(int)r.size()&&(i==0||r.compare(i,6,uL)))continue;S a=r.substr(0,i);if(markOf(a)){if(kk)*kk=k;if(what)*what=a;s=r.substr(i);return 'l';}}}}}
 for(int x:p0.cuts){int i=x-6;if(i<0)continue;if(i>(int)r.size())continue;if(i<(int)r.size()&&(i==0||r.compare(i,6,uL)))continue;S a=r.substr(0,i);if(inkOk(a)){if(kk)*kk=k;if(what)*what=a;s=r.substr(i);return 'i';}}
 return 0;}
struct Req{vector<int>as;int b;};
// one carry with words u behind.  s starts with uL.  'R' ok (s new), 'C' conversion (F), else failure
static char carry(S&s,S&F,Req&q){if(!pre(uL,s))return 'N';W w=mk(s.substr(6),pk,4);long f=20000000000;int k=0;q.as.clear();
 while(true){char c=run(w,f);if(c=='R'){if(w.q!=3)return 'X';s=left(w);q.b=k;return 'R';}if(c!='L')return c;
  if(w.q==4&&startsR(w,pk1)){w.R.resize(w.R.size()-pk1.size());w.q=3;q.as.push_back(k);k=0;if(startsR(w,Z12)){S r=right(w);F=r.substr(12);return 'C';}
   if(w.R.empty())return 'X'; continue;}
  if(++k>9)return 'K';for(int i=5;i>=0;i--)w.L.push_back(uL[i]);w.R.push_back(w.L.back());w.L.pop_back();}}
// after the conversion: the string right of the stock; "E.." if the head crosses
static S back(const S&F){W w=mk("",F,3);long f=200000000;int j=0;S cr;while(true){char c=run(w,f);if(c=='R')return w.q==3?left(w):"X";if(c!='L')return "X";if(cr.empty()&&w.q==0&&startsR(w,cA))cr="E"+right(w).substr(11);if(++j>40)return cr.empty()?"X":cr;for(int i=7;i>=0;i--)w.L.push_back(wL[i]);w.R.push_back(w.L.back());w.L.pop_back();}}
const S K4="11010101011111110101111111010111111101010101111111111111111111011111110101010111111111111101010101111111010111111101010101110101010101011111111101",K6="110101010111111101011111110101111111010101011111111111111111110111111101010101111111111111010101011111110101111111010101011101010101010111010101",I4="1101010101111111010111111101010101011101011111111111110111111111111111111101010101111111010111111101010101110101010101011111111101",I6="11010101011111110101111111010101010111010111111111111101111111111111111111010101011111110101111111010101011101010101010111010101",litP="110101110101111111110111010101010101111111110111111101111111110101010111111111011111110111010111111111010111111101111111011111111101110101011111110111010111111111010101011111111101010101",litR="11010111010111111111011101010101010111010111010111111111011101010101010111111111011111110111010111111111010101011101011111111101010101111111110111111101110101111111110101010111010111010111111111011111110111010111010111111111010101011111111101011111110111111101110101110101111111110111010101010101",bA="110101111111110101010111111111111101",bB="11010101011111110101111111111111110101010111111111111101";
// carries over a stock: quiet or crossing (up to 12 words), prints the pieces
static bool rnd(S&s,vector<pair<char,pair<int,S>>>&ev,long&words,int&cross){
 // quiet: supply words w
 int used=0;while(s.size()<6){s+=wL;used++;}if(!pre(uL,s))return false;W w=mk(s.substr(6),pk,4);long f=10000000000;
 while(true){char c=run(w,f);if(c=='R'){if(w.q!=3)return false;s=left(w);break;}if(c!='L')return false;
  if(w.q==0&&startsR(w,cA)&&used<=60){ // far
   S Y=right(w).substr(11);bool ok=false;
   for(int t=0;t<40&&!ok;t++){ // back over the stock: words Wr = w one cell on; supply lazily
     S wr="10101011";W b=mk("",Y,2);long g=10000000000;int k=0;cross++;while(true){char d=run(b,g);if(d=='R'){if(b.q!=3)return false;S l=left(b);if(l.empty()||l.back()!='1')return false;l.pop_back();s=l;ok=true;break;}if(d!='L')return false;
       if(b.q==0&&startsR(b,"1"+cA)){Y=right(b).substr(12);break;}
       if(++k>60)return false;for(int i=7;i>=0;i--)b.L.push_back(wr[i]);b.R.push_back(b.L.back());b.L.pop_back();}
     used+=k;}
   if(!ok)return false;break;}
  if(++used>100)return false;for(int i=7;i>=0;i--)w.L.push_back(wL[i]);w.R.push_back(w.L.back());w.L.pop_back();}
 // strip words w at the end
 int k;S a;char p;
 while(true){ // settle; the end is a word boundary
  p=peel(s,&k,&a);if(!p)break;ev.push_back({p,{k,a}});}
 int back=0;while(s.size()>=8&&s.compare(s.size()-8,8,wL)==0){s.resize(s.size()-8);back++;}
 words+=used-back;return true;}
#include <climits>
struct Item{bool lev;long k;S m;}; // m: marker at digit 3, or the inert string; nearest cell first
struct Seg{vector<Item>it;long rep;long v;}; // in reading order from the left
static S rv(S s){reverse(s.begin(),s.end());return s;}
static vector<Seg> segs;static size_t gs=0,gi=0;static long gr=0;
static bool eof=false;static long digits=0;static vector<long>KD(1,0);static bool GROW=false; // KD[i]: the words u in front of digit i
// GROW: blocks get longer with every digit, so that whole_row.cpp can tell them apart
static S passed(const S&m){static unordered_map<S,S>M;auto it=M.find(m);if(it!=M.end())return it->second;W w=mk(m+uL,pk,4);long f=100000;char c=run(w,f);S o;if(c=='L'&&w.q==4&&startsR(w,pk1))o=right(w).substr(10);else{fprintf(stderr,"not passed: %s\n",m.c_str());exit(1);}return M[m]=o;}
static S cellsOf(const Item&t){long n=t.lev?40+((t.k+1)&1)+(GROW?2*(digits%100):0):t.k;if(!t.lev&&n>41)n=40+(n&1);S o=passed(t.m);for(long i=1;i<n;i++)o+="111110";return o;}
static S pull(){if(gs>=segs.size()){eof=true;return "";}Seg&s=segs[gs];const Item&t=s.it[gi];if(t.lev){digits++;KD.push_back(t.k);}S o=cellsOf(t);if(++gi==s.it.size()){gi=0;if(++gr==s.rep){gr=0;gs++;}}return o;}
static S rv2(S s){reverse(s.begin(),s.end());return s;}
const S LEFT=[]{S a;for(int i=0;i<12;i++){a+="10101010101010";for(int j=0;j<20;j++)a+="101011";}for(int i=0;i<5;i++){a+=rv2("111111110111111101");for(int j=0;j<20;j++)a+="101011";}return a;}();
const int NB=40;
// the head stands behind the tail 1011111111 with d zeros and then R; returns 0 ok, else a letter
static size_t runAt(const S&L){static const S u10=[]{S a;for(int i=0;i<10;i++)a+=uL;return a;}();return L.find(u10);}
struct Hit{S L,L0;int len;long pos0;size_t t;};
static char cross_(int d,S&R,S&start,int&w,int&p,long&newdig){
 S t=LEFT;for(int i=0;i<NB;i++)t+="101011";size_t b0=t.size();t+="1011111111";t+=S(d,'0');t+=R;long pos=b0+10;int q=3;long n=0;p=0;bool in=false;map<long,Hit>hits;vector<S>tapes;size_t cut=LEFT.size()+60;
 while(n<400000000){
  if(pos>=(long)t.size()){S x=pull();if(x.empty())return 'Z';t+=x;}
  char c=t[pos];if(q==5&&c=='1')return 'H';Tr r=tr[q][c-'0'];t[pos]=r.w;pos+=r.d=='R'?1:-1;q=r.s;n++;if(pos<10)return 'L';
  bool now=pos<(long)cut;if(now&&!in)p++;in=now;
  if(q==3&&t[pos]=='0'&&pos>=(long)b0+14&&t.compare(pos-10,10,"1011111111")==0){
   S L=rv(t.substr(LEFT.size()-300,pos-10-LEFT.size()+300));if(pre(uL,L)){Hit h;h.L=L;h.len=0;h.pos0=pos;h.L0=L;h.t=0;auto it=hits.find(pos-4);
    if(it!=hits.end()){S x=it->second.L,F;Req q0;if(carry(x,F,q0)=='R'){size_t i=runAt(x),j=runAt(L);S y=L.substr(0,j);x=x.substr(0,i);if(x==y){h.len=it->second.len+1;h.pos0=it->second.pos0;h.L0=it->second.L0;h.t=it->second.t;}}}
    if(h.len==0){h.t=tapes.size();tapes.push_back(t.substr(pos));}
    if(h.len==2){R=tapes[h.t];while(R.find('1')==S::npos){S x=pull();if(x.empty())return 'Z';R+=x;}size_t i=runAt(h.L0);if(i==S::npos)return 'r';int k=0;while(h.L0.compare(i+6*k,6,uL)==0)k++;start=h.L0.substr(0,i);w=k-NB-20;return 0;}
    hits[pos]=h;}}
 }
 return 'T';}
// what stands left of the gap once it is long: the inert strings up to the first digit.  kind: 0 calm, A, B, ?
struct Fate{char kind;S P;int carries;S C;};
static Fate settle(S s){static unordered_map<S,Fate>M;auto it=M.find(s);if(it!=M.end())return it->second;S key=s;Fate f;f.kind='0';f.carries=0;bool done=false;auto add=[&](char c,int k,const S&a){if(done)return;if(c=='l'){done=true;return;}for(int i=0;i<k;i++)f.P+=uL;f.P+=a;};
 int k;S a;char c;S F;Req q;
 while(true){while((c=peel(s,&k,&a)))add(c,k,a);if(s.empty())break;if(f.carries++>20000){f.kind='t';break;}c=carry(s,F,q);if(c=='R')continue;if(c!='C'){f.kind=c;break;}
  // conversion
  s=back(F);if(s[0]=='E'){S Y=s.substr(1);bool ok=false;for(int t=0;t<40&&!ok;t++){W b=mk("",Y,2);long g=10000000000;int kk=0;while(true){char d=run(b,g);if(d=='R'){S l=left(b);if(b.q!=3||l.empty()||l.back()!='1'){t=9;break;}l.pop_back();s=l;ok=true;break;}if(d!='L'){t=9;break;}if(b.q==0&&startsR(b,"1"+cA)){Y=right(b).substr(12);break;}if(++kk>60){t=9;break;}for(int i=7;i>=0;i--)b.L.push_back("10101011"[i]);b.R.push_back(b.L.back());b.L.pop_back();}}if(!ok){f.kind='e';break;}while(s.size()>=8&&s.compare(s.size()-8,8,wL)==0)s.resize(s.size()-8);}
  if(s=="X"){f.kind='x';break;}
  f.C=s;f.kind='?';vector<pair<char,pair<int,S>>>ev;long wd=0;int cr=0;set<S>seen;
  while(true){size_t e0=ev.size();if(s==bA)f.kind='A';if(s==bB)f.kind='B';if((s==bA||s==bB)&&done)break;if(!seen.insert(s).second){if(f.kind=='?'){f.kind='S';S s0=s;ev.clear();wd=0;cr=0;int n=0;do{if(!rnd(s,ev,wd,cr))break;n++;}while(s!=s0&&n<5000);int lv=0;for(auto&e:ev)lv+=e.first=='l';printf("   rounds of %d packets: %ld words, %d new digits, %d packets cross the stock; string beside the stock %s\n",n,wd-cr,lv,cr,s0.c_str());}break;}if(!rnd(s,ev,wd,cr)){f.kind='r';break;}for(;e0<ev.size();e0++)add(ev[e0].first,ev[e0].second.first,ev[e0].second.second);if(seen.size()>3000){if(f.kind=='?'){int lv=0;for(auto&e:ev)lv+=e.first=='l';printf("   the first 3000 packets: %ld words, %d new digits, %d packets cross the stock\n",wd-cr,lv,cr);}break;}}
  break;}
 if(M.size()>200000)M.clear();return M[key]=f;}
static S sweep(){S t=S(60,'1')+"0111";long pos=t.size();int q=4;long n=0;t+=pull();while(n<30000000){if(pos>=(long)t.size()){S x=pull();if(x.empty())return "Z";t+=x;}Tr r=tr[q][t[pos]-'0'];t[pos]=r.w;pos+=r.d=='R'?1:-1;q=r.s;if(pos<10)break;n++;}size_t z=t.find('0',64);return t.substr(t.find('1',z));}

/* ---- what is asked ---- */
static const S lv="11111101010111111101",J="111111110111111101",K1="11111111010111111101010101",Lk="111111110101010111111111011101010111010101010101",J2="111111110111010101010101",Tk="1111111101010101111111110111111101",I0="1111111101010101",
 M17="1111110101010111111101110101010101011111111101010101111111110111111101",m4="11010101011111110101010101",m6="1101010101111111010111111101";
static Seg first(long rep){return {{{false,1,K1},{false,2,J},{false,1,Lk},{true,1,lv},{true,5,lv}},rep,0};}
static Seg second(long rep){return {{{false,1,K1},{false,2,J},{true,6,lv},{false,1,Tk},{true,3,lv},{false,2,J2},{false,1,Tk},{false,1,Tk},{true,3,lv},{false,2,J2},{true,17,M17},{false,1,I0}},rep,0};}
static const char*say(char k){return k=='0'?"no stock":k=='A'?"stock, 11 words for 2 digits":k=='B'?"stock, 27 words for 4 digits":k=='S'?"stock, other rounds (see the line above)":"not settled here";}
#ifndef NOMAIN
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);S w=c>1?v[1]:"";int n=c>2?atoi(v[2]):0;
 if(w=="equal"){S x[2]={settle(m4).P,settle(m6).P};for(int k=0;k<2;k++)for(int a=0;a<2;a++){printf("K%d, then x%d 0 to %d times: ",k?6:4,a?6:4,n);S P=litP;for(int i=0;i<=n;i++){putchar(settle((k?K6:K4)+P).kind);P=x[a]+P;}puts("");}return 0;}
 if(w=="first"){ // both parities of every gap, any string at the start
  struct St{size_t gs,gi;long gr;S R;};segs={first(1000000)};S R=sweep();vector<St>cur={{gs,gi,gr,"@"+R}};set<S>Ps={""};
  for(int z=0;z<n;z++){map<S,St>nx;set<S>st,P2;map<char,int>k;for(auto&a:cur){vector<int>ds={4,6};S R0=a.R.substr(1);if(a.R[0]!='@')R0=a.R.substr(a.R.find('1'));
    for(int d:ds){gs=a.gs;gi=a.gi;gr=a.gr;S r=R0,s;int w,p;long nd;if(cross_(d,r,s,w,p,nd)){puts("crossing not settled");continue;}st.insert(s);size_t e=r.find('1');nx[to_string(gi)+r.substr(e,2000)]={gs,gi,gr,r};}}
   set<S>all;for(auto&s:st)for(auto&P:Ps)all.insert(s+P);for(auto&s:all){Fate f=settle(s);k[f.kind]++;P2.insert(f.P);}
   printf("gap %d: %zu strings:",z,all.size());for(auto&x:k)printf(" %d %s;",x.second,say(x.first));printf(" %zu strings are left at its end%s\n",P2.size(),P2.size()==1&&*P2.begin()==litP?" (litP)":"");Ps=P2;cur.clear();for(auto&x:nx)cur.push_back(x.second);}
  return 0;}
 if(w=="second"){segs={first(3),second(n),first(20)};S R=sweep(),P=litP;for(int z=0;z<14;z++){size_t e=R.find('1');R=R.substr(e);int d=z?4+e%4:4;S st;int w,p;long nd;if(cross_(d,R,st,w,p,nd)){puts("crossing not settled");break;}Fate f=settle(st+P);P=f.P;printf("gap %d (row read up to part %zu of 3): string of %zu cells, %s\n",z,min<size_t>(gs+1,3),(st+P).size(),say(f.kind));}return 0;}
 puts("usage: gaps first N | equal N | second N");}
#endif
