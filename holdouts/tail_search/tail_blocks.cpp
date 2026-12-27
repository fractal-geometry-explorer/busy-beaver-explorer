// As tail_search.cpp, but a window is the K nearest runs of equal cells on each side, with exact lengths up to RL
// (a longer run is "more than RL"). See README.md.
// g++ -O3 -march=native -std=c++17 -o tail_blocks tail_blocks.cpp ; ./tail_blocks MACHINE R|L 20000000 1
// tape = unknown | known word | P^n E. follow every entry of the head from the unknown part; loss = copies of P lost.
#include <bits/stdc++.h>
using namespace std; static size_t CAP=getenv("CAP")?atol(getenv("CAP")):300000; typedef uint64_t u; typedef unsigned char uc;
struct R{int w,d,s;}; static R T[6][2];
static vector<uc> tp; static long H; static int S; static long lo,hi;

// A side is K tokens, one byte each, nearest first: 2*len+colour, or 0/1 = endless run of 0/1. A partly read run counts
// with what is left of it. Closed set of windows; G[first K-1 of K runs in a row] = the runs seen after them.
static int K=2,RL=getenv("RL")?atoi(getenv("RL")):40;
static int SATL(){return RL+1;}
static u kmask(){return K==8?~0ull:(1ull<<(8*K))-1;}
struct W{u l,r; bool operator==(const W&o)const{return l==o.l&&r==o.r;}}; // l also holds cell and state from bit 56
struct HW{size_t operator()(const W&x)const{u h=(x.l*0x9E3779B97F4A7C15ull)^(x.r*0xC2B2AE3D27D4EB4Full); return h^(h>>29);}};
typedef unordered_map<u,vector<uc>> GM;
struct CPS{ unordered_set<W,HW> C; GM g[2]; unordered_map<u,vector<W>> wt[2]; vector<pair<W,bool>> st; size_t ng=0;
 void add(W x){ if(C.insert(x).second) st.push_back({x,true}); }
 void gram(int d,u w){ u pre=w&(kmask()>>8); uc b=w>>(8*(K-1)); auto&v=g[d][pre]; for(uc y:v) if(y==b) return; v.push_back(b); ng++; auto it=wt[d].find(pre); if(it!=wt[d].end()) for(auto&y:it->second) st.push_back({y,false}); }
 // what the head can find when it moves onto side d with window w: (cell, new window)
 void pop(int d,u w,const W*who,vector<pair<int,u>>&o){ o.clear(); int f=w&255,cc=f&1,len=f>>1; if(!len){o.push_back({cc,w});return;}
  if(len>RL){ o.push_back({cc,w}); o.push_back({cc,w-2}); return; } if(len>1){o.push_back({cc,w-2});return;}
  u rest=w>>8; if(K>1&&(rest>>(8*(K-2))&255)<2){ o.push_back({cc,rest|(rest>>(8*(K-2))&255)<<(8*(K-1))}); return; }
  if(who) wt[d][rest].push_back(*who); auto it=g[d].find(rest); if(it!=g[d].end()) for(uc x:it->second) if(K>1||(x&1)!=cc||x<2) o.push_back({cc,rest|(u)x<<(8*(K-1))}); }
 u push(int d,u w,int cc){ int f=w&255,len=f>>1; if((f&1)==cc){ return len==0||len>RL?w:w+2; } gram(d,w); return ((w<<8)|(2+cc))&kmask(); }
 int run(size_t cap){ vector<pair<int,u>> o; while(st.size()){ if(C.size()>cap) return 2; auto [x,first]=st.back(); st.pop_back(); const W*who=first?&x:nullptr; int cc=x.l>>56&1,s=x.l>>57; u l=x.l&kmask(),r=x.r; R t=T[s][cc]; if(t.s<0) return 0;
   if(t.d>0){ u nl=push(0,l,t.w); pop(1,r,who,o); for(auto&z:o) add({nl|(u)z.first<<56|(u)t.s<<57,z.second}); }
   else { u nr=push(1,r,t.w); pop(0,l,who,o); for(auto&z:o) add({z.second|(u)z.first<<56|(u)t.s<<57,nr}); } } return 1; }
};
// tokens of a half tape: z, then the uniform colour uni forever if uni>=0
static vector<uc> toks(const string&z,int uni){ vector<uc> o; size_t i=0; while(i<z.size()){ size_t j=i; while(j<z.size()&&z[j]==z[i]) j++; int c=z[i]-'0'; if(j==z.size()&&uni==c){ o.push_back(c); return o; } if(j==z.size()&&uni<0) break; o.push_back(2*min<long>(j-i,RL+1)+c); i=j; } if(uni>=0) o.push_back(uni); return o; }
static u win(const vector<uc>&t,size_t i){ u w=0; for(int k=0;k<K;k++) w|=(u)(i+k<t.size()?t[i+k]:t.back())<<(8*k); return w; }
struct Cl{ string w; int e; int loss; };
int main(int c,char**v){ string m=v[1]; bool mir=v[2][0]=='L'; long N=atol(v[3]); double sec=atof(v[4]); int only=c>5?atoi(v[5]):-1; int K0=c>6?atoi(v[6]):40, SL=c>7?atoi(v[7]):8;
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){ const char*x=m.c_str()+7*i+3*b; T[i][b]= x[0]=='-'?R{0,0,-1}:R{x[0]-'0',((x[1]=='R')^mir)?1:-1,x[2]-'A'}; }
 long Z=400000; tp.assign(2*Z,0); H=Z; lo=hi=H; S=0; 
 // run; snapshots of the tape right of the head when the head is far from the right end
 map<pair<string,string>,int> cnt; long nexts=N/40, n=0; vector<string> snaps; vector<string> lft; vector<pair<int,int>> sq;
 for(;n<N;n++){ R r=T[S][tp[H]]; if(r.s<0){printf("%s %s HALT\n",v[1],v[2]);return 0;} tp[H]=r.w; H+=r.d; S=r.s; if(H<lo)lo=H; if(H>hi)hi=H; if(lo<10||hi>2*Z-40) break;
  if(n>=nexts&&hi-H>(hi-lo)/3){ nexts=n+N/60; long e=hi; while(e>lo&&!tp[e]) e--; string s; for(long i=max(H+1,e-3000);i<=e;i++) s+=char('0'+tp[i]); snaps.push_back(s); string l; for(long i=H-1;i>=lo&&(long)l.size()<200000;i--) l+=char('0'+tp[i]); lft.push_back(l); sq.push_back({S,tp[H]}); } }
 // find period: P primitive, E shortest end, stretch >= 30 cells and >= 6 copies, in most snapshots
 int bestc=0; string P,E; for(auto&s:snaps){ int L=s.size(); for(int ee=0;ee<=12;ee++) { bool f=false; for(int p=1;p<=24&&!f;p++){ int j=L-ee-1-p; int k=0; while(j>=0&&s[j]==s[j+p]){j--;k++;} if(k+p>=40&&k>=6*p){ string PP=s.substr(L-ee-p,p),EE=s.substr(L-ee); int q=++cnt[{PP,EE}]; if(q>bestc){bestc=q;P=PP;E=EE;} f=true; } } if(f) break; } }
 if(bestc*3<(int)snaps.size()||bestc<3){ printf("%s %s no tail\n",v[1],v[2]); return 0; }
 const int TC=540; vector<string> Es={E}, Ps={P}; int p=P.size(); const int NT=c>8?atoi(v[8]):70;
 // choose the last snapshot with the tail
 int si=-1; for(int i=0;i<(int)snaps.size();i++){ auto&q=snaps[i]; long j=(long)q.size()-(long)E.size(); if(j<0||q.compare(j,E.size(),E)) continue; int k=0; while(j>=p&&!q.compare(j-p,p,P)){j-=p;k++;} if(k>=6) si=i; }
 if(si<0){printf("%s %s no tail\n",v[1],v[2]);return 0;}
 string rt=snaps[si].substr(0,snaps[si].size()-E.size()); for(int i=0;i<60;i++) rt+=P; string lt=lft[si];
 CPS*G=nullptr; string cw; auto t00=chrono::steady_clock::now(); auto tot=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t00).count();};
 const int KM=getenv("KM")?atoi(getenv("KM")):6; for(int n=1;n<=KM;n++){ if(tot()>12*sec){cw+="total";break;} K=n; CPS*g=new CPS; G=g;
   auto uni=[&](const string&P){return P=="1"?1:P=="0"?0:-1;};
   auto lk=toks(lt,0),rk=toks(rt,uni(P)); auto put=[&](int d,const vector<uc>&t,int per){ long m=(long)t.size()-(per<0?K:1); for(long i=1;i<=m;i++) g->gram(d,win(t,i)); };
   put(0,lk,0); put(1,rk,uni(P)); g->add({win(lk,0)|(u)sq[si].second<<56|(u)sq[si].first<<57,win(rk,0)}); int q=g->run(CAP); 
   int round=0; bool done=false; string last;
   while(q==1){ round++; size_t c0=g->C.size(),l0=g->ng;
     unordered_map<W,vector<u>,HW> RC; for(auto&x:g->C) RC[{x.l>>56,x.r}].push_back(x.l&kmask()); Es.assign(1,E); Ps.assign(1,P); bool fail=false;
     if(getenv("SHOW")){ int mx[2]={0,0}; for(auto&x:g->C) for(int d=0;d<2;d++) for(int k=0;k<K;k++) mx[d]=max<int>(mx[d],((d?x.r:x.l)>>(8*k)&255)>>1); fprintf(stderr,"K=%d round %d configs %zu grams %zu longest run left %d right %d (limit %d) t=%.1f\n",K,round,g->C.size(),g->ng,mx[0],mx[1],RL,tot()); }
     auto t0=chrono::steady_clock::now(); auto tm=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  unordered_map<string,int> tab; // reversed word + end id + state-less -> max loss
  vector<Cl> st; Cl r{"",0,0}; st.push_back(r); tab["0|"]=0; long left_=0; bool bad=false; long fol=0,cov=0,halts=0,lng=0,big=0; int deep=0; size_t ml=0; string why="CLOSED"; string hw;
  vector<uc> t(1<<16); 
  while(st.size()){ if(bad) break; if((fol&63)==0&&(tm()>sec)){why="time";break;} // highest loss first is approximated by a stack
   Cl x=st.back(); st.pop_back(); fol++;
   for(int s=0;s<6;s++){ long off=8; string tape=x.w; int nx=TC/(int)Ps[x.e].size(); for(int i=0;i<nx;i++) tape+=Ps[x.e]; tape+=Es[x.e]; long L=tape.size(); fill(t.begin(),t.begin()+off,0); for(long i=0;i<L;i++) t[off+i]=tape[i]-'0'; long top=off+L+2000; if(top+64>(long)t.size()) t.resize(top+4000); fill(t.begin()+off+L,t.begin()+top+64,0);
     // the state must be able to come from a right move
     bool can=false; for(int a=0;a<6;a++)for(int b=0;b<2;b++) if(T[a][b].s==s&&T[a][b].d>0) can=true; if(!can) continue; W ek{(u)(tape[0]-'0')|(u)s<<1,0}; { string z=tape.substr(1,tape.size()-1-Es[x.e].size()); ek.r=win(toks(z,uni(Ps[x.e])),0); } auto rit=RC.find(ek); if(rit==RC.end()) continue;
     long h=off; int q=s; long k=0; int res=0; long far=off; for(;k<400000;k++){ R r=T[q][t[h]]; if(r.s<0){res=1;break;} t[h]=r.w; h+=r.d; q=r.s; if(h<off){res=2;break;} if(h>far)far=h; if(h>=top-30){res=4;break;}  }
     if(res==3) continue; if(res==1){ halts++; if(hw.empty()) hw=string(1,'A'+s)+":"+x.w+"/"+to_string(x.loss); continue; } if(res!=2){lng++;continue;}
     long e=top; while(e>=off&&!t[e]) e--; string y; for(long i=off;i<=e;i++) y+=char('0'+t[i]);
     // decompose: best end form with most copies
     int bn=-1,be=0; string bw; int bl=-1; auto tryE=[&](const string&PP,const string&EE)->int{ int pp=PP.size(); if(y.size()<EE.size()||y.compare(y.size()-EE.size(),EE.size(),EE)) return -1; long j=y.size()-EE.size(); int n=0; while(j>=pp&&!y.compare(j-pp,pp,PP)){j-=pp;n++;} return n; };
     for(size_t i=0;i<Es.size();i++){ int n=tryE(Ps[i],Es[i]); if(n*(int)Ps[i].size()>bl){bn=n;bl=n*Ps[i].size();be=i;} }
     if(bl<200){ string bP; long bj=-1; int bk=0,L=y.size(); for(int ee=0;ee<=80&&ee<L&&bj<0;ee++) for(int pp=1;pp<=30;pp++){ int j=L-ee-1-pp,k=0; while(j>=0&&y[j]==y[j+pp]&&k<200){j--;k++;} if(k+pp>=200){ bj=ee; bP=y.substr(L-ee-pp,pp); break; } }
       if(bj<0||Es.size()>=40){ if(!big&&getenv("SHOW")) fprintf(stderr,"BIG %c x=%s e=%d y=%s\n",'A'+s,x.w.c_str(),x.e,y.c_str()); big++; continue; } Es.push_back(y.substr(L-bj)); Ps.push_back(bP); be=Es.size()-1; bn=tryE(bP,Es[be]); bl=bn*bP.size(); }
     const string&P=Ps[be]; const int p=P.size();
     { auto z=toks(y.substr(0,y.size()-Es[be].size()),uni(P)); if((long)z.size()<=K&&uni(P)<0){lng++;continue;} put(1,z,uni(P)); u nr=win(z,0); vector<pair<int,u>> o; for(u l:rit->second){ g->pop(0,l,nullptr,o); for(auto&w:o) g->add({w.second|(u)w.first<<56|(u)q<<57,nr}); } }
     int loss=x.loss+nx*(int)Ps[x.e].size()-bl; if(loss<0) loss=0; if(loss>deep) deep=loss; if(loss>300){ why="loss>300"; bad=true; }
     if(bad) break; bw=y.substr(0,y.size()-Es[be].size()-(size_t)bn*p); if(loss==0) { if(be==0) {cov++;continue;} }
     string rv(bw.rbegin(),bw.rend()); { string key=to_string(be)+"|"; bool cv=false; auto it=tab.find(key); if(it!=tab.end()&&it->second>=loss) cv=true; size_t want=K0+SL*(loss/2); if(rv.size()>want) rv.resize(want); for(size_t i=0;i<rv.size()&&!cv;i++){ key+=rv[i]; it=tab.find(key); if(it!=tab.end()&&it->second>=loss) cv=true; } if(cv){cov++;continue;} tab[key]=loss; }
     ml=max(ml,rv.size()); Cl z; z.w=string(rv.rbegin(),rv.rend()); z.e=be; z.loss=loss; st.push_back(z); if(tab.size()>6000000){why="mem";goto out;}
   } }
  out: last=why+" loss "+to_string(deep)+" claims "+to_string(tab.size())+" ends "+to_string(Es.size())+(hw.empty()?"":" haltword "+hw.substr(0,60)); if(why!="CLOSED"||halts||lng||big||left_){ if(why=="CLOSED") why="halts"+to_string(halts)+" long"+to_string(lng)+" big"+to_string(big)+" left"+to_string(left_); cw+=to_string(n)+":"+why+" "; break; }
     q=g->run(CAP); if(q!=1) break; if(g->ng==l0&&g->C.size()==c0){done=true;break;} }
   if(done){ printf("%s %s P=%s E=%s PROVED? K=%d configs %zu rounds %d %s NT=%d tot %.1f\n",v[1],v[2],P.c_str(),E.c_str(),n,g->C.size(),round,last.c_str(),NT,tot()); return 0; }
   if(q!=1) cw+=to_string(n)+(q?":big":":halt")+"r"+to_string(round)+" "; delete g; }
 printf("%s %s P=%s E=%s open %s\n",v[1],v[2],P.c_str(),E.c_str(),cw.c_str()); }
