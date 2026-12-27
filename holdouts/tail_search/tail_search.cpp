// Search for a proof that a regular stretch P^n E at one end of the tape never runs out. See README.md.
// g++ -O3 -march=native -std=c++17 -o tail_search tail_search.cpp ; ./tail_search MACHINE R|L 20000000 1
// tape = unknown | known word | P^n E. follow every entry of the head from the unknown part; loss = copies of P lost.
#include <bits/stdc++.h>
using namespace std; static size_t CAP=getenv("CAP")?atol(getenv("CAP")):300000; typedef uint64_t u; typedef unsigned char uc;
struct R{int w,d,s;}; static R T[6][2];
static vector<uc> tp; static long H; static int S; static long lo,hi;

// n-gram closed position set, right tape = word then P forever. returns 1 closed no halt, 0 halt reachable, 2 too big
struct CPS{ int n; unordered_set<u> C; unordered_map<u,uc> Lm,Rm; unordered_map<u,vector<u>> Lw,Rw; vector<u> st; bool halt=false; vector<uc> ctx[1];
 u M(){return (1ull<<n)-1;}
 // l: bit0 nearest; r: bit0 nearest ; code = l | r<<n | c<<2n | s<<(2n+1)
 void add(u x){ if(C.insert(x).second) st.push_back(x); }
 void addL(u g){ u pre=g&(M()>>1); uc b=1<<(g>>(n-1)&1); uc&m=Lm[pre]; if(m&b) return; m|=b; auto it=Lw.find(pre); if(it!=Lw.end()){ auto v=it->second; for(u y:v) stepL(y,b);} }
 void addR(u g){ u pre=g&(M()>>1); uc b=1<<(g>>(n-1)&1); uc&m=Rm[pre]; if(m&b) return; m|=b; auto it=Rw.find(pre); if(it!=Rw.end()){ auto v=it->second; for(u y:v) stepR(y,b);} }
 void stepR(u x,uc mask){ u l=x&M(),r=x>>n&M(); int cc=x>>(2*n)&1,s=x>>(2*n+1); R t=T[s][cc]; u nl=((l<<1)|t.w)&M(); for(int b=0;b<2;b++) if(mask>>b&1){ u nr=(r>>1)|((u)b<<(n-1)); add(nl|nr<<n|(r&1)<<(2*n)|(u)t.s<<(2*n+1)); } }
 void stepL(u x,uc mask){ u l=x&M(),r=x>>n&M(); int cc=x>>(2*n)&1,s=x>>(2*n+1); R t=T[s][cc]; u nr=((r<<1)|t.w)&M(); for(int b=0;b<2;b++) if(mask>>b&1){ u nl=(l>>1)|((u)b<<(n-1)); add(nl|nr<<n|(l&1)<<(2*n)|(u)t.s<<(2*n+1)); } }
 int run(size_t cap){ while(st.size()){ if(C.size()>cap) return 2; u x=st.back(); st.pop_back(); u l=x&M(),r=x>>n&M(); int cc=x>>(2*n)&1,s=x>>(2*n+1); R t=T[s][cc]; if(t.s<0) return 0;
   if(t.d>0){ addL(l); u pre=r>>1; Rw[pre].push_back(x); auto it=Rm.find(pre); if(it!=Rm.end()) stepR(x,it->second); }
   else { addR(r); u pre=l>>1; Lw[pre].push_back(x); auto it=Lm.find(pre); if(it!=Lm.end()) stepL(x,it->second); } } return 1; }
};
struct Cl{ string w; int e; int loss; };
int main(int c,char**v){ string m=v[1]; bool mir=v[2][0]=='L'; long N=atol(v[3]); double sec=atof(v[4]); int only=c>5?atoi(v[5]):-1; int K0=c>6?atoi(v[6]):40, SL=c>7?atoi(v[7]):8;
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){ const char*x=m.c_str()+7*i+3*b; T[i][b]= x[0]=='-'?R{0,0,-1}:R{x[0]-'0',((x[1]=='R')^mir)?1:-1,x[2]-'A'}; }
 long Z=400000; tp.assign(2*Z,0); H=Z; lo=hi=H; S=0; 
 // run; snapshots of the tape right of the head when the head is far from the right end
 map<pair<string,string>,int> cnt; long nexts=N/40, n=0; u win=0; vector<string> snaps; vector<string> lft; vector<pair<int,int>> sq;
 for(;n<N;n++){ R r=T[S][tp[H]]; if(r.s<0){printf("%s %s HALT\n",v[1],v[2]);return 0;} tp[H]=r.w; H+=r.d; S=r.s; if(H<lo)lo=H; if(H>hi)hi=H; if(lo<10||hi>2*Z-40) break;
  if(n>=nexts&&hi-H>(hi-lo)/3){ nexts=n+N/60; long e=hi; while(e>lo&&!tp[e]) e--; string s; for(long i=max(H+1,e-3000);i<=e;i++) s+=char('0'+tp[i]); snaps.push_back(s); string l; for(long i=H-1;i>=lo&&(long)l.size()<200000;i--) l+=char('0'+tp[i]); lft.push_back(l); sq.push_back({S,tp[H]}); } }
 // find period: P primitive, E shortest end, stretch >= 30 cells and >= 6 copies, in most snapshots
 int bestc=0; string P,E; for(auto&s:snaps){ int L=s.size(); for(int ee=0;ee<=12;ee++) { bool f=false; for(int p=1;p<=24&&!f;p++){ int j=L-ee-1-p; int k=0; while(j>=0&&s[j]==s[j+p]){j--;k++;} if(k+p>=40&&k>=6*p){ string PP=s.substr(L-ee-p,p),EE=s.substr(L-ee); int q=++cnt[{PP,EE}]; if(q>bestc){bestc=q;P=PP;E=EE;} f=true; } } if(f) break; } }
 if(bestc*3<(int)snaps.size()||bestc<3){ printf("%s %s no tail\n",v[1],v[2]); return 0; }
 const int TC=540; vector<string> Es={E}, Ps={P}; int p=P.size(); const int NT=c>8?atoi(v[8]):70;
 // choose the last snapshot with the tail
 int si=-1; for(int i=0;i<(int)snaps.size();i++){ auto&q=snaps[i]; long j=(long)q.size()-(long)E.size(); if(j<0||q.compare(j,E.size(),E)) continue; int k=0; while(j>=p&&!q.compare(j-p,p,P)){j-=p;k++;} if(k>=6) si=i; }
 if(si<0){printf("%s %s no tail\n",v[1],v[2]);return 0;}
 string rt=snaps[si].substr(0,snaps[si].size()-E.size()); for(int i=0;i<60;i++) rt+=P; string lt=lft[si]+string(64,'0');
 CPS*G=nullptr; string cw; int gn=0; auto t00=chrono::steady_clock::now(); auto tot=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t00).count();};
 for(int n: {3,4,5,6,8,10,12,14,16,20,24}){ if(tot()>12*sec){cw+="total";break;} CPS*g=new CPS; g->n=n; gn=n; G=g; auto gr=[&](const string&s,long i){u x=0; for(int k=0;k<n;k++) x|=(u)(s[i+k]-'0')<<k; return x;};
   for(long i=1;i+n<=(long)lt.size();i++) g->addL(gr(lt,i)); g->addL(0); for(long i=1;i+n<=(long)rt.size();i++) g->addR(gr(rt,i));
   g->add(gr(lt,0)|gr(rt,0)<<n|(u)sq[si].second<<(2*n)|(u)sq[si].first<<(2*n+1)); int q=g->run(CAP); 
   int round=0; bool done=false; string last;
   while(q==1){ round++; size_t c0=g->C.size(),l0=0,r0=0; for(auto&z:g->Lm) l0+=__builtin_popcount(z.second); for(auto&z:g->Rm) r0+=__builtin_popcount(z.second);
     unordered_map<u,vector<u>> RC; for(u x:g->C) RC[x>>gn].push_back(x&g->M()); int ki=0; Es.assign(1,E); Ps.assign(1,P); bool fail=false;
     auto t0=chrono::steady_clock::now(); auto tm=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  unordered_map<string,int> tab; // reversed word + end id + state-less -> max loss
  vector<Cl> st; Cl r{"",0,0}; st.push_back(r); tab["0|"]=0; long left_=0; bool bad=false; long fol=0,cov=0,halts=0,lng=0,big=0; int deep=0; size_t ml=0; string why="CLOSED"; string hw;
  vector<uc> t(1<<16); 
  while(st.size()){ if(bad) break; if((fol&63)==0&&(tm()>sec)){why="time";break;} // highest loss first is approximated by a stack
   Cl x=st.back(); st.pop_back(); fol++;
   for(int s=0;s<6;s++){ long off=8; string tape=x.w; int nx=TC/(int)Ps[x.e].size(); for(int i=0;i<nx;i++) tape+=Ps[x.e]; tape+=Es[x.e]; long L=tape.size(); fill(t.begin(),t.begin()+off,0); for(long i=0;i<L;i++) t[off+i]=tape[i]-'0'; long top=off+L+2000; if(top+64>(long)t.size()) t.resize(top+4000); fill(t.begin()+off+L,t.begin()+top+64,0);
     auto okg=[&](int s,long h){ u g=0; for(int i=0;i<gn;i++) g|=(u)t[h+1+i]<<i; return RC.count(g|(u)t[h]<<gn|(u)s<<(gn+1))!=0; };
     // the state must be able to come from a right move
     bool can=false; for(int a=0;a<6;a++)for(int b=0;b<2;b++) if(T[a][b].s==s&&T[a][b].d>0) can=true; if(!can||!okg(s,off)) continue;
     u ek=0; for(int i=0;i<gn;i++) ek|=(u)t[off+1+i]<<i; ek|=(u)t[off]<<gn|(u)s<<(gn+1); long h=off; int q=s; long k=0; int res=0; long far=off; for(;k<400000;k++){ R r=T[q][t[h]]; if(r.s<0){res=1;break;} t[h]=r.w; h+=r.d; q=r.s; if(h<off){res=2;break;} if(h>far)far=h; if(h>=top-30){res=4;break;}  }
     if(res==3) continue; if(res==1){ halts++; if(hw.empty()) hw=string(1,'A'+s)+":"+x.w+"/"+to_string(x.loss); continue; } if(res!=2){lng++;continue;}
     long e=top; while(e>=off&&!t[e]) e--; string y; for(long i=off;i<=e;i++) y+=char('0'+t[i]);
     // decompose: best end form with most copies
     int bn=-1,be=0; string bw; int bl=-1; auto tryE=[&](const string&PP,const string&EE)->int{ int pp=PP.size(); if(y.size()<EE.size()||y.compare(y.size()-EE.size(),EE.size(),EE)) return -1; long j=y.size()-EE.size(); int n=0; while(j>=pp&&!y.compare(j-pp,pp,PP)){j-=pp;n++;} return n; };
     for(size_t i=0;i<Es.size();i++){ int n=tryE(Ps[i],Es[i]); if(n*(int)Ps[i].size()>bl){bn=n;bl=n*Ps[i].size();be=i;} }
     if(bl<200){ string bP; long bj=-1; int bk=0,L=y.size(); for(int ee=0;ee<=80&&ee<L&&bj<0;ee++) for(int pp=1;pp<=30;pp++){ int j=L-ee-1-pp,k=0; while(j>=0&&y[j]==y[j+pp]&&k<200){j--;k++;} if(k+pp>=200){ bj=ee; bP=y.substr(L-ee-pp,pp); break; } }
       if(bj<0||Es.size()>=40){ if(!big&&getenv("SHOW")) fprintf(stderr,"BIG %c x=%s e=%d y=%s\n",'A'+s,x.w.c_str(),x.e,y.c_str()); big++; continue; } Es.push_back(y.substr(L-bj)); Ps.push_back(bP); be=Es.size()-1; bn=tryE(bP,Es[be]); bl=bn*bP.size(); }
     const string&P=Ps[be]; const int p=P.size();
     { string z=y.substr(0,y.size()-Es[be].size()); for(int i=0;i<gn+p+2;i+=p) z+=P; for(long i=0;i+gn<=(long)z.size();i++) g->addR(gr(z,i)); u nr=gr(z,0); for(u l:RC[ek]){ auto it=g->Lm.find(l>>1); if(it==g->Lm.end()){left_++;continue;} for(int b=0;b<2;b++) if(it->second>>b&1) g->add((l>>1)|((u)b<<(gn-1))|nr<<gn|(l&1)<<(2*gn)|(u)q<<(2*gn+1)); } }
     int loss=x.loss+nx*(int)Ps[x.e].size()-bl; if(loss<0) loss=0; if(loss>deep) deep=loss; if(loss>300){ why="loss>300"; bad=true; }
     if(bad) break; bw=y.substr(0,y.size()-Es[be].size()-(size_t)bn*p); if(loss==0) { if(be==0) {cov++;continue;} }
     string rv(bw.rbegin(),bw.rend()); { string key=to_string(be)+"|"; bool cv=false; auto it=tab.find(key); if(it!=tab.end()&&it->second>=loss) cv=true; size_t want=K0+SL*(loss/2); if(rv.size()>want) rv.resize(want); for(size_t i=0;i<rv.size()&&!cv;i++){ key+=rv[i]; it=tab.find(key); if(it!=tab.end()&&it->second>=loss) cv=true; } if(cv){cov++;continue;} tab[key]=loss; }
     ml=max(ml,rv.size()); Cl z; z.w=string(rv.rbegin(),rv.rend()); z.e=be; z.loss=loss; st.push_back(z); if(tab.size()>6000000){why="mem";goto out;}
   } }
  out: last=why+" loss "+to_string(deep)+" claims "+to_string(tab.size())+" ends "+to_string(Es.size())+(hw.empty()?"":" haltword "+hw.substr(0,60)); if(why!="CLOSED"||halts||lng||big||left_){ if(why=="CLOSED") why="halts"+to_string(halts)+" long"+to_string(lng)+" big"+to_string(big)+" left"+to_string(left_); cw+=to_string(n)+":"+why+" "; break; }
     q=g->run(CAP); if(q!=1) break; size_t l1=0,r1=0; for(auto&z:g->Lm) l1+=__builtin_popcount(z.second); for(auto&z:g->Rm) r1+=__builtin_popcount(z.second); if(l1==l0&&r1==r0&&g->C.size()==c0){done=true;break;} }
   if(done){ printf("%s %s P=%s E=%s PROVED? n=%d configs %zu rounds %d %s NT=%d tot %.1f\n",v[1],v[2],P.c_str(),E.c_str(),n,g->C.size(),round,last.c_str(),NT,tot()); return 0; }
   if(q!=1) cw+=to_string(n)+(q?":big":":halt")+"r"+to_string(round)+" "; delete g; }
 printf("%s %s P=%s E=%s open %s\n",v[1],v[2],P.c_str(),E.c_str(),cw.c_str()); }
