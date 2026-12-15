// wallmeet: c/psim.cpp with GMP integers, jumps as soon as no block shorter than 3 changes (THR=-2, MC=6), longrun
// checkpoints in $LR_CKPT, and EXPOSE events (a frozen wall newly sitting right behind another wall, with its phase).
// See README, "Phase law for exposed walls". usage: env THR=-2 MC=6 ./wallmeet 1e40
// EXPOSE lines say "never" (the exposed wall was never the first wall) or "wasfirst".
// psim.cpp: particle-level simulator (C++ port of psim.py) for 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE.
// Token list at C-bounces: blocks (lengths, __int128) and separators (short 0/1 strings). Bounce map by running the TM
// on a compressed tape (blocks longer than M shortened to M), block interiors tracked by position; jumps over 2-bounce
// periods with identical structure. Logs wall-meets-wall events and close approaches.
// usage: psim NBOUNCES [checkfile]
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
typedef mpz_class L;
struct Tok{ bool blk; L n; string s; };
static int TW[6][2],TD[6][2],TS[6][2];
static int M=12, THR=16; static size_t RING=70;
string i128(const L& x){ return x.get_str(); }
static inline long double LD(const L&x){ return (long double)x.get_d(); }
string show(const vector<Tok>&t,int lim=1<<30){ string r; int c=0; for(auto&x:t){ if(c++>=lim){r+=" ...";break;} r+= x.blk? " "+i128(x.n) : " ."+x.s;} return r;}
// returns 0 ok, 1 halt
static vector<unsigned char> tape;
int bounce(const vector<Tok>&in, vector<Tok>&out, long long &steps, L &rsteps){
  tape.assign(64,0); vector<array<long long,3>> marks; // token idx, start cell (relative), m
  for(size_t i=0;i<in.size();i++){ if(in[i].blk){ int m = in[i].n>M? M : (int)in[i].n.get_si(); if(in[i].n>M) marks.push_back({(long long)i,(long long)tape.size(),m}); for(int k=0;k<m;k++){tape.push_back(1);tape.push_back(0);} } else for(char c:in[i].s) tape.push_back(c-'0'); }
  tape.resize(tape.size()+64,0);
  long h=64,lo=64; int s=2; steps=0;
  while(true){
    if(h>=(long)tape.size()-3) tape.resize(tape.size()+64,0);
    int r=tape[h]; if(TS[s][r]<0) return 1;
    tape[h]=TW[s][r]; h+=TD[s][r]; s=TS[s][r]; steps++;
    if(h<lo){ lo=h; if(s==2) break; if(h<2){fprintf(stderr,"left overflow\n"); exit(1);} }
  }
  { size_t fw=in.size(); for(size_t i=1;i<in.size();i++) if(!in[i].blk && in[i].s!="0"){fw=i;break;}
    rsteps=L((long)steps); for(size_t i=0;i<fw;i++) if(in[i].blk && in[i].n>M) rsteps+=4*(in[i].n-M); }
  long e=tape.size()-1; while(e>lo && !tape[e]) e--;
  out.clear(); vector<long> pos; long i=lo;
  while(i<=e){ long j=i; while(j+1<=e+1 && tape[j]==1 && tape[j+1]==0) j+=2;
    if(j>i){ out.push_back({true,L((long)((j-i)/2)),""}); pos.push_back(i); i=j; }
    else { string sp; while(i<=e && !(tape[i]==1 && tape[i+1]==0)){ sp+=char('0'+tape[i]); i++; } out.push_back({false,0,sp}); pos.push_back(-1); } }
  vector<L> comp(out.size()); for(size_t j=0;j<out.size();j++) comp[j]=out[j].n;
  for(auto&mk:marks){ long mid=mk[1]+mk[2]; bool f=false;
    for(size_t j=0;j<out.size();j++) if(pos[j]>=0 && pos[j]<=mid && mid<pos[j]+2*comp[j].get_si()){ out[j].n=comp[j]+(in[mk[0]].n-L((long)mk[2])); f=true; break; }
    if(!f){ fprintf(stderr,"lost block\n"); exit(1);} }
  return 0;
}
bool samestruct(const vector<Tok>&a,const vector<Tok>&b){
  if(a.size()!=b.size()) return false;
  for(size_t i=0;i<a.size();i++){ if(a[i].blk!=b[i].blk) return false; if(!a[i].blk){ if(a[i].s!=b[i].s) return false; }
    else { bool la=a[i].n>THR+4, lb=b[i].n>THR+4; if(la!=lb) return false; if(!la && a[i].n!=b[i].n) return false; } }
  return true;
}
int main(int argc,char**argv){
  const char*Mc="1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE";
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=Mc+7*i+3*r; if(t[2]=='-'){TS[i][r]=-1;continue;} TW[i][r]=t[0]-'0';TD[i][r]=t[1]=='R'?1:-1;TS[i][r]=t[2]-'A';}
  if(getenv("RING")) RING=atoi(getenv("RING")); if(getenv("THR")) THR=atoi(getenv("THR")); if(getenv("MC")) M=atoi(getenv("MC"));
  L NB; { string a=argv[1]; auto p=a.find('e'); if(p==string::npos) NB=L(a); else { NB=L(a.substr(0,p)); mpz_class t; mpz_ui_pow_ui(t.get_mpz_t(),10,atoi(a.c_str()+p+1)); NB*=t; } }
  // optional check file: lines "st cb C: tokens"
  map<long long,string> chk; map<long long,long long> chkst; if(argc>2){ ifstream f(argv[2]); string ln; while(getline(f,ln)){ auto c=ln.find(':'); if(c==string::npos) continue; istringstream ss(ln); long long st,cb; ss>>st>>cb; chk[cb]=ln.substr(c+1); chkst[cb]=st; } }
  vector<Tok> cur={{false,0,"0"},{true,1,""},{false,0,"00"},{true,1,""}}, prev, prev2, nxt; int hist=0;
  L nb=1, pc1=0, pc2=0; L TS_=5; bool havePrev=false; long long st; long long checked=0, nonjump=0, jumps=0;
  vector<string> events; deque<string> ring; set<size_t> prevE, wasfirst; map<string,long long> expC; vector<string> evlog; map<string,long long> odd; vector<string> ww; map<string,long long> near;
  // step count: exact for non-jump bounces is not tracked through jumps; we report bounces only.
  const char* CK=getenv("LR_CKPT"); time_t lastck=time(0);
  auto save=[&](){ if(!CK) return; string d=CK; { FILE*f=fopen((d+"/state.tmp").c_str(),"w"); fprintf(f,"%s %s %lld %lld\n",nb.get_str().c_str(),TS_.get_str().c_str(),nonjump,jumps); for(auto&x:cur) fprintf(f,"%s ",x.blk? x.n.get_str().c_str() : ("."+x.s).c_str()); fprintf(f,"\n"); fclose(f);} 
    { FILE*f=fopen((d+"/events.tmp").c_str(),"w"); for(auto&e:events) fprintf(f,"%s\n",e.c_str()); fclose(f);} 
    { FILE*f=fopen((d+"/PROGRESS.tmp").c_str(),"w"); fprintf(f,"bounce %.4Le steps %.4Le tokens %zu meetings %zu hash %zx\n",LD(nb),LD(TS_),cur.size(),events.size(),std::hash<string>()(show(cur))); fclose(f);}
    rename((d+"/events.tmp").c_str(),(d+"/events.txt").c_str()); rename((d+"/PROGRESS.tmp").c_str(),(d+"/PROGRESS").c_str()); rename((d+"/state.tmp").c_str(),(d+"/state.txt").c_str()); };
  if(CK){ ifstream f(string(CK)+"/state.txt"); string a,b; if(f>>a>>b>>nonjump>>jumps){ nb=L(a); TS_=L(b); cur.clear(); string t; string rest; getline(f,rest); getline(f,rest); istringstream ss(rest); while(ss>>t){ if(t[0]=='.') cur.push_back({false,0,t.substr(1)}); else cur.push_back({true,L(t),""}); }
      ifstream g(string(CK)+"/events.txt"); string ln; while(getline(g,ln)) if(ln.size()) events.push_back(ln); fprintf(stderr,"resumed at bounce %.4Le, %zu events\n",LD(nb),events.size()); } }
  time_t t0=time(0), tl=t0;
  while(nb<NB){
    if(CK && time(0)-lastck>=240){ save(); lastck=time(0); }
    L rs=0; if(bounce(cur,nxt,st,rs)){ printf("HALT at bounce %s\n%s\n",i128(nb).c_str(),show(cur,80).c_str()); return 0; }
    nb++; nonjump++; TS_+=rs; pc2=pc1; pc1=rs;
    prev2=prev; prev=cur; cur=nxt; hist++;
    // exposures: frozen wall directly behind a real wall (00/01), keyed by token distance from the right end
    { size_t fw=0; for(size_t i=1;i<cur.size();i++) if(!cur[i].blk && cur[i].s!="0"){fw=i;break;}
      if(fw){ size_t fk=cur.size()-fw; set<size_t> nw; for(auto k:wasfirst) if(k<fk) nw.insert(k); nw.insert(fk); wasfirst.swap(nw);} else wasfirst.clear();
      set<size_t> E; if(fw){ size_t pv=fw; for(size_t i=fw+1;i<cur.size();i++) if(!cur[i].blk){ const string&x=cur[i].s;
          if((x=="00"||x=="01") && (cur[pv].s=="00"||cur[pv].s=="01")){ size_t key=cur.size()-i; E.insert(key);
            if(!prevE.count(key)){ expC[x]++; char buf[64]; snprintf(buf,64,"%.4Le",LD(TS_)); string e="EXPOSE "+x+(wasfirst.count(key)?" wasfirst":" never")+" step "+string(buf)+" bounce "+i128(nb)+" :"+show(vector<Tok>(cur.begin()+max(0,(int)pv-4),cur.begin()+min(cur.size(),i+3))); events.push_back(e); fprintf(stdout,"%s\n",e.c_str()); fflush(stdout);} }
          pv=i; } }
      prevE.swap(E); }
    // log
    { size_t fw=0; for(size_t i=1;i<cur.size();i++) if(!cur[i].blk && cur[i].s!="0"){fw=i;break;}
      if(fw){ string r=i128(nb)+" fw#"+to_string(fw)+" :"+show(vector<Tok>(cur.begin()+max(0,(int)fw-7),cur.begin()+min(cur.size(),fw+8))); ring.push_back(r); if(ring.size()>(size_t)RING) ring.pop_front(); } }
    for(size_t i=1;i<cur.size();i++) if(!cur[i].blk){ const string&s=cur[i].s; if(s!="0"&&s!="00"&&s!="01"&&s!="000"&&s!="001"&&s!="011"){ odd[s]++; if(s.size()>=4){ char buf[64]; snprintf(buf,64,"%.4Le",LD(TS_)); string e="EVENT step "+string(buf)+" bounce "+i128(nb)+" sep "+s+" :"+show(vector<Tok>(cur.begin()+max(0,(int)i-6),cur.begin()+min(cur.size(),i+6))); events.push_back(e); fprintf(stdout,"%s\n",e.c_str()); fflush(stdout);} if(s.size()>=4 && evlog.size()<20000){ evlog.push_back("EVENT "+s); for(auto&q:ring) evlog.push_back("   "+q);} if(ww.size()<200) ww.push_back("bounce "+i128(nb)+" sep "+s+" :"+show(vector<Tok>(cur.begin()+max(0,(int)i-6),cur.begin()+min(cur.size(),i+6)))); } }
    for(size_t i=1;i<cur.size();i++) if(!cur[i].blk && cur[i].s!="0"){ if(i+2<cur.size() && !cur[i+2].blk && (cur[i+2].s=="00"||cur[i+2].s=="01") && cur[i+1].n<=4) near[cur[i].s+" "+i128(cur[i+1].n)+" "+cur[i+2].s]++; break; }
    if(chk.size() && chk.count(nb.get_si())){ if(chkst[nb.get_si()]!=TS_.get_si()){printf("STEP MISMATCH at %lld\n",nb.get_si());return 1;} if(show(cur)!=chk[nb.get_si()]){ printf("MISMATCH at %lld\n",nb.get_si()); return 1;} checked++; }
    // jump
    if(hist>=2 && samestruct(prev2,cur)){
      vector<L> d(cur.size(),0); L k=-1; bool any=false;
      for(size_t i=0;i<cur.size();i++) if(cur[i].blk){ d[i]=cur[i].n-prev2[i].n; if(d[i]){any=true; if(d[i]<0){ L kk=(cur[i].n-THR-4)/(-d[i]); if(k<0||kk<k) k=kk; } } }
      if(k<0) k=NB;
      L lim=(NB-nb)/2; if(k>lim) k=lim;
      if(chk.size()){ auto it=chk.upper_bound(nb.get_si()); if(it!=chk.end()){ L kk=(L((long)it->first)-nb)/2; if(kk<k) k=kk; } }
      if(any && k>=1){ size_t fw=cur.size(); for(size_t i=1;i<cur.size();i++) if(!cur[i].blk && cur[i].s!="0"){fw=i;break;}
        L sd=0; for(size_t i=0;i<fw;i++) if(cur[i].blk) sd+=d[i];
        L Cp=pc1+pc2, D=8*sd; TS_+= k*Cp + D*(k*(k+1)/2);
        for(size_t i=0;i<cur.size();i++) if(cur[i].blk) cur[i].n+=k*d[i]; nb+=2*k; jumps++; hist=0; }
    }
    if(time(0)-tl>=60){ tl=time(0); fprintf(stderr,"# steps %.3Le bounce %.3Le tokens %zu nonjump %lld jumps %lld odd %zu\n",LD(TS_),LD(nb),cur.size(),nonjump,jumps,odd.size()); }
  }
  save(); if(CK){ FILE*f=fopen((string(CK)+"/RESULT.tmp").c_str(),"w"); fprintf(f,"done at bounce %s steps %s meetings %zu\n",nb.get_str().c_str(),TS_.get_str().c_str(),events.size()); fclose(f); rename((string(CK)+"/RESULT.tmp").c_str(),(string(CK)+"/RESULT").c_str()); }
  printf("steps %.6Le hash %zx\n",LD(TS_), std::hash<string>()(show(cur))); printf("OK bounces %.6Le tokens %zu nonjump %lld jumps %lld checked %lld time %lds\n",LD(nb),cur.size(),nonjump,jumps,checked,(long)(time(0)-t0));
  printf("odd separators:"); for(auto&p:odd) printf(" %s:%lld",p.first.c_str(),p.second); printf("\n");
  for(auto&w:ww) printf("  %s\n",w.c_str());
  if(getenv("EVLOG")){ FILE*f=fopen(getenv("EVLOG"),"w"); for(auto&q:evlog) fprintf(f,"%s\n",q.c_str()); fclose(f);}
  printf("first wall at gap<=4 from a frozen wall (per bounce, counted at non-jump bounces):\n"); for(auto&p:near) printf("  %s : %lld\n",p.first.c_str(),p.second);
  long double mx=0; for(auto&x:cur) if(x.blk && LD(x.n)>mx) mx=LD(x.n); printf("largest block %.3Le\n",mx);
}
