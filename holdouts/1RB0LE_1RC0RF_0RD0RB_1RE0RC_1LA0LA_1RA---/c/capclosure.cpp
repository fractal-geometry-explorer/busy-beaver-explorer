// Search for a closed table of all tapes of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---, with long gaps and long blocks interchangeable.
//
// Left of the head: the numbers of zeros between the ones.  Right of it: the lengths of the alternating stretches 1010.. (this covers blocks of
// pairs shifted by a cell).  A gap of CL or more zeros, and a stretch of CR or more cells, is only known by its parity.  Of each side the
// nearest number and the next KL or KR are kept; what can follow is looked up in the set of all windows seen (as in n-gram searches).
// MF = 1 assumes that the last stretch, the main one, is never used up.  Prints CLOSED if the search ends without a halt.
// build: g++ -O3 -march=native -o capclosure capclosure.cpp
// usage: capclosure KL KR CL CR MF SECONDS WORD K      start: WORD 0^K 1 E>0
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
static const char*T="1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
int KL,KR,CL,CR,MF; double TL; 
// items: exact v (0..C-1), C + (v-C)%2 for >=C ; right blank item 255; left bottom item 254 (blank forever)
struct St{ unsigned char q,h,c; unsigned char lt,rt; u l,r; // l,r: windows, lowest byte = nearest
 bool operator==(const St&o)const{return q==o.q&&h==o.h&&c==o.c&&lt==o.lt&&rt==o.rt&&l==o.l&&r==o.r;}};
struct H{size_t operator()(const St&s)const{u x=s.q|s.h<<3|s.c<<4|(u)s.lt<<8|(u)s.rt<<16;x=(x^s.l*0x9E3779B97F4A7C15ull);x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=s.r*0x94D049BB133111EBull;x^=x>>32;x*=0xD6E8FEB86659FD93ull;return x^x>>31;}};
struct Und{set<unsigned char> v;vector<int> dep;};
unordered_map<u,Und> U[2]; vector<St> S;vector<int> par;vector<int> HT(1<<20,-1);deque<int> W; int cur=-1; 
u mask(int K){return K==8?~0ull:((1ull<<8*K)-1);}
void add(const St&s){size_t m=HT.size()-1,i=H()(s)&m;while(HT[i]>=0){if(S[HT[i]]==s)return;i=(i+1)&m;}HT[i]=S.size();W.push_back(S.size());S.push_back(s);par.push_back(cur);
 if(S.size()*10>HT.size()*7){vector<int>().swap(HT);HT.assign((m+1)*2,-1);m=HT.size()-1;for(size_t j=0;j<S.size();j++){i=H()(S[j])&m;while(HT[i]>=0)i=(i+1)&m;HT[i]=j;}}}
static u ck[2][1<<16];static short cx[2][1<<16];
void rec(int side,u key,unsigned char x){size_t hh=((key*0x9E3779B97F4A7C15ull)>>48)^x;if(ck[side][hh]==key&&cx[side][hh]==x+1)return;ck[side][hh]=key;cx[side][hh]=x+1;auto&e=U[side][key];if(e.v.insert(x).second)for(int d:e.dep)W.push_back(d);}
void pushL(St&s){ // new 1: old top goes below
  unsigned char d=s.l>>8*(KL-1);u n=(s.l<<8|s.lt)&mask(KL);rec(0,n,d);s.l=n;s.lt=0;}
void pushRrun(St&s){unsigned char d=s.r>>8*(KR-1);u n=(s.r<<8|s.rt)&mask(KR);rec(1,n,d);s.r=n;s.rt=1;}
int inc(int v,int C){return v<C-1?v+1:v==C-1?C:v==C?C+1:C;}
// parity classes: C means same parity as C
string sh(const St&s){string a;char b[99];auto it=[&](int v,int C){string z=v==255?"Z":v==254?"B":v>=C?((v==C)==(C%2==1)?"O":"E"):to_string(v);return z;};
 string o="";for(int i=KL-1;i>=0;i--)o+=it(s.l>>8*i&255,CL)+" ";o+="["+it(s.lt,CL)+"] "+char('A'+s.q)+char('0'+s.h)+" "+char('0'+s.c)+":["+it(s.rt,CR)+"]";for(int i=0;i<KR;i++)o+=" "+it(s.r>>8*i&255,CR);return o;}
long halts=0;
void doneHalt(const St&s){halts++;if(halts<=1){puts("HALT");puts(sh(s).c_str());int c=0;for(int p=cur;p>=0&&c<60;p=par[p],c++)puts(("  "+sh(S[p])).c_str());}}
// process stored branching state / run deterministic
bool branchy(const St&s){ // the next step needs a branching pop?
  int k=6*s.q+3*s.h; if(T[k]=='-')return false;
  if(T[k+1]=='L')return s.lt==0||(s.lt>=CL&&s.lt<200&&s.lt==CL);
  if(s.rt==255)return false; return s.rt==1||s.rt==CR;}
void step(const St&s0,vector<St>&out){
  St s=s0;int k=6*s.q+3*s.h;int w=T[k]-48,q2=T[k+2]-65;
  if(T[k+1]=='L'){
    // push w right
    if(s.rt==255&&w==0){} else if(s.rt==255){ // 1 followed by blank: run 1 0 then blank
        unsigned char d=s.r>>8*(KR-1);u n=(s.r<<8|255)&mask(KR);rec(1,n,d);s.r=n;s.rt=2;s.c=1;}
    else if(w!=s.c){s.rt=inc(s.rt,CR);s.c=w;} else pushRrun(s);
    s.q=q2;
    if(s.lt==254){s.h=0;out.push_back(s);return;}
    if(s.lt==0){s.h=1;u key=s.l;s.lt=key&255; if(s.lt==254){s.l=key;out.push_back(s);return;}
      auto&e=U[0][key];if(cur>=0&&(e.dep.empty()||e.dep.back()!=cur))e.dep.push_back(cur);
      vector<unsigned char> v(e.v.begin(),e.v.end());
      for(auto x:v){St t=s;t.l=key>>8|(u)x<<8*(KL-1);out.push_back(t);}return;}
    s.h=0; if(s.lt<CL){s.lt--;out.push_back(s);return;}
    if(s.lt==CL){St t=s;t.lt=CL-1;out.push_back(t);s.lt=CL+1;out.push_back(s);}else{s.lt=CL;out.push_back(s);}
    return;}
  // right move
  if(w==1)pushL(s);else if(s.lt!=254)s.lt=inc(s.lt,CL);
  int q=s.q;s.q=q2;
  if(s.rt==255){s.h=0;out.push_back(s);return;}
  s.h=s.c;
  if(s.rt==1){u key=s.r;s.rt=key&255;if(s.rt==255){s.c=0;out.push_back(s);return;}
     auto&e=U[1][key];if(cur>=0&&(e.dep.empty()||e.dep.back()!=cur))e.dep.push_back(cur);
     vector<unsigned char> v(e.v.begin(),e.v.end());
     for(auto x:v){St t=s;t.r=key>>8|(u)x<<8*(KR-1);out.push_back(t);}return;}
  s.c^=1; if(s.rt<CR){s.rt--;out.push_back(s);return;}
  bool cross=(q==3&&s0.h==1)||(q==2)||(q==1&&s0.h==0);
  bool main=MF&&(s.r&255)==255;
  if(s.rt==CR){St t=s;t.rt=CR-1;if(!main||cross)out.push_back(t);s.rt=CR+1;out.push_back(s);}else{s.rt=CR;out.push_back(s);}
}
void go(St s){ // run deterministic until branching, then store
  vector<St> o;for(long n=0;n<100000;n++){int k=6*s.q+3*s.h;if(T[k]=='-'){doneHalt(s);return;}
    if(branchy(s)){add(s);return;}
    o.clear();step(s,o);if(o.size()!=1){printf("odd %zu\n",o.size());add(s);return;}s=o[0];}
  puts("det loop");puts(sh(s).c_str());}
int main(int a,char**v){KL=atoi(v[1]);KR=atoi(v[2]);CL=atoi(v[3]);CR=atoi(v[4]);MF=atoi(v[5]);TL=atof(v[6]);
  string P=v[7];long K=atol(v[8]); // P 0^K 1 E>0
  St s;s.q=4;s.h=0;s.c=0;s.rt=255;s.r=mask(KR);rec(1,s.r,255);
  s.lt=254;s.l=0;for(int i=0;i<KL;i++)s.l|=254ull<<8*i;rec(0,s.l,254);
  bool st=false;
  auto cap=[&](long z){return z<CL?(int)z:CL+(z-CL)%2;};
  for(char x:P){if(x=='1'){pushL(s);}else if(s.lt!=254)s.lt=inc(s.lt,CL);}
  s.lt=cap(s.lt+K);pushL(s);
  S.reserve(80100000);par.reserve(80100000);auto t0=chrono::steady_clock::now();go(s);long cnt=0;vector<St> o;
  while(W.size()){cur=W.front();W.pop_front();o.clear();St x=S[cur];step(x,o);for(auto&y:o)go(y);cnt++;
    if(cnt%100000==0){double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(t>TL||S.size()>(size_t)80000000){puts("TIME");break;}
      if(cnt%2000000==0){printf("%ld cfg %zu work %zu L %zu R %zu halts %ld\n",cnt,S.size(),W.size(),U[0].size(),U[1].size(),halts);fflush(stdout);}}
    if(halts&&MF<2&&halts>0){break;}}
  printf("%s KL%d KR%d CL%d CR%d: cfg %zu work %zu L %zu R %zu halts %ld steps %ld\n",W.empty()&&!halts?"CLOSED":"no",KL,KR,CL,CR,S.size(),W.size(),U[0].size(),U[1].size(),halts,cnt);
  if(a>9){FILE*f=fopen(v[9],"w");for(auto&s:S)fprintf(f,"%s\n",sh(s).c_str());fclose(f);}
}
