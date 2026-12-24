// shape_closure: breadth-first closure of abstract configurations for 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.
//
// usage: shape_closure T MAXCFG STARTSTEP [TRACE] [YMIN ZMIN CMIN] [NOFOLD] [FAR]
//
// An abstract configuration is: cells left of the head, state, the cell under the head, cells right of the head.
// A side is a string of exact cells and of blocks w+ meaning "T or more copies of the word w" (w of 2 or 3 cells),
// and the right side may end in R, meaning "any list of far segments 0 10 (110)^y (10)^z, then the tail
// 0 10 (110)^c 1, then blank tape" (y >= YMIN, z >= ZMIN, c >= CMIN; FAR=1: not both y and z below T;
// FAR=2: z >= T; NOFOLD=1: no R at all).
// A step is exact except for three generalisations, each of which only enlarges the set of tapes described:
// T adjacent copies of a word become w+, a copy next to w+ is absorbed, and a far segment next to R (or the tail
// at the end of the tape) is folded into R. Reading a cell from w+ or from R branches over all cases.
// The search starts from the real configuration after STARTSTEP steps from blank tape.
//
// "CLOSED" would prove the machine never halts from that step on (every real configuration is described by some
// configuration of the set, by induction on steps). "HALT reached" only says that the abstraction is too coarse;
// "budget" that the set was not exhausted. No setting tried closes; see ../../README.md.
#include <bits/stdc++.h>
using namespace std;
int T; 
static const char* WORDS[]={"10","01","110","101","011","100","010","001"};
static const char WCH[]="pqxyzuvw";
inline bool isP(char c){return c>='p';}
inline const char* wordOf(char c){ return WORDS[strchr(WCH,c)-WCH]; }
char chOf(const string&w){ for(int i=0;i<8;i++) if(w==WORDS[i]) return WCH[i]; return 0; }
string canon0(string s);
string canon(string s){ if(!s.empty()&&s.back()=='R') return canon0(s.substr(0,s.size()-1))+"R"; return canon0(s); }
string canon0(string s){
  bool changed=true; string out;
  while(changed){ changed=false; out.clear(); size_t n=s.size(),i=0;
    while(i<n){ if(isP(s[i])){out+=s[i++];continue;}
      size_t j=i; while(j<n&&!isP(s[j]))j++;
      size_t k=i; while(k<j){ bool done=false;
        for(int p=2;p<=3&&!done;p++){ if(k+(size_t)p*T<=j){ string w=s.substr(k,p); if(w=="00"||w=="11"||w=="000"||w=="111")continue;
            size_t e=k+p; while(e<j&&s[e]==s[e-p])e++; size_t m=(e-k)/p; if((int)m>=T){ out+=chOf(w); k+=m*p; done=true; changed=true; } } }
        if(!done) out+=s[k++]; }
      i=j; }
    s=out;
    for(size_t i=0;i<s.size();){ if(isP(s[i])){ string w=wordOf(s[i]); size_t p=w.size();
        if(i>0&&s[i-1]==w[p-1]){ string w2=string(1,w[p-1])+w.substr(0,p-1); s[i-1]=chOf(w2); s[i]=w[p-1]; changed=true; i--; continue; }
        if(i+p<s.size()&&s.compare(i+1,p,w)==0){ s.erase(i+1,p); changed=true; continue; }
        if(i+1<s.size()&&s[i+1]==s[i]){ s.erase(i+1,1); changed=true; continue; } }
      i++; } }
  return s; }
int YMIN=0, ZMIN=0, CMIN=0, NOFOLD=0, NOSMALL=0;
// fold a suffix "0 10 (110)^y (10)^z R" or tail "0 10 (110)^c 1 <end>" of the right side into R
string foldR(string s){
  if(NOFOLD) return s;
  for(;;){ bool hasR=!s.empty()&&s.back()=='R'; string body=hasR?s.substr(0,s.size()-1):s;
    if(body.empty()) return s;
    string B; vector<int> item; vector<array<int,3>> reg; // start,len,period
    for(size_t i=0;i<body.size();i++){ char c=body[i]; if(c=='R') return s; if(isP(c)){ const char*w=wordOf(c); int p=strlen(w); reg.push_back({(int)B.size(),p*T,p}); for(int k=0;k<T;k++) for(int q=0;q<p;q++){B+=w[q]; item.push_back(i);} } else { B+=c; item.push_back(i);} }
    int n=B.size(); int best=-1;
    auto ok=[&](int st,int bs,int be,int as,int ae){ // match [st,n): b-run [bs,be), a-run [as,ae)
      if(item[st]>0 && st>0 && item[st-1]==item[st]) return false; // inside a block
      int np=0;
      for(auto&r:reg){ int a=r[0],b=r[0]+r[1]; if(b<=st) continue; if(a<st) return false; np++;
        if(r[2]==3){ if(!(a>=bs&&b<=be)) return false; } else { if(!(a>=as&&b<=ae)) return false; } }
      if(NOSMALL==2 && hasR && (ae-as)/2<T) return false;
      if(NOSMALL==1 && hasR && np==0 && !((be-bs)/3>=T || (ae-as)/2>=T)) return false;
      return true; };
    if(hasR){ int zmax=0; while(n-2*(zmax+1)>=0 && B[n-2*(zmax+1)]=='1'&&B[n-2*(zmax+1)+1]=='0') zmax++;
      for(int z=zmax;z>=ZMIN;z--){ int e=n-2*z; int y=0; while(e-3*(y+1)>=0 && B.compare(e-3*(y+1),3,"110")==0) y++;
        for(int yy=y;yy>=YMIN;yy--){ int bs=e-3*yy; if(bs-3>=0 && B.compare(bs-3,3,"010")==0){ int st=bs-3; if(ok(st,bs,e,e,n)){ if(best<0||st<best) best=st; } break; } } }
    } else { if(B.back()=='1'){ int e=n-1; int y=0; while(e-3*(y+1)>=0 && B.compare(e-3*(y+1),3,"110")==0) y++;
        for(int yy=y;yy>=CMIN;yy--){ int bs=e-3*yy; if(bs-3>=0 && B.compare(bs-3,3,"010")==0){ int st=bs-3; if(ok(st,bs,e,n,n)){ best=st; } break; } } } }
    if(best<0) return s;
    s=body.substr(0,item[best])+"R"; } }
void unrollR(vector<string>&out){ // alternatives for R, each starting with a concrete bit
  vector<string> bp,ap; for(int k=YMIN;k<T;k++){ string t; for(int i=0;i<k;i++)t+="110"; bp.push_back(t);} bp.push_back("x");
  for(int k=ZMIN;k<T;k++){ string t; for(int i=0;i<k;i++)t+="10"; ap.push_back(t);} ap.push_back("p");
  for(auto&b:bp) for(auto&a:ap){ if(NOSMALL==1 && b!="x" && a!="p") continue; if(NOSMALL==2 && a!="p") continue; out.push_back("010"+b+a+"R"); }
  for(int k=CMIN;k<T;k++){ string t="010"; for(int i=0;i<k;i++)t+="110"; out.push_back(t+"1"); } out.push_back("010x1"); }
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
string rep(const char*w,int n){ string r; for(int i=0;i<n;i++) r+=w; return r; }
string show(const string&c){ string o; for(char ch:c){ if(ch=='R'){o+="R ";} else if(isP(ch)){o+="(";o+=wordOf(ch);o+=")+ ";} else if(ch>='A'&&ch<='F'){o+="[";o+=ch;o+=">] ";} else {o+=ch;o+=' ';} } return o; }
int getenv_lo=1<<30,getenv_hi=-1;
int main(int argc,char**argv){ if(getenv("LO")){getenv_lo=atoi(getenv("LO"));getenv_hi=atoi(getenv("HI"));} T=atoi(argv[1]); long long MAXN=atoll(argv[2]); long long S0=atoll(argv[3]); int K=argc>4?atoi(argv[4]):60; if(argc>5)YMIN=atoi(argv[5]); if(argc>6)ZMIN=atoi(argv[6]); if(argc>7)CMIN=atoi(argv[7]); if(argc>8)NOFOLD=atoi(argv[8]); if(argc>9)NOSMALL=atoi(argv[9]);
  string start;
  { int L=1<<22; vector<char> t(L,0); long long p=L/2,lo=p,hi=p; int s=0;
    for(long long i=0;i<S0;i++){ int r=t[p]; t[p]=W[s][r]; p+=Mv[s][r]; s=S[s][r]; lo=min(lo,p);hi=max(hi,p);} 
    string l,r; for(long long q=lo;q<p;q++) l+=char('0'+t[q]); for(long long q=p+1;q<=hi;q++) r+=char('0'+t[q]);
    l=canon(l); r=canon(r); size_t a=0; while(a<l.size()&&l[a]=='0')a++; l=l.substr(a); while(!r.empty()&&r.back()=='0')r.pop_back();
    r=foldR(r); start=l+char('A'+s)+char('0'+t[p])+r; }
  fprintf(stderr,"start %s\n",show(start).c_str());
  unordered_map<string,int> seen; vector<string> cfg; vector<int> par; seen.reserve(1<<22);
  seen[start]=0; cfg.push_back(start); par.push_back(-1);
  auto add=[&](const string&c,int from){ auto it=seen.find(c); if(it==seen.end()){ seen.emplace(c,(int)cfg.size()); cfg.push_back(c); par.push_back(from);} };
  size_t maxlen=0;
  for(size_t n=0;n<cfg.size();n++){ string c=cfg[n]; size_t h=0; while(!(c[h]>='A'&&c[h]<='F'))h++; maxlen=max(maxlen,c.size());
    int s=c[h]-'A', r=c[h+1]-'0'; string l=c.substr(0,h), rt=c.substr(h+2);
    if(s==0&&r==1){ printf("HALT reached after %zu configs (T=%d)\n",n,T); vector<int> tr; for(int x=n;x>=0;x=par[x])tr.push_back(x); reverse(tr.begin(),tr.end()); printf("trace length %zu\n",tr.size());
       for(size_t i=tr.size()>(size_t)K?tr.size()-K:0;i<tr.size();i++) printf("  %s\n",show(cfg[tr[i]]).c_str()); return 1; }
    char w='0'+W[s][r]; char ns='A'+S[s][r];
    if(Mv[s][r]==1){ string nl=canon(l+w); size_t a=0; while(a<nl.size()&&nl[a]=='0')a++; nl=nl.substr(a);
      if(rt.empty()) add(nl+ns+'0',n);
      else if(rt[0]=='R'){ vector<string> alt; unrollR(alt); for(auto&a:alt) add(nl+ns+a,n); }
      else if(isP(rt[0])){ const char*wd=wordOf(rt[0]); string e=rep(wd,T); add(nl+ns+e+rt.substr(1),n); add(nl+ns+wd+rt,n); }
      else add(nl+ns+rt,n);
    } else { string nr=canon(string(1,w)+rt); while(!nr.empty()&&nr.back()=='0')nr.pop_back(); nr=foldR(nr);
      if(l.empty()) add(string(1,ns)+'0'+nr,n);
      else if(isP(l.back())){ const char*wd=wordOf(l.back()); string e=rep(wd,T); string l0=l.substr(0,l.size()-1);
          string a=l0+e; add(a.substr(0,a.size()-1)+ns+a.back()+nr,n); string b=l+wd; add(b.substr(0,b.size()-1)+ns+b.back()+nr,n); }
      else add(l.substr(0,l.size()-1)+ns+l.back()+nr,n);
    }
    if(n%2000000==0) fprintf(stderr,"%zu processed, %zu seen, maxlen %zu\n",n,cfg.size(),maxlen);
    if((long long)n>=MAXN){ printf("budget: %zu processed, %zu seen, maxlen %zu (T=%d)\n",n,cfg.size(),maxlen,T); for(size_t i=cfg.size()-5;i<cfg.size();i++) printf("  %s\n",show(cfg[i]).c_str());
      { size_t best=n; for(size_t i=n>200000?n-200000:0;i<cfg.size();i++) if(cfg[i].size()>cfg[best].size()) best=i; vector<int> tr; for(int x=best;x>=0;x=par[x])tr.push_back(x); reverse(tr.begin(),tr.end()); printf("trace to longest, length %zu\n",tr.size());
        for(size_t i=0;i<tr.size();i++){ const string&c=cfg[tr[i]]; size_t h=0; while(!(c[h]>='A'&&c[h]<='F'))h++; bool atR=(c.size()>h+2&&c[h+2]=='R'&&i>0&&cfg[tr[i-1]].size()>h+1); bool lend=(h==0); if((int)i>=getenv_lo&&(int)i<=getenv_hi|| i+1==tr.size()|| (c.size()==h+3&&c.back()=='R') || (lend&&c[0]=='B'&&c[1]=='0')) printf(" %zu: %s\n",i,show(c).c_str()); } }
      return 2; } }
  printf("CLOSED: %zu configs, T=%d, start step %lld, maxlen %zu\n",cfg.size(),T,S0,maxlen); return 0; }
