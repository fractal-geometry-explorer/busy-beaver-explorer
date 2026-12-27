// Random rows with one close pair in front of a right end of the real run, on the plain machine.
// A row: blank, 42 or more alternating cells, up to K1 units (40 to 239 free cells after each), two units with 4 to 15 free
// cells between them, up to K2 units, a right end from ends.txt, blank.  Units: those of units.txt with 5 cells or more.
// The machine starts in state A on the blank cell before the row (as tenunits.py) and runs LIMIT steps.
// usage: pairend units.txt ends.txt ROWS SEED LIMIT K1 K2 [PAIRS]        pairend tape.txt - 0 0 LIMIT 0 0 tape   (one given tape)
// PAIRS (default 1): that many close pairs, each followed by up to K2 units
// build: g++ -O3 -march=native -o pairend pairend.cpp
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const char*M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB"; int W[6][2],D[6][2],S[6][2];
// run: 1 halt, 0 still running, 2 and 3: off the tape on the left or right
int run(const vector<char>&row,ll limit,ll&n){ int side=300000; vector<char> t(side,0); t.insert(t.end(),row.begin(),row.end()); t.resize(t.size()+side,0);
  ll x=side-1; int s=0; n=0; while(n<limit){ if(x<0) return 2; if(x>=(ll)t.size()) return 3; int b=t[x]; if(S[s][b]<0) return 1; t[x]=W[s][b]; x+=D[s][b]; s=S[s][b]; n++; } return 0; }
int main(int c,char**v){ for(int i=0;i<6;i++) for(int r=0;r<2;r++){ const char*t=M+7*i+3*r; W[i][r]=t[0]=='1'; D[i][r]=t[1]=='R'?1:-1; S[i][r]=t[2]=='-'?-1:t[2]-'A'; }
  if(c>8&&!strcmp(v[8],"tape")){ ifstream f(v[1]); string b; f>>b; vector<char> r; for(char x:b) r.push_back(x-'0'); ll n; int k=run(r,atoll(v[5]),n); printf("result %d steps %lld\n",k,n); return 0; }
  ifstream f(v[1]),fe(v[2]); vector<string> A,E; string s,l; while(getline(f,l)){ stringstream q(l); q>>s; if(s.size()>=5) A.push_back(s); } while(fe>>s) E.push_back(s);
  ll rows=atoll(v[3]),limit=atoll(v[5]),halts=0,out=0,outr=0; mt19937_64 r(atoll(v[4])); int K1=atoi(v[6]),K2=atoi(v[7]),NP=c>8?atoi(v[8]):1; auto rnd=[&](int n){ return (int)(r()%n); };
  for(ll t=0;t<rows;t++){ vector<char> a; int bit=1; auto alt=[&](int n){ while(n--){ a.push_back(bit); bit^=1; } }; alt(42+4*rnd(10));
    auto put=[&](const string&x){ if(x[0]-'0'!=bit) alt(1); for(char y:x) a.push_back(y-'0'); bit=1-(x.back()-'0'); }; string d;
    int k1=rnd(K1+1); for(int i=0;i<k1;i++){ string x=A[rnd(A.size())]; put(x); int g=40+rnd(200); alt(g); d+=x+" "+to_string(g)+" "; }
    for(int pp=0;pp<NP;pp++){ string x=A[rnd(A.size())],y=A[rnd(A.size())]; put(x); int g=4+rnd(12); alt(g); put(y); int g2=40+rnd(200); alt(g2); d+="["+x+" "+to_string(g)+" "+y+"] "+to_string(g2)+" ";
      int k2=rnd(K2+1); for(int i=0;i<k2;i++){ string x=A[rnd(A.size())]; put(x); int g=40+rnd(200); alt(g); d+=x+" "+to_string(g)+" "; } }
    string e=E[rnd(E.size())]; put(e); d+=e; ll n; int k=run(a,limit,n); if(k==1){ halts++; if(halts<=5) printf("HALT after %lld steps: %s\n",n,d.c_str()); } if(k==2) out++; if(k==3) outr++; }
  printf("rows %lld, halts %lld, ran off left %lld right %lld\n",rows,halts,out,outr); }
