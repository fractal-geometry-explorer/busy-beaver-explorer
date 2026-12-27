// 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: an adversary for the group chain (py/unit_hostile.py), by beam search.
// The first tape is free: it may take any gap 3..M between its groups of size 1.  Each later generation reads the tape that
// the one before wrote.  Minimises 6*aa - (1+TH)*letters of the last generation; prints the supply 2*aa/letters of each.
//   g++ -O2 -o adv unit_adversary.cpp && ./adv GENERATIONS M BEAM ROUNDS TH [x prints the gaps, 'a' + gap]
//   ./adv 1 9 1000 400 .05   (0.32)      ./adv 2 7 16000 500 .12   (0.37, 15 min)      ./adv 3 6 8000 300 .22   (0.39)
#include <bits/stdc++.h>
using namespace std;
struct C{ string g; string q; int prev=1,rep=1,wait=0; int L=0,aa=0; }; // q: sizes waiting (gen>=1)
struct St{ C c[4]; int want=1; string tr; double sc=0; int gap=1<<20;};
int M,GEN;double TH;
static bool newg(St&s,int k){ C&c=s.c[k]; if(k==0){ if(s.want==0)return false; s.want--; c.g.push_back(s.want==0?2:8);return true;}
  if(c.q.empty())return false; c.g.push_back(c.q[0]*2); c.q.erase(0,1); return true;}
static void emit(St&s,int k,int z){ C&c=s.c[k]; c.L++; int u=4; if(z==c.prev){if(!c.aa)c.rep=c.wait?7:1;c.aa++;u=c.rep;c.rep=8-c.rep; if(k+1<GEN&&u==1&&c.wait){puts("pairing!");exit(1);}} c.prev=z;
  if(k+1<GEN){ if(!c.wait)c.wait=u; else { s.c[k+1].q.push_back(c.wait); c.wait=0; } } }
static bool roundf(St&s,int k){ vector<pair<int,int>> st; st.push_back({0,2}); string&G=s.c[k].g;
  while(!st.empty()){ int g=st.back().first,z=st.back().second;st.pop_back();
    while(1){
      if(g>=(int)G.size()){ if(z==2){ if(!newg(s,k))return false; G[g]|=1;z=0; } emit(s,k,z); break;}
      int b=G[g]>>1,h=G[g]&1;
      if(!h){ if(z==2){G[g]|=1;z=0;} g++;continue;}
      if(z==1){G[g]&=~1;z=2;g++;continue;}
      int r=z==2;
      if(b>1){ G[g]=(b-1)*2+r; st.push_back({g+1,2}); z=1;g++;continue;}
      G.erase(g,1); for(auto&q:st)if(q.first>g)q.first--;
      st.push_back({g,r?2:0}); z=1;
    }}
  return true;}
int main(int c,char**v){ GEN=atoi(v[1]);M=atoi(v[2]);int K=atoi(v[3]),R=atoi(v[4]);TH=atof(v[5]);
  vector<St> B(1);
  for(int n=1;n<=R;n++){ vector<St> N;
    for(auto&s:B){ vector<St> todo{s}; while(!todo.empty()){ St t=todo.back();todo.pop_back(); St u=t;
        if(roundf(u,0)){
          for(int k=1;k<GEN;k++) while(u.c[k].q.size()){ St y=u; if(!roundf(y,k))break; u=y; }
          C&l=u.c[GEN-1]; u.sc=6.0*l.aa-(1+TH)*l.L; N.push_back(u);continue;}
        int k=t.want; for(int i=0;i<k;i++){t.want--;t.c[0].g.push_back(t.want==0?2:8);}
        for(int w=3;w<=M;w++){St x=t;x.want=w;x.tr+=char('a'+w);todo.push_back(x);} } }
    vector<int> I(N.size());iota(I.begin(),I.end(),0);sort(I.begin(),I.end(),[&](int a,int b){return N[a].sc<N[b].sc;});
    unordered_set<string> S; vector<St> Q; for(int i:I){ St&s=N[i]; string k=char(100+s.want)+string("");for(int j=0;j<GEN;j++)k+=s.c[j].g+"|"+s.c[j].q+char(1+s.c[j].prev)+char(1+s.c[j].rep)+char(1+s.c[j].wait);
      if(S.insert(k).second){Q.push_back(s); if((int)Q.size()>=K)break;} }
    B.swap(Q);
    if(n%(R/4)==0){ printf("GEN %d M %d K %d th %.2f n %d score %.1f supply by generation",GEN,M,K,TH,n,B[0].sc); for(int j=0;j<GEN;j++)printf(" %.4f",2.0*B[0].c[j].aa/B[0].c[j].L); printf(" letters %d\n",B[0].c[GEN-1].L);fflush(stdout);}
  }
  if(c>6)cout<<B[0].tr<<endl;}
