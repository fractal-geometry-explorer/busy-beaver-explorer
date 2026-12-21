#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int argc,char**argv){ ll N=atoll(argv[1]);
 const char* tb[6][2]={{"1RB","0LA"},{"1RC","---"},{"0LD","1RD"},{"0RB","0RE"},{"0RF","0LD"},{"1LF","0LA"}};
 vector<int> Lc,Rc; int head=0,q=0; map<int,int> mx; // wall -> max digit tokens
 for(ll i=0;i<N;i++){
  if(i%20011==0){ // tokenize left
    vector<int> tk; int run=0; vector<int> T=Lc; T.push_back(head); for(int k=Rc.size()-1;k>=0;k--) T.push_back(Rc[k]); for(int c:T){ if(c==1) run++; else {tk.push_back(run); run=0;} }
    // skip leading zeros
    size_t j=0; while(j<tk.size()&&tk[j]==0) j++;
    // trail blocks: big, 2
    int post=0; while(j+1<tk.size() && tk[j]>=2 && tk[j+1]==2 && j+2<tk.size() && tk[j+2]>=2){ j+=2; post=1; }
    if(post && j+2<tk.size() && tk[j+1]==0 && (tk[j+2]==3||tk[j+2]==4)){ int w=tk[j]; int e=tk.size(); while(e>0&&tk[e-1]==0) e--; int d=e-(j+3); if(w<200){ mx[w]=max(mx[w],d);} }
  }
  const char* x=tb[q][head]; if(x[0]=='-') break; int w=x[0]-'0';
  if(x[1]=='R'){ Lc.push_back(w); if(Rc.empty()) head=0; else {head=Rc.back(); Rc.pop_back();} }
  else { Rc.push_back(w); if(Lc.empty()) head=0; else {head=Lc.back(); Lc.pop_back();} }
  q=x[2]-'A'; }
 for(auto&p:mx) printf("%d:%d ",p.first,p.second); printf("\n"); }
