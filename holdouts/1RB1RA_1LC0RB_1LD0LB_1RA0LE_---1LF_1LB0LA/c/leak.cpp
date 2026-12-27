// Search from the stack 1^14 for toss sequences (z mod 4 of each phase, 1 or 3) that halt.  It always continues
// from a kind of stack (the last R runs, 1s modulo 6, 0s modulo 2) seen for the first time, favouring stacks with
// inner blocks of 1s that are not multiples of 6.  usage: g++ -O3 -o leak leak.cpp && ./leak SECONDS SEED R
// SECONDS 50 with (SEED, R) = (1,5) (2,7) (3,9) (4,11) gave halts after 224, 227, 247 and 220 phases.
// stack machine: P = cells left of the zero block, last = nearest. phase(r3): returns 0 halt,1 ok,2 weird
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef string S;
static const int Wr[6][2]={{1,1},{1,0},{1,0},{1,0},{-1,1},{1,0}}, Mv[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{0,-1},{-1,-1}}, Q[6][2]={{1,0},{2,1},{3,1},{0,4},{-1,5},{1,0}};
struct Ph{ S P; S u; ll steps=0; int c=0; size_t low=0; int cross=0;
 int run(bool r3){ // u is right part, u.back() nearest to the head
  c=19; u=r3?S("0110"):S("110110"); reverse(u.begin(),u.end()); char a=P.back(); P.pop_back(); u.push_back(a); int q=r3?1:3; low=P.size(); cross=0;
  for(;;){ // head reads u.back(), or block if empty
   if(u.empty()){ if(q==1){ while(P.size()&&P.back()==0+'0'){P.pop_back();c++;} return 1; } if(q!=0)return 2; cross++; int e=0; while(P.size()&&P.back()=='1'){P.pop_back();e++;} low=min(low,P.size()); int t=c+e; if(t<6)return 2; if(t%2)P.push_back('1'); c=2*(t/2)-1; u="011"; q=5; continue; }
   int s=u.back()-'0'; u.pop_back(); if(Wr[q][s]<0)return 0; char w='0'+Wr[q][s]; if(Mv[q][s]>0){ P.push_back(w); if(P.size()==1&&w=='0')P.pop_back(); } else { u.push_back(w); char l='0'; if(P.size()){l=P.back();P.pop_back();} u.push_back(l); low=min(low,P.size()); } q=Q[q][s]; steps++; } } };
string rle(const S&P){ string o; for(size_t i=0;i<P.size();){ size_t e=i; while(e<P.size()&&P[e]==P[i])e++; o+=S(1,P[i])+"^"+to_string(e-i)+" "; i=e; } return o; }
// search from the true start, always continuing from kinds of stacks seen least; args secs seed runs
struct Nx{S p;int par;char l;}; 
int main(int c,char**v){ double Tm=atof(v[1]); mt19937_64 g(atoi(v[2])); int R=atoi(v[3]); vector<Nx> a; a.push_back({S(14,'1'),-1,0}); unordered_map<S,int> seen; vector<vector<int>> bk; unordered_map<S,int> bid; auto t0=chrono::steady_clock::now(); ll n=0,defects=0; int show=0;
 auto runs=[&](const S&p,vector<int>&r){ r.clear(); int k=p.size(); while(k>0&&(int)r.size()<R){int e=k;while(e>0&&p[e-1]==p[k-1])e--;r.push_back(k-e);k=e;} return k==0; };
 auto add=[&](int id){ vector<int> r; bool bot=runs(a[id].p,r); S key,sig; int df=0; for(size_t i=0;i<r.size();i++){ int L=r[i]; bool one=i%2==0; int kk= one?(L<=12?L:100+L%6):(L<=6?L:100+L%2); if(i==0)kk=L%2+(L<6?10+L:0); bool inner=one&&i>0&&i+1<r.size(); int m= one?(inner?L%6:L%2):L%2; if(inner&&(L%6)&&!(L%2)&&r[i-1]%2==0&&r[i+1]%2==0)df+=3; else if(m)df+=1; key+=char(33+kk%200); if(m||(one&&L<6))sig+=S(1,char('a'+min((int)i,8)))+char('0'+m); } if(bot)key+='#'; if(!seen.emplace(key,id).second)return; S b=df?sig+(df>=3?"!":""):"none"; auto z=bid.emplace(b,(int)bk.size()); if(z.second){bk.push_back({});} bk[z.first->second].push_back(id); };
 add(0); while(true){ if(!(n&1023)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>Tm)break; auto&B=bk[g()%bk.size()]; int id= g()%2?B[B.size()-1-g()%min<size_t>(B.size(),30)]:B[g()%B.size()]; int par=id; Ph x; x.P=a[id].p; int len=1+g()%(1<<(g()%6)); vector<pair<S,char>> st; for(int k=0;k<len;k++){ bool r3=g()&1; int r=x.run(r3); n++; if(r==0){ S w(1,r3?'3':'1'); for(int j=k;j-->0;)w=S(1,st[j].second)+w; for(int j=par;j>0;j=a[j].par)w=S(1,a[j].l)+w; printf("HALT after %zu letters: %s\n",w.size(),w.c_str()); return 0; } if(r!=1||x.P.empty()||x.P.size()>500)break; st.push_back({x.P,r3?'3':'1'}); } int pp=par; size_t base=a.size(); int keep=0; for(auto&e:st){ a.push_back({e.first,pp,e.second}); size_t b4=seen.size(); add(a.size()-1); pp=a.size()-1; if(seen.size()!=b4)keep=a.size()-base; } a.resize(base+keep); }
 printf("no halt: phases %lld kinds %zu buckets %zu\n",n,seen.size(),bk.size()); int t=0; for(auto&e:bid)if(e.first.size()&&e.first.back()=='!'&&t++<6)printf(" %s: %s\n",e.first.c_str(),rle(a[bk[e.second][0]].p).c_str()); }
