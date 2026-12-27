// Shared by pullback.cpp, twogroups.cpp and feed.cpp: the configurations of a group of M units that may collide in every
// way, and what one visit of the head does to them (as in groups4.cpp; Group::need fills in the visits of new ones).
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8; typedef unsigned __int128 K;
static const int W_[6][2]={{1,0},{1,0},{0,0},{1,0},{1,-1},{0,1}}, M_[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}}, N_[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static const int PS[4]={0,0,1,3}, PB[4]={1,0,1,0};
struct Out{ int kind; string cells, raw; int side, dx, ph; };      // kind 0 halt, 1 fine, 2 trouble; ph = exit phase relative to old first cell
static thread_local u8 t[4096];
static string canon(const string&s,int&dx0){ // shorten long alternating stretches; dx0 unchanged (first cell kept)
  string r; size_t i=0; while(i<s.size()){ size_t j=i; while(j+1<s.size()&&s[j+1]!=s[j]) j++; size_t len=j-i+1; // maximal alternating run i..j
      size_t keep=len; if(len>=48) keep=44+len%4; r.append(s,i,keep); i=j+1; } return r; }
static Out visit(const string&c,int side,int idx){ // side 0: head on the left, arrives with phase index idx; 1: from the right
  const int P=200; int n=c.size(), lo=P, hi=P+n-1, A=P-160, B=hi+160; for(int i=0;i<n;i++) t[P+i]=c[i];
  for(int x=lo-1;x>=A;x--) t[x]=1-t[x+1]; for(int x=hi+1;x<=B;x++) t[x]=1-t[x-1];
  int p,s,mn,mx; if(side==0){ p=lo-1; s=PS[idx]; for(int x=A;x<p;x++) t[x]^=1; } else { p=hi+1; s=t[p]?2:1; for(int x=p+1;x<=B;x++) t[x]^=1; }
  mn=side==0?lo-1:lo; mx=side==0?hi:hi+1; mn=min(mn,lo); mx=max(mx,hi); Out o; long steps=0;
  // mn..mx: beyond them the tape is untouched background
  while(true){ int b=t[p];
    if(p<=mn-1&&((s==2&&b==1)||(s==1&&b==0))){ o.side=0; break; }
    if(p>=mx+1){ int k=-1; for(int q=0;q<4;q++) if(PS[q]==s&&PB[q]==b) k=q; if(k>=0){ o.side=1; o.ph=((k-(p-P))%4+4)%4; break; } }
    int w=N_[s][b]; if(w<0){ o.kind=0; return o; } t[p]=W_[s][b]; mn=min(mn,p); mx=max(mx,p); p+=M_[s][b]; s=w; if(p<=A+2||p>=B-2||++steps>50000000){ o.kind=2; return o; } }
  if(o.side==0) for(int x=A;x<=p;x++) t[x]^=1; else for(int x=p;x<=B;x++) t[x]^=1;     // the head goes on and complements the outside
  int f=-1,l=-1; for(int x=A+1;x<B-1;x++) if(t[x]==t[x+1]){ if(f<0) f=x; l=x+1; }
  // the arrival side far out was complemented once more: a wall there would show at the border only
  o.kind=1; if(f<0){ o.cells=""; o.dx=0; return o; }
  string r((char*)t+f,(char*)t+l+1); o.dx=(((f-P)%4)+4)%4; int z=0; o.raw=r; o.cells=canon(r,z); return o; }
struct H{ size_t operator()(const K&k)const{ return (size_t)(k>>64)^(size_t)k; } };
static K key(const string&c,int side){ uint64_t a=1469598103934665603ULL+side,b=88172645463325252ULL*(side+3); for(u8 x:c){ a=(a^(x+2))*1099511628211ULL; a^=a>>29; b=(b+x+1)*0x9E3779B97F4A7C15ULL; b^=b>>31; } return (K)a<<64|b; }
struct Store{ vector<K> keys; vector<uint32_t> tab; vector<u8> bits; vector<uint64_t> off; vector<uint16_t> len; size_t mask;
  Store(){ tab.assign(1<<20,0); mask=tab.size()-1; }
  uint32_t get(const string&c,int side,K k){ size_t h=(size_t)(k>>64)*0x9E3779B97F4A7C15ULL>>7&mask; while(tab[h]){ if(keys[tab[h]-1]==k) return tab[h]-1; h=(h+1)&mask; }
    uint32_t n=keys.size(); keys.push_back(k); off.push_back(bits.size()); len.push_back(c.size()*2+side); for(size_t i=0;i<c.size();i+=8){ u8 b=0; for(size_t j=i;j<min(i+8,c.size());j++) b|=c[j]<<(j-i); bits.push_back(b); } tab[h]=n+1;
    if((size_t)n*2>mask){ tab.assign(tab.size()*2,0); mask=tab.size()-1; for(uint32_t q=0;q<keys.size();q++){ size_t g=(size_t)(keys[q]>>64)*0x9E3779B97F4A7C15ULL>>7&mask; while(tab[g]) g=(g+1)&mask; tab[g]=q+1; } } return n; }
  size_t size()const{ return keys.size(); } int side(uint32_t i)const{ return len[i]&1; }
  string cells(uint32_t i)const{ int n=len[i]/2; string c(n,0); for(int j=0;j<n;j++) c[j]=bits[off[i]+j/8]>>(j%8)&1; return c; } };
struct E2{ int nx[2]; u8 idx[2],dx[2],ph[2]; int eps; short ne; char done; };
struct Group{ int M,only; vector<uint32_t> starts; Store S; vector<E2> e; vector<uint32_t> EP; size_t tr=0;
  uint32_t get(const string&a,int b){ return S.get(a,b,key(a,b)); }
  void init(const vector<pair<string,int>>&U){ function<void(int,string)> rec=[&](int i,string a){ if(i==M){ int z=0; starts.push_back(get(canon(a,z),only)); return; }
      for(auto&u:U) if(u.second==only){ if(i==0){ rec(1,u.first); continue; } for(int g=44;g<48;g++){ string b=a; for(int q=0;q<g;q++) b.push_back(1-b.back()); if(b.back()==u.first[0]) continue; rec(i+1,b+u.first);} } };
    rec(0,""); sort(starts.begin(),starts.end()); starts.erase(unique(starts.begin(),starts.end()),starts.end()); }
  void need(vector<uint32_t>&nd){ struct R1{ E2 e; string out[2]; K k[2]; vector<pair<string,K>> up; int sd[2],kind[2]; }; vector<R1> rr(nd.size());
    #pragma omp parallel for schedule(dynamic,300)
    for(size_t z=0;z<nd.size();z++){ uint32_t i=nd[z]; R1&r=rr[z]; string a=S.cells(i); int sd3=S.side(i); r.e.nx[0]=r.e.nx[1]=-1; r.kind[0]=r.kind[1]=-1; r.e.idx[0]=r.e.idx[1]=r.e.dx[0]=r.e.dx[1]=r.e.ph[0]=r.e.ph[1]=0;
      if(a.size()){ int m=sd3==0?2:1,h=1-a[0]; for(int q=0;q<m;q++){ int k=sd3==0?(h?2*q:2*q+1):0; Out o=visit(a,sd3,k); r.e.idx[q]=k; r.kind[q]=o.kind; if(o.kind==1){ r.e.dx[q]=o.dx; r.e.ph[q]=o.ph; r.out[q]=o.cells; r.sd[q]=o.side; r.k[q]=key(o.cells,o.side); } }
        for(size_t x=0;x<a.size();){ size_t y=x; while(y+1<a.size()&&a[y+1]!=a[y]) y++; size_t L=y-x+1; if(L>=28&&L<44){ string b=a.substr(0,x); for(size_t q=0;q<L+4;q++) b.push_back(q%2?1-a[x]:a[x]); b+=a.substr(y+1); r.up.push_back({b,key(b,sd3)}); } x=y+1; } } }
    for(size_t z=0;z<nd.size();z++){ R1&r=rr[z]; int sd3=S.side(nd[z]); for(int q=0;q<2;q++){ if(r.kind[q]==0) r.e.nx[q]=-2; else if(r.kind[q]==2){ r.e.nx[q]=-3; tr++; } else if(r.kind[q]==1) r.e.nx[q]=S.get(r.out[q],r.sd[q],r.k[q]); }
      r.e.eps=EP.size(); r.e.ne=r.up.size(); for(auto&u:r.up) EP.push_back(S.get(u.first,sd3,u.second)); r.e.done=1; e[nd[z]]=r.e; } } };
