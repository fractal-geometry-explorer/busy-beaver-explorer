// Makes a target file smaller without changing its words: merges states with the same futures, then with the same pasts, and
// so on, PASSES times. States are compared by 64-bit hashes.
// usage: shrink in.txt out.txt PASSES     build: g++ -O3 -march=native -fopenmp -o shrink shrink.cpp
#include <bits/stdc++.h>
using namespace std; struct E{ uint32_t a,b; uint8_t l; bool operator<(const E&o)const{ return tie(a,b,l)<tie(o.a,o.b,o.l);} bool operator==(const E&o)const{ return a==o.a&&b==o.b&&l==o.l; } };
static inline uint64_t mx(uint64_t h){ h^=h>>30; h*=0xBF58476D1CE4E5B9ULL; h^=h>>27; h*=0x94D049BB133111EBULL; return h^h>>31; }
int main(int c,char**v){ if(c<4) return 1; FILE*f=fopen(v[1],"r"); int m; if(!f||fscanf(f,"%d",&m)!=1){ puts("cannot read the target file"); return 1; } vector<E> e; vector<int> st; char b[100]; while(fgets(b,100,f)){ int x,y,l; if(b[0]=='s'){ sscanf(b+1,"%d",&x); st.push_back(x);} else if(b[0]=='h'){ sscanf(b+1,"%d %d",&x,&l); e.push_back({(uint32_t)x,(uint32_t)m,(uint8_t)l}); } else if(b[0]=='e'){ sscanf(b+1,"%d %d %d",&x,&l,&y); e.push_back({(uint32_t)x,(uint32_t)y,(uint8_t)l}); } }
  int n=m+2,F=m,S=m+1; for(int z:st) e.push_back({(uint32_t)S,(uint32_t)z,4}); auto t0=time(0); int P=atoi(v[3]);
  for(int pass=0;pass<P;pass++){ bool rev=pass&1; if(rev) for(auto&t:e) swap(t.a,t.b); sort(e.begin(),e.end()); e.erase(unique(e.begin(),e.end()),e.end()); vector<size_t> at(n+1,0); for(auto&t:e) at[t.a+1]++; for(int i=0;i<n;i++) at[i+1]+=at[i];
    vector<uint64_t> cl(n,mx(1)),nw(n); cl[S]=mx(2); cl[F]=mx(3); size_t k=0; int it=0; vector<uint64_t> so;
    while(true){ it++;
      #pragma omp parallel
      { vector<uint64_t> s;
      #pragma omp for schedule(static,4096)
      for(int i=0;i<n;i++){ s.clear(); for(size_t z=at[i];z<at[i+1];z++){ uint64_t d=cl[e[z].b]; if(e[z].l==4&&d==cl[i]) continue; s.push_back(mx(d+e[z].l+1)); } sort(s.begin(),s.end()); s.erase(unique(s.begin(),s.end()),s.end()); uint64_t h=mx(cl[i]^0x1234567); for(auto x:s) h=mx(h*31+x); nw[i]=h; } }
      cl.swap(nw); so=cl; sort(so.begin(),so.end()); so.erase(unique(so.begin(),so.end()),so.end()); if(so.size()==k) break; k=so.size(); if(it%20==0){ fprintf(stderr,"pass %d round %d classes %zu %ld s\n",pass,it,k,(long)(time(0)-t0)); } }
    auto id=[&](int i){ return (uint32_t)(lower_bound(so.begin(),so.end(),cl[i])-so.begin()); }; vector<uint32_t> ix(n); 
    #pragma omp parallel for
    for(int i=0;i<n;i++) ix[i]=id(i);
    vector<E> ne; ne.reserve(e.size()); for(auto&t:e){ uint32_t a=ix[t.a],b=ix[t.b]; if(t.l==4&&a==b) continue; if(rev) swap(a,b); ne.push_back({a,b,t.l}); } S=ix[S]; F=ix[F]; n=k; sort(ne.begin(),ne.end()); ne.erase(unique(ne.begin(),ne.end()),ne.end()); e.swap(ne); printf("pass %d: %d states, %zu steps, %ld s\n",pass,n,e.size(),(long)(time(0)-t0)); fflush(stdout); }
  vector<int> id(n); for(int i=0,k=0;i<n;i++) id[i]=i==F?n-1:k++; FILE*o=fopen(v[2],"w"); fprintf(o,"%d\ns %d\n",n-1,id[S]); for(auto&t:e) if((int)t.b==F) fprintf(o,"h %d %d\n",id[t.a],t.l); else fprintf(o,"e %d %d %d\n",id[t.a],t.l,id[t.b]); fclose(o); }
