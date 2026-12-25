// Reads a tape met with the head on the left (cells from the first wall to the last) as a row of units, from left to right.
#include <bits/stdc++.h>
using namespace std;
struct Unit{ int kind,mid,gap; };                                    // kind 2, 4: 111 (01) and 2 or 4 zeros; 1, 0, 3: lone 11, 00, 0000
static vector<Unit> units(const string&w){ vector<int> W; for(size_t i=0;i+1<w.size();i++) if(w[i]==w[i+1]) W.push_back(i);
  vector<Unit> r; int end=-1; auto put=[&](int k,int m,int a,int e){ r.push_back({k,m,a-end-1}); end=e; };
  for(size_t i=0;i<W.size();){ int p=W[i]; auto triple=[&](size_t j){ return j+2<W.size()&&W[j+1]==W[j]+1&&W[j+2]==W[j]+2&&!w[W[j]]; };
    if(w[p]&&i+2<W.size()&&W[i+1]==p+1&&!w[W[i+2]]){ int q=W[i+2]; bool f=triple(i+2); put(f?4:2,q-p-3,p,q+(f?3:1)); i+=f?5:3; }
    else if(triple(i)){ put(3,0,p,p+3); i+=3; } else { put(w[p]?1:0,0,p,p+1); i++; } }
  return r; }
