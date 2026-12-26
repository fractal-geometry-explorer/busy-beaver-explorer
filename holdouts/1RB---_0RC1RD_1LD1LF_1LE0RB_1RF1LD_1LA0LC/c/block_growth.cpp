// blocks b = value (odd block length). exact map from the README; report max interior block, longest interior row of 1s, dips
#include <bits/stdc++.h>
using namespace std; typedef long L;
int main(int c,char**v){ L N=atol(v[1]); vector<L> w={1,1,7,7,7}; L T=1; map<L,L> dip,mb,mr; L MB=0,MR=0; 
 for(L s=1;s<=N;s++){ vector<L> r; vector<char> mg; // right
  size_t i=0; // reading w; a row of n>=0 single 1s before a block -> 2n+3 merged, then block's own m-1 ones
  L n=0; vector<L> out; 
  for(L b:w){ if(b==1) n++; else { out.push_back(2*n+3); L m=(b-1)/2; for(L k=0;k<m-1;k++) out.push_back(1); n=0; } }
  // w has no trailing 1s (they are in T)
  vector<L> st(0); L base=T+2, lo=base; // virtual ones below st
  auto pop=[&]()->L{ if(st.size()){L x=st.back();st.pop_back();return x;} base--; lo=min(lo,base); if(base<0){puts("EMPTY");exit(0);} return 1; };
  bool merge=true; for(int j=(int)out.size()-1;j>=0;j--){ L q=(out[j]-1)/2; if(merge){ L sum=2*q+2; for(L k=0;k<=q;k++) sum+=pop()+1; st.push_back(sum);} else { L x=pop(); st.push_back(x-1); for(L k=0;k<=q;k++) st.push_back(1);} merge=!merge; }
  if(!merge) st.back()+=1;
  reverse(st.begin(),st.end()); 
  // trailing ones of st join the reserve
  while(st.size()&&st.back()==1){st.pop_back();base++;}
  dip[T+2-lo]++; w=st; T=base;
  if(s<=5&&c>2){ for(L x:w) printf("%ld ",x); printf("| %ld\n",T);} 
  L m=0,run=0; L mr=0; for(L x:w){ m=max(m,x); if(x==1){run++;mr=max(mr,run);} else run=0; } if(m>MB){MB=m;printf("sweep %ld max block %ld\n",s,m);} if(mr>MR){MR=mr;printf("sweep %ld max row of ones %ld\n",s,mr);} if((s&(s-1))==0) printf("sweep %ld blocks %zu reserve %ld\n",s,w.size(),T); }
 for(auto&p:dip) printf("dip %ld: %ld\n",p.first,p.second); }
