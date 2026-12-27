// Writes grams.txt: every pattern of 2 to 6 neighbouring entries in the first N trips of the blank-tape run (^ before the
// word, $ after it). g++ -O2 -std=c++17 -pthread -o patterns patterns.cpp ; ./patterns 60000 > grams.txt   (45 s)
#define main main0
#include "trips.cpp"
#undef main
#include <set>
#include <algorithm>
int main(int ac,char**av){Word w;w.set(2,"13");std::set<string> G[7];long N=atol(av[1]);long last[7]={0};int mx=0;
 // only the rewritten front part changes: scan out plus 8 entries
 for(long t=0;t<N;t++){string s="^^^^^^";s+=char('0'+w.c);size_t m=t<200?w.st.size():std::min(w.st.size(),w.out.size()+8);for(size_t i=0;i<m;i++)s+=char('0'+w.get(i));if(m==w.st.size())s+='$';
  for(int k=2;k<=6;k++)for(size_t i=6-(k-1);i+k<=s.size();i++)if(G[k].insert(s.substr(i,k)).second)last[k]=t;
  if(!w.trip())return 1;}
 for(int k=2;k<=6;k++)fprintf(stderr,"k=%d grams %zu last new at trip %ld\n",k,G[k].size(),last[k]);
 for(int k=2;k<=6;k++)for(auto&g:G[k])printf("%d %s\n",k,g.c_str());}
