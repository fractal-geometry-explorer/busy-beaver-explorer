// after_break_chk.cpp: the partner's literal list step (lit::astep, c/lit.h in the partner's folder) run from a saved
// list state, compared with later saved states by their tapes.
//   after_break_chk S0.bin S1.bin S2.bin ...   (files written by after_break.cpp)
// Prints the list state after each of 8 list steps and says when its tape is the tape of one of the later files.
// Build: g++ -O3 -o after_break_chk after_break_chk.cpp
#include "../../1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/lit.h"
using namespace std;
int main(int argc,char**argv){ lit::AS a; long long ls; lit::loadState(argv[1],a,ls); vector<pair<lit::L,lit::L>> tgt;
  for(int i=2;i<argc;i++){ lit::AS b; lit::loadState(argv[i],b,ls); lit::L l,r; lit::cfg(b,l,r); tgt.push_back({l,r}); }
  for(int k=0;k<=8;k++){ lit::L l,r; lit::cfg(a,l,r); for(size_t i=0;i<tgt.size();i++) if(tgt[i].first==l&&tgt[i].second==r) printf("after %d list steps: the tape of %s\n",k,argv[2+i]);
    printf("  step %d: kind %d |w| %zu |O| %zu |s| %zu p %d r %d hasZ %d\n",k,a.kind,a.w.size(),a.O.size(),a.s.size(),(int)a.p,(int)a.r,(int)a.hasZ);
    lit::AS b; string why; if(!lit::astep(a,b,why)){ printf("astep none: %s\n",why.c_str()); break; } a=b; }
  return 0; }
