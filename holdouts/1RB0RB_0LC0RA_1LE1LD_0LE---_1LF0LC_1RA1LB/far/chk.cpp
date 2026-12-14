// Run busycoq's FAR closure (tools/far/farclosure.h) on a .dfa table: chk TABLE.dfa [max events]. status 0 = closed, 1 = halt reached.
#include "../../../tools/far/farclosure.h"
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char m[100]; int mir,n; fscanf(f,"%s %d %d",m,&mir,&n);
  std::vector<std::array<long long,2>> T(n); for(int i=0;i<n;i++) fscanf(f,"%lld %lld",&T[i][0],&T[i][1]);
  FarTM tm=far_parse(m,mir); long long cnt=n;
  auto delta=[&](long long r,int b)->long long{ return T[r][b]; };
  FarResult R=far_closure(tm,delta,atoll(argc>2?argv[2]:"50000000"),1000000,&cnt);
  printf("%s status=%d events=%lld\n",m,R.status,R.events);
}
