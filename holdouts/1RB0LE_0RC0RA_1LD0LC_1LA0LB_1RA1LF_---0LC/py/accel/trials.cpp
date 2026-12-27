// How often does a level end with a halt instead of an S event?  Trials of the jump map J on short left regions P.
//
// Follows J from each P until a jump halts or comes back out in state B (then the S event is run as well), and counts the ends.
//   trials random LEN SECONDS SEED     P = random odd runs of 1s (at most 11 long) separated by single 0s, about LEN cells
//   trials pieces LEN SECONDS P*.txt   P = the first cells of the given regions, cut behind a 0: LEN to LEN+49 cells
// A trial that takes longer than 3 s is counted as unfinished.
#define main jhunt_main
#include "jhunt.cpp"
#undef main

string trial(string P){
  double t0=now(); int room=64; for(auto&m:memo) unordered_map<string,Res>().swap(m); memobytes=0;
  while(1){
    timeup=false; deadline=t0+3; int levels=1; while((L0<<(levels-1)) < (int)P.size()+room) levels++;
    Res r=G(levels-1,string((L0<<(levels-1))-P.size(),'0')+P); size_t p=r.x.find('1'); P= p==string::npos? "": r.x.substr(p);
    if(r.st==EXIT){ if(r.c==0) room*=2; if(room>4096) return "unfinished"; continue; }   // a jump past the window: widen it
    if(r.st==TIMEOUT) return "unfinished";
    if(r.st==HALT) return "halt";
    string blocks,L,info; for(int i=0;i<20;i++) blocks+="111111111010";
    int a=sevent(P+blocks+"1111101010",9,4,1000,L,info);
    return a==1? "halt": a==0? "S event": "S event not followed to its end";
  }
}
int main(int argc,char**argv){
  if(argc<5){ fprintf(stderr,"see the comment at the top\n"); return 2; }
  const char*M="1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC";
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*g=M+7*s+3*r; if(g[0]=='-'){NS[s][r]=-1;continue;} W[s][r]=g[0]-'0';D[s][r]=g[1]=='R'?1:-1;NS[s][r]=g[2]-'A';}
  memocap=1500000000; int len=atoi(argv[2]); double end=now()+atof(argv[3]); map<string,int> count;
  if(!strcmp(argv[1],"random")){
    mt19937 g(atoi(argv[4]));
    while(now()<end){ string P; while((int)P.size()<len) P+=string(g()%2? 2*(g()%3)+1: 2*(g()%6)+1,'1')+"0"; count[trial(P)]++; }
  } else {
    set<string> todo; for(int i=4;i<argc;i++){ ifstream in(argv[i]); string P; in>>P; for(int n=len;n<len+50&&n<=(int)P.size();n++) if(P[n-1]=='0') todo.insert(P.substr(0,n)); }
    for(auto&P:todo) if(now()<end) count[trial(P)]++;
  }
  for(auto&c:count) printf("%s: %d\n",c.first.c_str(),c.second);
}
