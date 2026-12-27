// latreal M START ROUNDS : lattice length at every edge visit of a real run: smallest value and largest total loss (written separately from foq.cpp)
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <string>
#include <map>
#include <algorithm>
int main(int c,char**v){std::string m=v[1],L="10111011010111011101100";std::deque<char> tape(1,'0');size_t pos=0;char st=v[2][0];int R=atoi(v[3]),r=0;long best=0,loss=0,minF=1L<<40,last=0;std::map<long,int> res;bool fresh=false;
 for(;;){if(st=='E'&&pos==0&&fresh){r++;size_t i=2;while(i<tape.size()&&tape[i]==L[(i-2)%23])i++;long F=i-2;if(r>=30){minF=std::min(minF,F);loss=std::max(loss,best-F);best=std::max(best,F);res[F%23]++;}last=F;if(r==R)break;}
  fresh=false;const char*t=m.c_str()+(st-'A')*7+(tape[pos]-'0')*3;if(t[2]=='-'){puts("halt");break;}tape[pos]=t[0];st=t[2];if(t[1]=='R'){if(++pos==tape.size())tape.push_back('0');}else if(pos==0){tape.push_front('0');fresh=true;}else pos--;}
 printf("start %s rounds %d: shortest lattice from round 30 %ld, largest total loss %ld, last %ld, lengths mod 23:",v[2],r,minF,loss,last);for(auto&x:res)printf(" %ld:%d",x.first,x.second);puts("");}
