// one_pass: for each tape on stdin (cells from the cell under the head, state B) run until the K-th next left-end tape (B reads a 0
// left of every 1) or until three 1s are created right of the head anywhere but in the episode at the left end (the cells up to
// the head are blank, then 1 0 0 1 0 1 0 1 1). Prints the tape, a tab, and NEXT with the left-end tape in words (a = 10, b = 110),
// or BIRTH with the last left-end tape and the cells around the head, or HALT, or OK (out of steps). usage: one_pass MAXSTEPS K
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ long long maxs=atoll(argv[1]); int K=atoi(argv[2]); string r; int L=1<<17; vector<char> t(L);
  while(getline(cin,r)){ fill(t.begin(),t.end(),0); int p=L/2,lo=p,hi=p+r.size(); for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; int s=1; int k=0; string last="START"; string res="OK"; int ps=-1;
    for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ res="HALT"; break; }
      if(s==1&&rd==0&&st>0){ int q=lo; while(q<=hi&&!t[q])q++; if(p<q){ k++;
           string o; int e=hi; while(e>p&&!t[e])e--; int qq=p+1;
           while(qq<=e){ char tk; if(t[qq]&&t[qq+1]&&!t[qq+2]){tk='b';qq+=3;} else if(t[qq]&&!t[qq+1]&&qq+1<=e){tk='a';qq+=2;} else {tk=t[qq]?'1':'0'; qq++;} o+=tk; }
           last=o; if(k>=K){ res="NEXT "+o; break; } } }
      // birth: D reads 0 before 1 1, previous state E/F
      if(s==3&&rd==0&&t[p+1]&&t[p+2]&&(ps==4||ps==5)){ int h=p-1; static const char*ep="100101011"; bool ok=true; for(int j=0;j<9;j++) if(t[h-8+j]!=ep[j]-'0') ok=false; for(int j=lo;j<h-8&&ok;j++) if(t[j]) ok=false;
         if(!ok){ string c; for(int j=h-14;j<=h+8;j++){ if(j==h||j==h+1)c+=' '; c+=char('0'+t[j]); } res="BIRTH k="+to_string(k)+" last="+last+" ctx="+c; break; } }
      ps=s; t[p]=W[s][rd]; p+=Mv[s][rd]; s=S[s][rd]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<24||p>L-24){res="EDGE";break;} }
    printf("%s\t%s\n",r.c_str(),res.c_str()); } }
