// hscan2: hscan with large line/array buffers (hscan truncates lines over 4096 chars / 128 groups)
// usage: hscan CAP < lists ; each line: p1 q1 p2 q2 ... (nearest group first); prints line + result
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<22)
static unsigned char tape[W];
// TM 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA ; states A..F = 0..5
static const int wr[6][2]={{1,1},{1,0},{1,0},{0,1},{1,-1},{0,0}};
static const int mv[6][2]={{1,1},{-1,-1},{1,-1},{1,1},{1,0},{1,-1}};
static const int nx[6][2]={{1,5},{2,5},{3,1},{0,4},{3,-1},{2,0}};
int main(int argc,char**argv){
  long cap=atol(argv[1]); static char line[1<<20];
  while(fgets(line,sizeof line,stdin)){
    static int a[1<<18]; int n=0; char*p=line; char*e;
    for(;;){long v=strtol(p,&e,10); if(e==p)break; a[n++]=v; p=e;}
    static long lo=0,hi=W-1; memset(tape+lo,0,hi-lo+1); long pos=W/2, i=W/2; lo=W/2; hi=W/2;
    for(int g=n/2-1;g>=0;g--){ for(int k=0;k<a[2*g];k++){tape[i++]=0;tape[i++]=1;} for(int k=0;k<a[2*g+1];k++){tape[i++]=1;tape[i++]=1;} }
    tape[i]=0;tape[i+1]=0;tape[i+2]=1; pos=i; int st=1; long s;
    for(s=0;s<cap;s++){ int r=tape[pos]; if(st==4&&r==1){break;} tape[pos]=wr[st][r]; int d=mv[st][r]; st=nx[st][r]; pos+=d; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos<2||pos>W-2){s=-2;break;} }
    if(i+3>hi)hi=i+3;
    line[strcspn(line,"\n")]=0;
    printf("%.60s... : %s %ld\n", line, s==cap?"run":(s<0?"edge":"HALT"), s);
  }
}
