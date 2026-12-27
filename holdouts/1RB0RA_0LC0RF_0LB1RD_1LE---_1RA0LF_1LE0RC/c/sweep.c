/* One sweep of the mirror machine 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE, as a shared library for
   py/slowcounter.py:  gcc -O2 -shared -fPIC -o sweep.so sweep.c
   tape[OFF .. OFF+L-1] holds the cells, the head starts on cell OFF in state C.  Runs until the head is in state C
   on the leftmost cell visited (after more than 10 steps).  Returns the number of steps, -1 at a halt, -2 after
   maxsteps; *plo and *phi are the leftmost and rightmost cells visited. */

#define OFF 4096
static const int T[6][2][3]={{{1,1,1},{0,0,-1}},{{1,-1,2},{0,1,5}},{{1,-1,3},{0,-1,2}},{{0,1,4},{0,-1,5}},{{0,1,3},{1,-1,0}},{{1,1,1},{0,-1,4}}};
long fsweep(unsigned char*tape,long L,long maxsteps,long*plo,long*phi){
  long h=OFF,lo=OFF,hi=OFF+L-1,steps=0;int st=2;
  while(1){const int*a=T[st][tape[h]]; if(a[2]<0)return -1; tape[h]=a[0];h+=a[1];st=a[2];steps++;
    if(h<lo)lo=h; if(h>hi)hi=h;
    if(st==2&&h==lo&&steps>10){*plo=lo;*phi=hi;return steps;}
    if(steps>maxsteps||lo<8)return -2;}
}
