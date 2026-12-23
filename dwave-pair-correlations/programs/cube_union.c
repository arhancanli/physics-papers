/* Program B for Lemma 3.3 (cube), independent of cube_search.py: union-find over all hops.  cc -O2 cube_union.c -o cube_union ; ./cube_union X Y Z
   A configuration is an integer with two bits per site: 0 = empty, 1 = t, 2 = s, 3 = both.  A hop of colour c adds the bit c at one end of an edge
   and removes it at the other; adding is possible at 0 and at the letter c, that is, from 0 to c and from c to 3 (never from the other letter).
   The program compares the number of classes with the number of values of (charge, parity of s) and finds all classes of one element. */
#include <stdio.h>
#include <stdlib.h>
static unsigned *up; static unsigned root(unsigned a){ while(up[a]!=a){ up[a]=up[up[a]]; a=up[a]; } return a; }
static int raise_(int z,int c){ int l=c+1; if(z==0) return l; if(z==l) return 3; return -1; }
static int lower_(int z,int c){ int l=c+1; if(z==l) return 0; if(z==3) return l; return -1; }
int main(int argc,char**argv){
  int X=argc>1?atoi(argv[1]):2,Y=argc>2?atoi(argv[2]):2,Z=argc>3?atoi(argv[3]):2,n=X*Y*Z,E[64][2],m=0; if(n>12||n<2) return 2;
  for(int z=0;z<Z;z++)for(int y=0;y<Y;y++)for(int x=0;x<X;x++){int i=x+X*(y+Y*z); if(x+1<X){E[m][0]=i;E[m++][1]=i+1;} if(y+1<Y){E[m][0]=i;E[m++][1]=i+X;} if(z+1<Z){E[m][0]=i;E[m++][1]=i+X*Y;}}
  unsigned N=1u<<(2*n); up=malloc(sizeof(unsigned)*N); unsigned*size=calloc(N,sizeof(unsigned)); if(!up||!size) return 2; for(unsigned a=0;a<N;a++) up[a]=a;
  for(unsigned a=0;a<N;a++)for(int e=0;e<m;e++)for(int o=0;o<2;o++)for(int c=0;c<2;c++){ int x=E[e][o],y=E[e][1-o],u=(a>>2*x)&3,v=(a>>2*y)&3,p=raise_(u,c),q=lower_(v,c); if(p<0||q<0) continue;
    unsigned w=(a&~(3u<<2*x)&~(3u<<2*y))|((unsigned)p<<2*x)|((unsigned)q<<2*y),r=root(a),s=root(w); if(r<s) up[s]=r; else up[r]=s; }
  int count[2*13*2]={0},classes=0,values=0,frozen=0,ok=1; for(unsigned a=0;a<N;a++) size[root(a)]++;
  for(unsigned a=0;a<N;a++) if(up[a]==a){ int q=0,s=0,alt=1; for(int i=0;i<n;i++){int z=(a>>2*i)&3; q+=(z==3)?2:(z!=0); s^=(z==2);} for(int e=0;e<m;e++){int u=(a>>2*E[e][0])&3,v=(a>>2*E[e][1])&3; if(u+v!=3||u==0||v==0) alt=0;}
    classes++; if(alt){ frozen++; if(size[a]!=1) ok=0; } else count[2*q+s]++; if(alt) printf("frozen configuration: charge %d, parity %d, class of %u element\n",q-n,s,size[a]); }
  for(int k=0;k<52;k++){ if(count[k]) values++; if(count[k]>1) ok=0; } if(frozen!=2) ok=0;
  printf("box %dx%dx%d: %u configurations, %d edges, %d classes, %d values of (charge, parity) outside the frozen ones, %d frozen\n",X,Y,Z,N,m,classes,values,frozen);
  if(!ok){ printf("REFUSED: more than one class with the same charge and parity\n"); return 1; } printf("RESULT cube_union OK\n"); return 0; }
