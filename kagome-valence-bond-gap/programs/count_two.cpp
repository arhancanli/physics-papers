// Program 2 for the counts, written separately in other coordinates: self-avoiding walks c_n, loops through a vertex N_L,
// largest number of vertices on faces touching a loop (n(L)). Honeycomb as brick wall: vertex (i,j), i,j integers; joined to (i+-1,j) and to (i,j+1) if i+j even, (i,j-1) if i+j odd.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <sys/resource.h>
typedef long long ll; const int M=80; static bool on[M][M]; static ll c[40],N[40]; static int big[40]; static int WL,LL; static int px[64],py[64]; static int stampv[M][M],stampf[M][M],st=0;
static inline void nb(int i,int j,int k,int&a,int&b){ if(k==0){a=i+1;b=j;} else if(k==1){a=i-1;b=j;} else {a=i;b=((i+j)&1)?j-1:j+1;} }
static void walk(int i,int j,int n){ c[n]++; if(n==WL) return; for(int k=0;k<3;k++){int a,b;nb(i,j,k,a,b); if(on[a][b]) continue; on[a][b]=1; walk(a,b,n+1); on[a][b]=0;} }
// faces: brick with lower left corner (i,j), i+j odd?  bricks: rows j,j+1; vertical bonds join (i,j)-(i,j+1) for i+j even. face id (i,j), i+j even: corners (i,j),(i+1,j),(i+2,j),(i,j+1),(i+1,j+1),(i+2,j+1)
static int nstar(int L){ st++; int cnt=0; for(int t=0;t<L;t++){int x=px[t],y=py[t]; for(int dj=-1;dj<=0;dj++)for(int di=-2;di<=0;di++){int f=x+di,g=y+dj; if((f+g)&1) continue; if(stampf[f][g]==st) continue; stampf[f][g]=st; for(int a=0;a<3;a++)for(int b=0;b<2;b++) if(stampv[f+a][g+b]!=st){stampv[f+a][g+b]=st;cnt++;}}} return cnt; }
static void loop(int i,int j,int n){ int o=M/2; int dx=abs(i-o),dy=abs(j-o); int dist=dy>dx?2*dy-0:dx+dy; if(n>1 && (dx+dy)>LL-n+1 && dist>LL-n+1) return; if(dx+dy>LL-n+1) return;
  for(int k=0;k<3;k++){int a,b;nb(i,j,k,a,b); if(a==o&&b==o&&n>=6){ N[n]++; big[n]=std::max(big[n],nstar(n)); continue;} if(on[a][b]||n>=LL) continue; on[a][b]=1;px[n]=a;py[n]=b; loop(a,b,n+1); on[a][b]=0;} }
int main(int argc,char**argv){ WL=atoi(argv[1]);LL=atoi(argv[2]); int o=M/2; on[o][o]=1; 
  // walks: first step fixed (symmetry), c_n = 3 * count
  on[o+1][o]=1; walk(o+1,o,1); on[o+1][o]=0; for(int n=1;n<=WL;n++) printf("c %d %lld\n",n,3*c[n]);
  px[0]=o;py[0]=o; loop(o,o,1); for(int L=6;L<=LL;L+=2) printf("N %d %lld nstar %d\n",L,N[L]/2,big[L]);
  rusage r;getrusage(RUSAGE_SELF,&r); printf("RESULT count OK maxrss %.1f MB\n",r.ru_maxrss/1e6); }
