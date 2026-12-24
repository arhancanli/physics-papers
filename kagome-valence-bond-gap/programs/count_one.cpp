// Program 1 for the counts. honeycomb lattice: c_n = number of n-step self-avoiding walks from a vertex, N_L = number of self-avoiding loops of length L through a vertex (unoriented), n <= NMAX
#include <cstdio>
#include <cstdlib>
#include <cstdint>
typedef unsigned long long u; static int M; static u c[64],o[64]; static const int W=160; static bool vis[W][W][2];
static void go(int x,int y,int s,int n){ // n steps done, standing at (x,y,s)
  static const int dx[2][3]={{0,-1,0},{0,1,0}},dy[2][3]={{0,0,-1},{0,0,1}};
  for(int k=0;k<3;k++){int X=x+dx[s][k],Y=y+dy[s][k],T=1-s; if(X==80&&Y==80&&T==0){ if(n+1>=6)o[n+1]++; continue; } if(vis[X][Y][T])continue; c[n+1]++; if(n+1<M){vis[X][Y][T]=true; go(X,Y,T,n+1); vis[X][Y][T]=false;} } }
int main(int a,char**v){ M=atoi(v[1]); vis[80][80][0]=true; // first step fixed (symmetry), times 3
  vis[80][80][1]=true; c[1]=1; go(80,80,1,1); for(int n=1;n<=M;n++)printf("c %d %llu\n",n,3*c[n]); for(int L=6;L<=M+1;L+=2)printf("N %d %llu\n",L,3*o[L]/2); }
