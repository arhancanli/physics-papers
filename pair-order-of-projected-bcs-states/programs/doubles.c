// doubles.c : D = (weight of the configurations with one double site) / (V * weight of those with none), at fixed number N = 2m, for the d-wave state with node lines.
// Joint Monte Carlo sampling of both classes with weight |det|^2, times lam for a double site. Floating point, an illustration, not part of any proof.
// Use: cc -O3 doubles.c -o doubles -lm ; ./doubles Lx Ly m gap t2 mu seconds      (periodic in x, antiperiodic in y)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#include <sys/resource.h>
#define MM 110
#define VM 256
static unsigned long long s[2]={88172645463325252ULL,1234567891011ULL};
static double rnd(){unsigned long long a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return ((s[1]+b)>>11)*(1.0/9007199254740992.0);}
static int Lx,Ly,V,m; static double ph[64][64]; static int R[MM],Q[MM],ou[VM],od[VM]; static double A[MM][MM],I[MM][MM];
static double g(int a,int b){return ph[a%Lx-b%Lx+Lx][a/Lx-b/Lx+Ly];}
static double build(){ static double B[MM][2*MM]; double ld=0; for(int i=0;i<m;i++)for(int j=0;j<m;j++){B[i][j]=g(R[i],Q[j]);B[i][m+j]=i==j;}
 for(int c=0;c<m;c++){int p=c;for(int i=c;i<m;i++)if(fabs(B[i][c])>fabs(B[p][c]))p=i; if(fabs(B[p][c])<1e-280)return -1e9; if(p!=c)for(int j=0;j<2*m;j++){double t=B[c][j];B[c][j]=B[p][j];B[p][j]=t;}
  ld+=log(fabs(B[c][c])); double d=1/B[c][c]; for(int j=0;j<2*m;j++)B[c][j]*=d; for(int i=0;i<m;i++)if(i!=c&&B[i][c]!=0){double f=B[i][c];for(int j=c;j<2*m;j++)B[i][j]-=f*B[c][j];}}
 for(int i=0;i<m;i++)for(int j=0;j<m;j++)I[i][j]=B[i][m+j]; return ld;}
int main(int c,char**v){ if(c<8)return 1;
 Lx=atoi(v[1]);Ly=atoi(v[2]);m=atoi(v[3]);double D0=atof(v[4]),t2=atof(v[5]),mu=atof(v[6]),sec=atof(v[7]);V=Lx*Ly; int ctrl=0; double Xm=0;
 for(int dx=-Lx;dx<=Lx;dx++)for(int dy=-Ly;dy<=Ly;dy++)ph[dx+Lx][dy+Ly]=0;
 for(int i=0;i<Lx;i++)for(int j=0;j<Ly;j++){double px=2*M_PI*i/Lx,py=2*M_PI*(j+.5)/Ly,De=D0*(cos(px)-cos(py)),xi=-2*(cos(px)+cos(py))-4*t2*cos(px)*cos(py)-mu,E=sqrt(xi*xi+De*De),X=xi<0?(E-xi)/De:De/(xi+E); if(fabs(X)>Xm)Xm=fabs(X);
  for(int dx=-Lx;dx<=Lx;dx++)for(int dy=-Ly;dy<=Ly;dy++)ph[dx+Lx][dy+Ly]+=X*cos(px*dx+py*dy)/V;}
 double best=-1e18; int bR[MM],bQ[MM]; for(int t=0;t<30;t++){int pe[VM];for(int i=0;i<V;i++)pe[i]=i;for(int i=V-1;i>0;i--){int j=rnd()*(i+1);int q=pe[i];pe[i]=pe[j];pe[j]=q;} for(int i=0;i<m;i++){R[i]=pe[i];Q[i]=pe[m+i];} double l=build(); if(l>best){best=l;memcpy(bR,R,sizeof R);memcpy(bQ,Q,sizeof Q);}}
 memcpy(R,bR,sizeof R);memcpy(Q,bQ,sizeof Q);build(); for(int i=0;i<V;i++)ou[i]=od[i]=-1; for(int i=0;i<m;i++){ou[R[i]]=i;od[Q[i]]=i;}
 int nd=0; double lam=0.1; long acc=0,prop=0,since=0; double n0=0,n1=0; double bl[64][2]; int nb=0; clock_t t0=clock(); double warm=sec*.2, blk=sec*.8/32; int phase=0; double tn=warm/4;
 for(long it=0;;it++){
  if((it&255)==0){double t=(double)(clock()-t0)/CLOCKS_PER_SEC; if(t>tn){ if(phase<4){double r=(n1+1)/(n0+1); lam/=r; if(lam>50)lam=50; phase++; tn+=phase<4?warm/4:blk; acc=prop=0;} else {bl[nb][0]=n0;bl[nb][1]=n1;nb++;tn+=blk;if(nb==32)break;} n0=n1=0;}}
  int up=rnd()<.5, i=rnd()*m, from=up?R[i]:Q[i], to; double u=rnd(); int x=from%Lx,y=from/Lx;
  if(u<.25)to=(int)(rnd()*V); else {int k=rnd()*8; static const int ax[8]={1,-1,0,0,1,1,-1,-1},ay[8]={0,0,1,-1,1,-1,1,-1}; to=(x+ax[k]+Lx)%Lx+Lx*((y+ay[k]+Ly)%Ly);}
  prop++; int *o=up?ou:od,*q=up?od:ou;
  if(to!=from&&o[to]<0){ int dn=nd-(q[from]>=0)+(q[to]>=0); if(dn<=1){ double r=0; static double nr[MM];
    if(up){for(int j=0;j<m;j++){nr[j]=g(to,Q[j]);r+=nr[j]*I[j][i];}} else for(int j=0;j<m;j++){nr[j]=g(R[j],to);r+=I[i][j]*nr[j];}
    double w=(ctrl?1:r*r)*pow(lam,dn-nd); if(rnd()<w){ acc++; nd=dn; o[from]=-1;o[to]=i; 
      if(up){R[i]=to; static double k[MM]; for(int b=0;b<m;b++){double z=0;for(int j=0;j<m;j++)z+=nr[j]*I[j][b];k[b]=z;} k[i]-=1; for(int a=0;a<m;a++){double f=I[a][i]/r;for(int b=0;b<m;b++)I[a][b]-=f*k[b];}}
      else {Q[i]=to; static double k[MM]; for(int a=0;a<m;a++){double z=0;for(int j=0;j<m;j++)z+=I[a][j]*nr[j];k[a]=z;} k[i]-=1; static double ro[MM]; for(int b=0;b<m;b++)ro[b]=I[i][b]/r; for(int a=0;a<m;a++)for(int b=0;b<m;b++)I[a][b]-=k[a]*ro[b];}
      if(!ctrl&&++since>=400){since=0;build();} } } }
  if(nd)n1++;else n0++; }
 double a=0,b=0;for(int i=0;i<nb;i++){a+=bl[i][0];b+=bl[i][1];} double D=b/a/lam/V,er=0; for(int i=0;i<nb;i++){double d=(a-bl[i][0]),e=(b-bl[i][1]);double x=e/d/lam/V-D;er+=x*x;} er=sqrt(er*(nb-1)/nb);
 struct rusage ru;getrusage(RUSAGE_SELF,&ru); printf("%2dx%-2d N=%3d delta=%.3f D0=%.2f max|X|=%.1e%s: D=%.5f +- %.5f  D*delta=%.4f  D/V=%.5f (acc %.2f, prop %.1e, %ld MB)\n",Lx,Ly,2*m,1-2.*m/V,D0,Xm,"",D,er,D*(1-2.*m/V),D/V,(double)acc/prop,(double)prop,ru.ru_maxrss/1048576);}
