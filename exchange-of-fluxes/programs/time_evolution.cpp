// Theorem 1.1 (iii) and Section 3.2 in floating point: time evolution i d/dt psi = h(t) psi of the four near-zero vectors along two neighbouring exchanges, complex basis, no eigensolver.
// usage: time_evolution L DISTANCE UP TIME_PER_MOVE DT DISORDER M   (smooth ramp of each bond, Taylor step of order 7)
#include <cstdio>
#include <cstdlib>
#include <complex>
#include <vector>
#include <cmath>
typedef std::complex<double> C; typedef std::vector<C> V; const C I(0,1);
int L; std::vector<double> sx,sy,mu; inline int id(int x,int y){return ((x%L+L)%L)+L*((y%L+L)%L);}
void ap(const V&p,V&q){                                     // q = h p ; M_x=(tz-i tx)/2, M_y=(tz-i ty)/2
  for(int i=0;i<L*L;i++){q[2*i]=mu[i]*p[2*i];q[2*i+1]=-mu[i]*p[2*i+1];}
  for(int y=0;y<L;y++)for(int x=0;x<L;x++){int i=id(x,y),j=id(x+1,y),k=id(x,y+1);double a=.5*sx[i],b=.5*sy[i];
    C u=p[2*i],d=p[2*i+1],U=p[2*j],D=p[2*j+1];
    q[2*j]+=a*(u-I*d); q[2*j+1]+=a*(-d-I*u); q[2*i]+=a*(U+I*D); q[2*i+1]+=a*(-D+I*U);
    U=p[2*k];D=p[2*k+1];
    q[2*k]+=b*(u-d); q[2*k+1]+=b*(u-d); q[2*i]+=b*(U+D); q[2*i+1]+=b*(-U-D);}
}
C dot(const V&a,const V&b){C s=0;for(size_t i=0;i<a.size();i++)s+=std::conj(a[i])*b[i];return s;}
void step(V&p,double dt){static V a,b;a=p;b.resize(p.size());for(int k=1;k<=7;k++){ap(a,b);C c=-I*dt/(double)k;for(size_t i=0;i<p.size();i++){a[i]=c*b[i];p[i]+=a[i];}}}
void flipx(int x,int y){sx[id(x,y)]*=-1;} void flipy(int x,int y){sy[id(x,y)]*=-1;}
double W=0;
int main(int n,char**v){
  L=atoi(v[1]);int D=atoi(v[2]),up=atoi(v[3]);double tau=atof(v[4]),dt=atof(v[5]),dis=atof(v[6]),m=atof(v[7]);
  sx.assign(L*L,1);sy=sx;mu.assign(L*L,m);srand48(7);for(auto&z:mu)z+=dis*(2*drand48()-1);
  int y0=(L>=28)?8:6; if(L<20)y0=3; int P[4][2]={{2,y0},{2+D,y0},{2+2*D,y0},{2+2*D,y0+D+(up>4?up-2:2)}};
  for(int x=P[0][0]+1;x<=P[1][0];x++)flipy(x,y0); for(int y=y0+1;y<=P[3][1];y++)flipx(P[2][0],y);
  int nf=0;for(int y=0;y<L;y++)for(int x=0;x<L;x++)nf+=sx[id(x,y)]*sx[id(x,y+1)]*sy[id(x,y)]*sy[id(x+1,y)]<0;
  std::vector<V> f(4);                                      // near-zero vectors: filter (1-h^2/k)^j on a local start vector
  for(int j=0;j<4;j++){V p(2*L*L,0.),a(p),b(p);for(int c=0;c<4;c++){int i=id(P[j][0]+c%2,P[j][1]+c/2);p[2*i]=C(drand48(),drand48());p[2*i+1]=std::conj(p[2*i]);}
    double K=(3+dis+fabs(m-1))*(3+dis+fabs(m-1));for(int k=0;k<1500;k++){ap(p,a);ap(a,b);for(size_t i=0;i<p.size();i++)p[i]-=b[i]/K;if(k%50==0){double w=sqrt(dot(p,p).real());for(auto&z:p)z/=w;}}
    f[j]=p;}
  for(int r=0;r<60;r++){std::vector<V> g=f;                 // symmetric orthonormalisation by iteration
    for(int a=0;a<4;a++)for(int b=0;b<4;b++){C o=dot(f[b],f[a]);if(a==b)o-=1.;for(size_t i=0;i<f[a].size();i++)g[a][i]-=.5*o*f[b][i];}f=g;}
  double e=0;for(int j=0;j<4;j++){V a(2*L*L);ap(f[j],a);e=std::max(e,sqrt(dot(a,a).real()));}
  printf("L %d D %d up %d tau %g dt %g dis %g m %g : flux plaquettes %d, |h f| <= %.2e\n",L,D,up,tau,dt,dis,m,nf,e);
  std::vector<double> x0=sx,y00=sy; double R[2][4][4];
  for(int ex=0;ex<2;ex++){sx=x0;sy=y00;std::vector<V> p=f;int ax=P[ex][0],ay=y0;
    std::vector<double*> bonds;                              // left vortex up, right vortex to the left, first one right and down
    for(int k=1;k<=up;k++)bonds.push_back(&sx[id(ax,ay+k)]); for(int k=0;k<D;k++)bonds.push_back(&sy[id(ax+D-k,ay)]);
    for(int k=1;k<=D;k++)bonds.push_back(&sy[id(ax+k,ay+up)]); for(int k=0;k<up;k++)bonds.push_back(&sx[id(ax+D,ay+up-k)]);
    int N=(int)ceil(tau/dt);double h=tau/N;
    for(double*b:bonds){double s=*b;for(int t=0;t<N;t++){double u=(t+.5)/N;*b=s*(1-2*(u*u*(3-2*u)));for(auto&q:p)step(q,h);}*b=-s;}
    double worst=0,im=0; static double all=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++){C o=0;for(int y=0;y<L;y++)for(int x=0;x<L;x++){double g=(x>ax&&x<=ax+D&&y>ay&&y<=ay+up)?-1:1;int i=id(x,y);o+=g*(std::conj(f[a][2*i])*p[b][2*i]+std::conj(f[a][2*i+1])*p[b][2*i+1]);}
      R[ex][a][b]=o.real();im=std::max(im,fabs(o.imag()));worst=std::max(worst,fabs(o.real()-round(o.real())));}
    printf(" exchange %d%d, %zu moves, T=%g\n",ex+1,ex+2,bonds.size(),bonds.size()*tau);
    for(int a=0;a<4;a++){for(int b=0;b<4;b++)printf(" %9.5f",R[ex][a][b]);printf("\n");}
    all=std::max(all,worst); W=all; printf("  distance to a signed permutation %.2e, imaginary part %.1e\n",worst,im);}
  double F=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++){double c=0;for(int k=0;k<4;k++)c+=R[0][a][k]*R[1][k][b]-R[1][a][k]*R[0][k][b];F+=c*c;}
  printf(" Hilbert-Schmidt norm of the commutator %.5f (exact signed swaps: sqrt 6 = 2.44949)\n",sqrt(F));
  printf("RESULT time_evolution: %s\n",W<.02?"SIGNED SWAPS":"NO SIGNED SWAPS");
}
