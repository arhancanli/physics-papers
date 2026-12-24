// Certificate 2 for Lemma 5.3, written separately, without Watson's constant: upper sums over graded cells in the octant [0,pi]^3;
// the cube at the singular corner is bounded with 1-cos p >= p^2/2-p^4/24 and the integral of 1/r^2 over a ball that contains it.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; static const double PI=3.14159265358979323846;
static double mode(double a,double G,int n){                      // average over [0,pi]^3 of |a+C|/(G-|a+C|), C=cos p1+cos p2+cos p3, a>=0
  vector<double> p(n+1),c(n+1);for(int i=0;i<=n;i++){double u=double(i)/n;p[i]=PI*u*(0.35+0.65*u);c[i]=cos(p[i]);}
  bool sing=fabs(a+3-G)<1e-12;double tot=0;
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){if(sing&&i<3)continue;
    double vol=(p[i+1]-p[i])*(p[j+1]-p[j])*(p[k+1]-p[k]),w=(i==j&&j==k)?1:(i==j||j==k)?3:6;
    double s=max(fabs(a+c[i]+c[j]+c[k]),fabs(a+c[i+1]+c[j+1]+c[k+1]));tot+=w*vol*s/(G-s);}
  if(sing){double d=p[3],q=0.5*(1-d*d/12);tot+=G/q*(PI/2)*sqrt(3.0)*d;}
  return tot/(PI*PI*PI)*(1+1e-9);}
int main(){struct Q{int N;double g,b;}q[]={{4,1,.787},{4,2.25,.986},{6,1,.734},{6,2.75,.967},{8,1,.716},{8,3,.963},{12,1,.703},{12,3.25,.968}};int bad=0;
 for(auto&x:q){double t=0;for(int k=0;k<x.N;k++){double a=x.g*fabs(cos(2*PI*k/x.N));if(2*k==x.N||k==0)a=x.g;t+=mode(a,x.g+3,300);}
  t/=x.N;bad+=t>x.b;printf("N_t %d gamma^2 %.2f J <= %.5f needed %.3f %s\n",x.N,x.g,t+5e-6,x.b,t<=x.b?"ok":"FAIL");}
 printf("RESULT program 2 lattice sums %s\n",bad?"FAIL":"PASS");return bad;}
