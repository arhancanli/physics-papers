// Program B, step 2: covering of all configurations outside the ball of localB.py.   usage: covB LOCFILE [options]
// Written separately from program A. Differences: boxes are dyadic, all corners, centres and sums of gaps are exact doubles, so a split loses nothing by construction;
// ball arithmetic with explicit error terms; positive definiteness by a floating point Cholesky factorisation with a proved shift; witnesses from a Newton method.
// options: frontier=FILE,D (write the open boxes at depth D, deeper near the line; a box that contains the line is split on; at most 20000 boxes), boxes=FILE,P,I (treat the boxes number I mod P of FILE), acut=x (control: a=(1-x)a_c, must FAIL),
//          drop=k (control: forget the k-th box that is split off, must FAIL)
#include "ball.h"
using std::vector; using std::max; using std::min;
const int MX=16,KM=3; int N,n; double a,Eup,r0,S,ge,gap[MX];
struct Ions:Opt<MX,KM>{double d2[MX][MX];void phi(int i,int j,double s,double&f,double&f1,double&f2)const override{double q=max(d2[i][j]+s,1e-10),r=std::sqrt(q);f=1/r;f1=-.5/(q*r);f2=.75/(q*q*r);}} opt;
struct Box{unsigned long long k[MX];unsigned char lev[MX];float y[MX][KM];unsigned char dim;int dep;};
// Bookkeeping check: a box with total level s has the share 2^-s of the root. The shares of all closed boxes must add up EXACTLY to the share at the start.
struct Shares{long c[700];Shares(){memset(c,0,sizeof c);}void add(const Box&b){int s=0;for(int i=0;i<n;i++)s+=b.lev[i];c[s]++;}
  void carry(){for(int s=699;s>0;s--){c[s-1]+=c[s]/2;c[s]%=2;}}bool operator==(const Shares&o)const{return !memcmp(c,o.c,sizeof c);}double val()const{double v=0;for(int s=699;s>=0;s--)v=v/2+c[s];return v;}};
int main(int ac,char**av){
  if(ac<2)return 2;double acut=0;long P=1,Ix=0,drop=-1;double FD=0;FILE*fo=0,*fi=0;char nm[400];
  for(int k=2;k<ac;k++){if(sscanf(av[k],"frontier=%399[^,],%lf",nm,&FD)==2){fo=fopen(nm,"w");if(!fo)return 2;}else if(sscanf(av[k],"boxes=%399[^,],%ld,%ld",nm,&P,&Ix)==3){fi=fopen(nm,"r");if(!fi)return 2;}else if(sscanf(av[k],"acut=%lf",&acut)==1);else if(sscanf(av[k],"drop=%ld",&drop)==1);else return 2;}
  FILE*f=fopen(av[1],"r");char w[6][64];if(!f||fscanf(f,"%63s %63s %63s %63s %63s %63s",w[0],w[1],w[2],w[3],w[4],w[5])!=6)return 2;
  N=atoi(w[0]);n=N-1;Eup=strtod(w[1],0);a=strtod(w[2],0);r0=strtod(w[3],0);S=strtod(w[4],0);ge=strtod(w[5],0);for(int i=0;i<n;i++){if(fscanf(f,"%63s",w[0])!=1)return 2;gap[i]=strtod(w[0],0);}fclose(f);
  if(N<3||N>=MX||S*16!=std::floor(S*16)||S>64)return 2;if(acut>0){a*=1-acut;printf("CONTROL a=(1-%g)a_c: must FAIL\n",acut);}
  // S must bound every gap: |x-mean|^2/2<=E* gives gap^2 <= 2E*N/(N-1)
  if(!(S*S*(N-1)*(1-1e-14)>2*Eup*N)){printf("FAIL range\n");return 1;}
  opt.n=N;for(int i=0;i<N;i++)for(int j=0;j<N;j++)opt.Q[i][j]=i==j?a/2:0;const Ball aB(a),half(.5),i2N=inv(Ball(2*N)),iN=inv(Ball(N));
  vector<Box>st;Shares todo,done;long total=0;
  if(fi){char line[2000];while(fgets(line,sizeof line,fi)){if(total++%P!=Ix)continue;Box b;memset(&b,0,sizeof b);char*q=line;for(int i=0;i<n;i++){b.k[i]=strtoull(q,&q,10);b.lev[i]=strtoul(q,&q,10);}b.dep=0;st.push_back(b);todo.add(b);}fclose(fi);printf("boxes %zu of %ld from the list, share of the root %.17g\n",st.size(),total,todo.val());}
  else{Box b;memset(&b,0,sizeof b);st.push_back(b);todo.add(b);}
  long nodes=0,cert=0,loc=0,out=0,mir=0,front=0,splits=0;bool fail=false;clock_t T=clock();
  while(!st.empty()){Box b=st.back();st.pop_back();nodes++;double near=1,lo[MX],h[MX],c[MX];
    for(int k=0;k<n;k++){double wd=std::ldexp(S,-b.lev[k]);lo[k]=b.k[k]*wd;h[k]=wd/2;c[k]=lo[k]+h[k];} // exact: at most 40 levels, S a multiple of 1/16
    if(lo[0]>lo[n-1]+2*h[n-1]){mir++;done.add(b);continue;}             // the mirror image is treated
    {double q=0;for(int k=0;k<n;k++){double z=fabs(c[k]-gap[k])+h[k]+ge;q+=z*z;}near=std::sqrt(q);if(q*(1+1e-12)<=r0*r0){loc++;done.add(b);continue;}}
    {double q=0;for(int i=0;i<N;i++){double s=0;for(int j=i+1;j<N;j++){s+=lo[j-1];q+=s*s;}}if(q*(1-1e-12)>2*N*Eup){out++;done.add(b);continue;}}
    // ---- witness: dual weights p_ij=1/R_ij (floating point; checked below)
    double p[MX][MX],D[MX][MX],hh[MX][MX],Y[MX][KM];for(int i=0;i<N;i++){double s=0,t=0;for(int j=i+1;j<N;j++){s+=c[j-1];t+=h[j-1];D[i][j]=s;hh[i][j]=t;opt.d2[i][j]=s*s;}for(int q=0;q<KM;q++)Y[i][q]=b.y[i][q];}
    Ball W[MX][MX],A[MX][MX];
    auto feasible=[&](double sc){for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){Ball q(p[i][j]*sc);W[i][j]=q*q*q;}
      for(int i=0;i<N;i++){Ball s=aB;for(int j=0;j<N;j++)if(j!=i){const Ball&z=i<j?W[i][j]:W[j][i];s=s-z;A[i][j]=z;}A[i][i]=s;}return posdef<MX>(N,A);};
    double sc=1;bool feas=false;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)p[i][j]=1/D[i][j];
    if(feasible(1-1e-14)){feas=true;sc=1-1e-14;for(int i=0;i<N;i++)for(int q=0;q<KM;q++)Y[i][q]*=.999;}
    else{ double ev[MX],V[MX][MX],B[MX][MX];int K=max(1,(int)b.dim);
      auto lapl=[&]{for(int i=0;i<N;i++){B[i][i]=0;for(int j=0;j<N;j++)if(j!=i){double z=p[min(i,j)][max(i,j)];z*=z*z;B[i][j]=-z;B[i][i]+=z;}}};
      auto weights=[&]{for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){double s=D[i][j]*D[i][j];for(int q=0;q<K;q++){double z=Y[i][q]-Y[j][q];s+=z*z;}p[i][j]=1/std::sqrt(s);}};
      double ny=0;for(int i=0;i<N;i++)for(int q=0;q<K;q++)ny+=Y[i][q]*Y[i][q];
      if(ny<1e-7){lapl();jacobi<MX>(N,B,ev,V);int t=0;for(int i=1;i<N;i++)if(ev[i]>ev[t])t=i;for(int i=0;i<N;i++)Y[i][0]+=.05*V[i][t];}
      for(int tr=0;tr<12&&!feas;tr++){opt.newton(Y,K,25,1e-11);weights();for(double e:{1e-12,1e-10,1e-8,1e-6})if(feasible(1-e)){feas=true;sc=1-e;break;}
        if(!feas){lapl();jacobi<MX>(N,B,ev,V);int t=0;for(int i=1;i<N;i++)if(ev[i]>ev[t])t=i;
          if(tr==11||ev[t]<a*(1+3e-6)){double e=max(ev[t]/a-1,0.);for(double g:{1e-8,1e-6,1e-4})if(feasible(1-(e*.34+g))){feas=true;sc=1-(e*.34+g);break;}break;}
          // not dual feasible: leave the saddle in a new direction
          int q=0;if(K<KM){q=K++;for(int i=0;i<N;i++)Y[i][q]=0;}else{double m=1e300;for(int s=0;s<KM;s++){double z=0;for(int i=0;i<N;i++)z+=Y[i][s]*Y[i][s];if(z<m){m=z;q=s;}}}
          double sz=min(.15,std::sqrt((ev[t]/a-1)))+.01;for(int i=0;i<N;i++)Y[i][q]+=sz*V[i][t];}}
      b.dim=K;if(K>1){double z=0,g=0;for(int i=0;i<N;i++){for(int q=1;q<K;q++)z+=Y[i][q]*Y[i][q];g+=Y[i][0]*Y[i][0];}if(z<1e-10*g)b.dim=1;}
    }
    // ---- verified lower bound: W_w(x) >= W_w(c)+grad.(x-c) - sum w h_ij^2/2 on the box
    bool ok=false;double G[MX]={0};if(feas){Ball val(0),sec(0),g[MX];
      for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){Ball d(D[i][j]),q(p[i][j]*sc),t=q*d,dp;const Ball&ww=W[i][j];double H=hh[i][j];
        Ball v1=Ball(1.5)*q-half*ww*d*d,g1=Ball(0)-ww*d;if(upper(t)<1){val=val+v1;dp=g1;}else{Ball v2=inv(d),g2=Ball(0)-v2*v2;if(lower(t)>1){val=val+v2;dp=g2;}else{val=val+join(v1,v2);dp=join(g1,g2);}}
        if(!((D[i][j]-H)*(p[i][j]*sc)>1+1e-12))sec=sec+ww*Ball(H*H*(1+4*U))*half;   // 1/d is convex: no loss if the whole box lies in d>R
        val=val+d*d*i2N;dp=dp+d*iN;for(int k=i;k<j;k++)g[k]=g[k]+dp;}
      Ball low=val-sec-Ball(Eup);for(int k=0;k<n;k++){low=low-Ball(mag(g[k])*(1+4*U))*Ball(h[k]);G[k]=fabs(g[k].m);}ok=lower(low)>0;}
    if(ok){cert++;done.add(b);continue;}
    if(nodes%20000000==0){printf("nodes %ld certified %ld share done %.6f time %.0f\n",nodes,cert,done.val(),(double)(clock()-T)/CLOCKS_PER_SEC);fflush(stdout);}
    int bk=0;double bv=-1;for(int k=0;k<n;k++){double z=feas?G[k]*h[k]:h[k];if(feas)for(int i=0;i<=k;i++)for(int j=k+1;j<N;j++)z+=W[i][j].m*hh[i][j]*h[k];if(z>bv){bv=z;bk=k;}}
    if(b.lev[bk]>=36||h[bk]<1e-7){printf("FAIL tiny box");for(int k=0;k<n;k++)printf(" %.6f",c[k]);printf("\n");fail=true;break;}
    bool on=true;for(int k=0;k<n;k++)on&=fabs(c[k]-gap[k])<=h[k];if(fo&&!on&&b.dep>=FD+n*max(0.,std::log2(S/near))){if(++front>20000){printf("FAIL list too long\n");fail=true;break;}done.add(b);for(int k=0;k<n;k++)fprintf(fo,"%llu %d ",b.k[k],(int)b.lev[k]);fprintf(fo,"\n");continue;}
    for(int i=0;i<N;i++)for(int q=0;q<KM;q++)b.y[i][q]=(float)Y[i][q];b.dep++;b.lev[bk]++;b.k[bk]*=2;Box e=b;e.k[bk]++;st.push_back(b);if(splits++!=drop)st.push_back(e);}
  if(fo){fclose(fo);printf("frontier %ld boxes, share %.17g\n",front,done.val());}
  done.carry();todo.carry();bool all=done==todo; // exact comparison of integers; one forgotten box shows here
  printf("RESULT covB N=%d nodes=%ld certified=%ld localball=%ld outside=%ld mirror=%ld frontier=%ld share=%.12f of %.12f time=%.0fs %s\n",N,nodes,cert,loc,out,mir,front,done.val(),todo.val(),(double)(clock()-T)/CLOCKS_PER_SEC,!fail&&st.empty()&&all?"PASS":"FAIL");return 0;}
