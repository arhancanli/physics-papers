// Exact certificate, second program (other algorithms than certificate.py: Hessenberg form, Newton's identities, Euclid's algorithm, another prime, Hermitian h).
// Ring or torus Z_n1 x Z_n2 x ..., d states per site, random Hermitian h on two neighbouring sites, one h per direction. Q(x) = prod_{i<=j} (x-E_i-E_j).
// Q square-free modulo q: almost every h of this class has no equal gaps. The imaginary unit is a square root of -1 modulo q.
// usage: certificate2 d seed n1 [n2 ...]        (ring of 9 qubits: under a minute; ring of 10: several minutes)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u; static u q; 
static u pw(u a,u e){u r=1;a%=q;while(e){if(e&1)r=r*a%q;a=a*a%q;e>>=1;}return r;}
static u rs; static u rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>11)%q;}
static int isp(u n){for(u d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
int main(int c,char**v){int d=atoi(v[1]),seed=atoi(v[2]),D=c-3,dim[4],S=1;for(int i=0;i<D;i++){dim[i]=atoi(v[3+i]);S*=dim[i];}
 rs=88172645463325252ULL+1234567ULL*seed;for(int i=0;i<20;i++){q=3;rnd();} q=(1u<<30)-1-4000000ULL*seed;while(!(q%4==1&&isp(q)))q--;
 u r=1;for(u g=2;;g++){r=pw(g,(q-1)/4);if(r*r%q==q-1)break;}
 long n=1;for(int i=0;i<S;i++)n*=d; long dd=d*d; u*H=calloc(n*n,8);
 long pwd[32];pwd[0]=1;for(int i=1;i<=S;i++)pwd[i]=pwd[i-1]*d;
 for(int dir=0;dir<D;dir++){u*h=malloc(dd*dd*8);for(long a=0;a<dd;a++)for(long b=0;b<=a;b++){u x=rnd(),y=a==b?0:rnd();h[a*dd+b]=(x+r*y)%q;h[b*dd+a]=(x+q-r*y%q)%q;}
  for(int s=0;s<S;s++){int co[4],t=s;for(int i=0;i<D;i++){co[i]=t%dim[i];t/=dim[i];}co[dir]=(co[dir]+1)%dim[dir];int s2=0,m=1;for(int i=0;i<D;i++){s2+=co[i]*m;m*=dim[i];}
   if(s2==s)continue; for(long x=0;x<n;x++){long a=x/pwd[s]%d,b=x/pwd[s2]%d,j=a*d+b,base=x-a*pwd[s]-b*pwd[s2];for(long k=0;k<dd;k++){u w=h[k*dd+j];long y=base+(k/d)*pwd[s]+(k%d)*pwd[s2];H[y*n+x]=(H[y*n+x]+w)%q;}}}
  free(h);}
 // Hessenberg form and characteristic polynomial
 for(long m=1;m<n-1;m++){long i=m;while(i<n&&!H[i*n+m-1])i++;if(i==n)continue;if(i!=m){for(long j=0;j<n;j++){u t=H[i*n+j];H[i*n+j]=H[m*n+j];H[m*n+j]=t;}for(long j=0;j<n;j++){u t=H[j*n+i];H[j*n+i]=H[j*n+m];H[j*n+m]=t;}}
  u iv=pw(H[m*n+m-1],q-2);for(i=m+1;i<n;i++){u f=H[i*n+m-1]*iv%q;if(!f)continue;u nf=q-f;for(long j=m-1;j<n;j++)H[i*n+j]=(H[i*n+j]+nf*H[m*n+j])%q;for(long j=0;j<n;j++)H[j*n+m]=(H[j*n+m]+f*H[j*n+i])%q;}}
 u**p=malloc((n+1)*sizeof(u*));p[0]=calloc(1,8);p[0][0]=1;
 for(long k=1;k<=n;k++){p[k]=calloc(k+1,8);u a=H[(k-1)*n+k-1];for(long j=0;j<k;j++){p[k][j+1]=(p[k][j+1]+p[k-1][j])%q;p[k][j]=(p[k][j]+(q-a)*p[k-1][j])%q;}
  u t=1;for(long i=1;i<k;i++){t=t*H[(k-i)*n+k-i-1]%q;u f=t*H[(k-1-i)*n+k-1]%q;if(f){u nf=q-f;for(long j=0;j<=k-1-i;j++)p[k][j]=(p[k][j]+nf*p[k-1-i][j])%q;}if(!t)break;}}
 u*ch=p[n]; free(H); long L=n*(n+1)/2; u*ps=malloc((L+1)*8);ps[0]=n%q; // Newton / recurrence, c_j = coefficient of x^{n-j}
 for(long k=1;k<=L;k++){u a=0;long J=k<=n?k-1:n;int cn=0;for(long j=1;j<=J;j++){a+=ch[n-j]*ps[k-j];if(++cn==8){a%=q;cn=0;}}a%=q;if(k<=n)a=(a+(u)(k%q)*ch[n-k])%q;ps[k]=(q-a)%q;if(k<=n){}}
 u*fi=malloc((L+1)*8);u f=1;for(long k=1;k<=L;k++)f=f*(k%q)%q;fi[L]=pw(f,q-2);for(long k=L;k>0;k--)fi[k-1]=fi[k]*(k%q)%q;
 u*eg=malloc((L+1)*8);for(long k=0;k<=L;k++)eg[k]=ps[k]*fi[k]%q; u*PQ=malloc((L+1)*8);u i2=(q+1)/2,t2=1,fk=1;
 for(long k=0;k<=L;k++){u a=0;int cn=0;for(long j=0;2*j<k;j++){a+=eg[j]*eg[k-j];if(++cn==8){a%=q;cn=0;}}a=a%q*2%q;if(k%2==0)a=(a+eg[k/2]*eg[k/2])%q;if(k)fk=fk*(k%q)%q;PQ[k]=(a*fk%q+t2*ps[k])%q*i2%q;t2=t2*2%q;}
 free(eg);free(ps);u*A=malloc((L+1)*8);u*cc=malloc((L+1)*8);cc[0]=1; // coefficients e.g. Q=sum cc_j x^{L-j}
 for(long k=1;k<=L;k++){u a=0;int cn=0;for(long j=1;j<=k;j++){a+=PQ[j]*cc[k-j];if(++cn==8){a%=q;cn=0;}}a%=q;cc[k]=(q-a)%q*(fi[k]*1%q)%q; /* divide by k */ cc[k]=(q-a)%q*pw(k%q,q-2)%q;}
 free(PQ);free(fi);u*B=malloc((L+1)*8);long da=L,db=L-1;for(long j=0;j<=L;j++)A[L-j]=cc[j];for(long j=1;j<=L;j++)B[j-1]=A[j]*(j%q)%q;free(cc);
 while(db>=0){while(db>=0&&!B[db])db--;if(db<=0)break;u iv=pw(B[db],q-2);
  // one remainder; quotient normally of degree 1: do both steps in one pass
  if(da-db==1){u q1=A[da]*iv%q;u a1=(A[da-1]+(q-q1)*B[db-1])%q;u q0=a1*iv%q;u n1=q-q1,n0=q-q0;if(db>=1){for(long j=0;j<db;j++)A[j]=(A[j]+n0*B[j]%q+(j?n1*B[j-1]:0))%q;}da=db-1;}
  else{while(da>=db){u f1=A[da]*iv%q;if(f1){u nf=q-f1;for(long j=0;j<=db;j++)A[da-db+j]=(A[da-db+j]+nf*B[j])%q;}da--;}}
  while(da>=0&&!A[da])da--; u*t=A;A=B;B=t;long x=da;da=db;db=x;}
 long g=(db<0)?da:0;printf("d=%d group",d);for(int i=0;i<D;i++)printf("%s%d",i?"x":" ",dim[i]);printf(" levels %ld pairs %ld q=%llu: degree of gcd(Q,Q') = %ld %s\n",n,L,q,g,g==0?"NO EQUAL GAPS for almost every h":"equal pair sums at this h");return 0;}
