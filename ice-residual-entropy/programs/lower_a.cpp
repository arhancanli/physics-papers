// Lower bound, program A: growth rate of the loop sum f on a finite set of columns, in double precision.
// f = sum over even subgraphs H of the product of the vertex weights w(0)=w(4)=1, w(2)=1/3 (Lemma 2.1 of the paper).
// State: bit i (i<n) = "the vertical bond of column i is in H"; bits n, n+1, ... = pending bonds inside the layer.
// Input file: lattice letter (H or C), n, then for each column its neighbours at (-1,0),(0,-1),(1,0),(0,1): index or -1 (loose bond).
// Output: min and max of (Tx)/x on the support, T = one layer (C) or two layers (H).
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned long long u64;
struct Gate { int k; int pos[6]; vector<vector<pair<int,double>>> row; u64 unused; };
static int NT = 2;
static double w(int d) { return d==0||d==4 ? 1.0 : d==2 ? 1.0/3.0 : 0.0; }

static void apply(vector<double>& v, const Gate& g, int N) {
  int k = g.k, sp[6]; memcpy(sp, g.pos, sizeof sp); sort(sp, sp+k);
  int D = 1<<k; vector<u64> off(D, 0);
  for (int s=0; s<D; s++) for (int i=0; i<k; i++) if (s>>i&1) off[s] |= 1ull<<g.pos[i];
  int lb = min(sp[0], 6), L = 1<<lb; u64 tot = 1ull<<(N-k-lb);
  auto work = [&](u64 a, u64 b0) {
    double buf[64*64];
    for (u64 t=a; t<b0; t++) {
      u64 b = t<<lb;
      for (int i=0; i<k; i++) { u64 lo = b&((1ull<<sp[i])-1); b = ((b>>sp[i])<<(sp[i]+1))|lo; }
      if (b & g.unused) continue;
      for (int s=0; s<D; s++) {
        double* q = buf+s*L; for (int l=0; l<L; l++) q[l] = 0;
        for (auto& r : g.row[s]) { const double* p = &v[b+off[r.first]]; for (int l=0; l<L; l++) q[l] += r.second*p[l]; }
      }
      for (int s=0; s<D; s++) memcpy(&v[b+off[s]], buf+s*L, L*sizeof(double));
    }
  };
  if (tot<4096) { work(0, tot); return; }
  vector<thread> th;
  for (int i=0; i<NT; i++) th.emplace_back(work, tot*i/NT, tot*(i+1)/NT);
  for (auto& t : th) t.join();
}

int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "r"); double tol = atof(argv[2]); if (argc>3) NT = atoi(argv[3]);
  char lat; int n; if (!f || fscanf(f, " %c %d", &lat, &n)!=2) return 1;
  vector<vector<int>> nb(n, vector<int>(4)); for (auto& r : nb) for (int& x : r) if (fscanf(f, "%d", &x)!=1) return 1;
  int layers = lat=='H' ? 2 : 1, E = 0; vector<Gate> gates;
  for (int pass=0; pass<2; pass++) {                 // the first pass finds the number E of pending bonds
    gates.clear(); int total = E;
    for (int lay=0; lay<layers; lay++) {
      vector<vector<int>> slot(n, vector<int>(4, -1)); vector<char> used(40, 0);
      for (int c=0; c<n; c++) {
        vector<int> in, out, is, os;                 // legs 0,1 start at oxygen B, legs 2,3 at oxygen A of the column
        for (int l=0; l<4; l++) if (nb[c][l]>=0) (nb[c][l]<c ? in : out).push_back(l);
        for (int l : in) is.push_back(slot[nb[c][l]][(l+2)%4]);
        for (size_t i=0; i<out.size(); i++) {
          if (i<is.size()) os.push_back(is[i]); else { int s=0; while (used[s]) s++; used[s]=1; os.push_back(s); }
          slot[c][out[i]] = os[i];
        }
        for (int s=0; s<40; s++) if (used[s]) E = max(E, s+1);
        Gate g; size_t m = max(in.size(), out.size()); g.k = 1+m; g.pos[0] = c;
        for (size_t i=0; i<m; i++) g.pos[1+i] = n+(i<is.size() ? is[i] : os[i]);
        g.unused = 0; for (int s=0; s<total; s++) if (!used[s]) g.unused |= 1ull<<(n+s);
        int D = 1<<g.k; g.row.assign(D, {});
        for (int ob=0; ob<D; ob++) for (int ib=0; ib<D; ib++) {
          if (ob>>(1+out.size()) || ib>>(1+in.size())) continue;
          int dA=0, dB=0; (lay==0 ? dB : dA) += ib&1; (lay==0 ? dA : dB) += ob&1;
          for (size_t i=0; i<in.size(); i++) (in[i]<2 ? dB : dA) += ib>>(1+i)&1;
          for (size_t i=0; i<out.size(); i++) (out[i]<2 ? dB : dA) += ob>>(1+i)&1;
          double x = w(dA)*w(dB)+w(dA+1)*w(dB+1);    // the bond between the oxygens A and B of the column is out of H or in H
          if (x>0) g.row[ob].push_back({ib, x});
        }
        gates.push_back(g);
        for (size_t i=out.size(); i<is.size(); i++) used[is[i]] = 0;
      }
    }
  }
  int N = n+E; u64 S = 1ull<<n; vector<double> x(1ull<<N, 0.0), old(S); x[0] = 1; double lo=0, hi=1e300;
  for (int it=1; it<=400; it++) {
    copy(x.begin(), x.begin()+S, old.begin()); for (auto& g : gates) apply(x, g, N);
    double l=1e300, h=0, mx=0, mn=1e300; bool grow=false;
    for (u64 i=0; i<S; i++) {
      if (old[i]>0) { double r = x[i]/old[i]; l = min(l, r); h = max(h, r); } else if (x[i]>0) grow = true;
      if (x[i]>0) mn = min(mn, x[i]); mx = max(mx, x[i]);
    }
    if (mn<1e-200*mx) { puts("entries too small"); return 2; }
    for (u64 i=0; i<S; i++) x[i] /= mx;
    if (!grow) { lo = max(lo, l); hi = min(hi, h); if (log(hi/lo)<tol) { printf("%d %d %.17g %.17g\n", n, E, lo, hi); return 0; } }
  }
  puts("no convergence"); return 3;
}
