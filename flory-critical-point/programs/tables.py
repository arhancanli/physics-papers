# Reads the output of frozen.c and reacting.c and prints Table 1 and Table 2 of the paper. Python 3.9 or newer, no packages.
# usage: python3 tables.py frozen.log reacting.log
import math, re, sys
LEVEL = 0.623          # value of <m^2>^2/<m^4> at which the critical value is read off (cube-shaped periodic boxes, Ising-like systems)
def crossing(xs, qs):  # linear interpolation, None if there is no crossing in the scanned range
    for (a,qa),(b,qb) in zip(zip(xs,qs),list(zip(xs,qs))[1:]):
        if qa < LEVEL <= qb: return a+(b-a)*(LEVEL-qa)/(qb-qa)
def fix(f, x=1., n=5000):
    for _ in range(n): x = f(x)
    return x if x > 1e-3 else 0.
data = {}
for l in open(sys.argv[1]):
    m = re.match(r'CLOUD N=(\d+) L=(\d+) rho=(\S+)', l)
    if m: cur = {}; data.setdefault((float(m[3]),int(m[1]),int(m[2])),[]).append(cur)
    m = re.match(r'\s+lambda=(\S+) m2=(\S+) m4=(\S+) largest linked cluster=(\S+)', l)
    if m: cur[float(m[1])] = tuple(map(float,m.groups()[1:]))
print('TABLE 1 frozen coils: chi_F N at the crossing')
print('  N  rho  L clouds | from averaged moments | mean over clouds (clouds with a crossing) | (chi_F N - 2) rho sqrt N')
for (rho,N,L),cl in sorted(data.items(), key=lambda t:(t[0][0],t[0][1])):
    ls = sorted(cl[0]); n = len(cl)
    def avg(sub): return 2*crossing(ls,[(sum(c[x][0] for c in sub)/len(sub))**2/(sum(c[x][1] for c in sub)/len(sub)) for x in ls])
    full = avg(cl); jk = [avg(cl[:i]+cl[i+1:]) for i in range(n)]; e = math.sqrt(sum((j-sum(jk)/n)**2 for j in jk)*(n-1)/n)
    per = [2*c for c in (crossing(ls,[c[x][0]**2/c[x][1] for x in ls]) for c in cl) if c]; mu = sum(per)/len(per); s = math.sqrt(sum((p-mu)**2 for p in per)/(len(per)-1)/len(per))
    print('%5d %3g %4d %4d | %.3f +- %.3f | %.3f +- %.3f (%d) | %.2f'%(N,rho,L,n,full,e,mu,s,len(per),(full-2)*rho*math.sqrt(N)))
print('TABLE 1b order and links at lambda = mu = 1.5 and 2.0: rms m, share of the largest linked cluster')
for (rho,N,L),cl in sorted(data.items(), key=lambda t:(t[0][0],t[0][1])):
    for x in (1.5,2.0):
        if x in cl[0]: print('%5d %3g lambda=%.1f  rms m=%.3f  largest cluster=%.3f'%(N,rho,x,math.sqrt(sum(c[x][0] for c in cl)/len(cl)),sum(c[x][2] for c in cl)/len(cl)))
for x in (1.5,2.0): print('  limit    lambda=%.1f  m*=%.3f     gamma=%.3f'%(x,fix(lambda m:math.tanh(x*m)),fix(lambda g:1-math.exp(-x*g))))
R = {}
for l in open(sys.argv[2]):
    m = re.match(r'N=(\d+) L=(\d+) Gamma=(\S+) rho=(\S+) chi_F\*N=(\S+) 2\*alpha0=(\S+) rms m=(\S+) Q=(\S+) \+- (\S+)', l)
    if m: R.setdefault(int(m[1]),{}).setdefault(float(m[3]),[]).append(tuple(map(float,m.groups()[3:])))
print('TABLE 2 reacting coils, zeta = 1.36')
low = True
for N,d in sorted(R.items()):
    gs = sorted(d); mean = lambda g,i: sum(r[i] for r in d[g])/len(d[g]); qs = [mean(g,4) for g in gs]; er = [math.sqrt(sum(r[5]**2 for r in d[g]))/len(d[g]) for g in gs]
    low &= all(r[1] >= r[2] for g in gs for r in d[g]); g = crossing(gs,qs)
    if g is None: print(N,'no crossing',list(zip(gs,qs))); continue
    k = max(i for i in range(len(gs)-1) if gs[i] <= g); f = (g-gs[k])/(gs[k+1]-gs[k]); ch = [mean(x,1) for x in gs]; rh = [mean(x,0) for x in gs]
    c = ch[k]+f*(ch[k+1]-ch[k]); r = rh[k]+f*(rh[k+1]-rh[k]); sl = (qs[k+1]-qs[k])/(ch[k+1]-ch[k]); e = math.sqrt(((1-f)*er[k])**2+(f*er[k+1])**2)/sl
    print('%5d Gamma=%.3f  density=%.3f  chi_F N=%.3f +- %.3f  (chi_F N - 2) rho sqrt N=%.1f'%(N,g,r,c,e,(c-2)*r*math.sqrt(N)))
print('lower bound chi_F N >= 2 alpha_0 holds in every run:',low)
print('RESULT tables done')
