# Cover of a parameter interval by rectangles, two heights each.
# usage: cover.py PROG(quad8|cone7) MODE(E|L) A B HEIGHTS [test]      A, B integers in units of 1e-5, so neighbouring rectangles share their end point exactly
#   (the programs add 1e-12 to every half width).   MODE E: energies, lam=.98+-1e-6, w=.4494897+-1e-6 (contains sqrt 6 - 2).   MODE L: couplings, E=0, w=golden mean+-1e-9.
# On each rectangle  L(0;mu) >= (s2 L(s1;mu) - s1 L(s2;mu))/(s2-s1)  (convexity in the height), linear in mu: the bound is taken at both ends.
# HEIGHTS: lines "mu s1 s2 [P ETA]" from the floating-point maps; they are only guesses. env BIN = folder of the compiled programs, MB = memory limit.
# cover3.py = cover.py with three settings from the environment: LEVMIN = first and lowest level of the mesh ladder (1 = the finer mesh), MESH1 = "NX,NY" of level 1, DMAX = largest half width.
import subprocess, sys, os, time
LEVMIN=int(os.environ.get('LEVMIN','0')); MESH1=os.environ.get('MESH1','400,1600').split(',')
prog,mode,a,b=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); H={}; here=os.path.dirname(os.path.abspath(__file__)); BIN=os.environ.get('BIN',here); t0=time.time(); test=len(sys.argv)>6
for l in open(os.path.join(here,sys.argv[5])): f=l.split(); H.setdefault(round(float(f[0])*100),[]).append((f[1],f[2],f[3] if len(f)>3 and mode=='L' else '60',f[4] if len(f)>4 and mode=='L' else '0'))
q=prog=='quad8'; GOLD='.6180339887498949'
if mode=='E':
    BMIN=.002; LAD=[('300','1200','.25','.12'),(MESH1[0],MESH1[1],'.25','.08'),('600','2400','.25','.06'),('900','3600','.25','.05')] if q else [('480','1920','.25','.15'),('800','3200','.25','.12'),('1400','5600','.3','.1'),('2400','9600','.3','.1')]
    d,dmax=(500,1000) if q else (200,500)
else:
    BMIN=.0005; LAD=[('200','2400','.3','.2'),('300','4800','.3','.1'),('400','9600','.3','.07'),('600','19200','.3','.05')] if q else [('400','4800','.3','.15'),('800','9600','.3','.1'),('1200','24000','.3','.07'),('1600','48000','.3','.05')]
    d,dmax=(200,1000) if q else (100,500)
def one(mu,De,s,m,h):
    v=repr(round(mu*1e-5,5)); x=repr(round(De*1e-5,5)) if De==int(De) else repr(De*1e-5)
    c=[os.path.join(BIN,prog)]+(['E','.98',v,s,m[0],m[1],x,'1e-6','1e-6',h[2],'.4494897',m[2],m[3],'0'] if mode=='E' else ['L',v,'0',s,m[0],m[1],x,'0','1e-9',h[2],GOLD,m[2],m[3],h[3]])
    r=subprocess.run(c,capture_output=True,text=True).stdout.strip().splitlines(); l=r[-1] if r else 'no output'; print(l,flush=True)
    if ': PASS lower' not in l: return None
    f=l.split(': PASS lower')[1].split(); return float(f[0]),float(f[2]),float(f[4])   # lower slope upper
def rect(mu,De,h,lev):
    A=one(mu,De,h[0],LAD[lev],h)
    if A is None: return None
    B=one(mu,De,h[1],LAD[lev],h)
    if B is None: return None
    x1,x2=float(h[0]),float(h[1]); e0=De*1e-5+1e-11; return min((x2*(A[0]+A[1]*e)-x1*(B[2]+B[1]*e))/(x2-x1) for e in (-e0,e0))-1e-9
d,dmax=(min(d,int(os.environ.get('DMAX',dmax))),int(os.environ.get('DMAX',dmax))); E=a; lev=LEVMIN; worst=9; n=0; bad=0
while E<b and n<(1 if test else 10**6):
    d=max(1,min(d,(b-E+1)//2)); mu=E+d; k=round(mu/1000); ok=None; cand=[h for kk in ([k] if bad==0 else [k,k-1,k+1]) for h in H.get(kk,[])]
    for h in cand:
        ok=rect(mu,d,h,lev)
        if ok is not None and ok<BMIN: print(f"weak {ok:.6f}",flush=True); ok=None
        if ok is not None: break
    if ok is not None:
        n+=1; worst=min(worst,ok); print(f"CELL {E} {mu+d} heights {h[0]} {h[1]} L(0)>= {ok:.6f} level {lev} t {time.time()-t0:.0f}",flush=True); E=mu+d; bad=0
        d=min(int(d*1.4)+1,dmax)
        if lev>LEVMIN and d>(150 if mode=='E' else 60): lev-=1
    else:
        bad+=1; d=max(1,d//2)
        if d<60 or bad>=3:
            if lev<len(LAD)-1: lev+=1; bad=1; d=max(d,60)
            elif d<4: print("GIVE UP at",E,flush=True); break
print(f"COVER {prog} mode {mode}: from {a} to {E} of {b} (units 1e-5), {n} rectangles, L(0) >= {worst:.6f}, seconds {time.time()-t0:.0f} "+("OK" if E>=b else "TEST" if test else "INCOMPLETE"))
