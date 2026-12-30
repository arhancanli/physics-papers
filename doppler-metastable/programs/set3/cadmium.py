# compile before use: cc -O3 -o jump_gravity jump_gravity.c -lm
import math,subprocess
h=6.62607015e-34;u=1.66053907e-27;kB=1.380649e-23;hb=h/2/math.pi
def go(name,m,l,G,s,ths,ts,N=3000,ds=((3,0),(3,1),(1,0)),seed=3):
    M=m*u;k=2*math.pi/(l*1e-9);Ga=2*math.pi*G;eps=hb*k*k/M/Ga;b=1/(2*eps);vr=hb*k/M;unit=1/(b*b*Ga*s/2);Tr=(hb*k)**2/M/kB*1e6
    print(f"## {name} eps={eps:.4g} vrec={vr*100:.3g}cm/s s={s} g per unit={9.81*unit/vr:.3g} recoils; entries: cold share (each |v_i| < 6 v_rec) / <p_i^2> all / <p_i^2> cold, in (hbar k)^2 = {Tr:.3g} uK")
    for th in ths:
        a=th*2*b+.5
        for d,g in ds:
            r=subprocess.run([__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"jump_gravity"),str(d),repr(a),repr(b),repr(g*9.81*unit/vr),str(N),"6",repr(ts[0]/unit),str(ts[1]),str(ts[2]),str(seed)],capture_output=True,text=True).stdout.strip()
            print(f" delta=-{th}Gamma T_D/Tr={hb*Ga/4*(2*th+1/(2*th))/kB*1e6/Tr:.3g} d={d} gravity={'yes' if g else 'no '}:{r}",flush=True)
go("Cd114 326 nm",113.90,326.1,66.6e3,.05,(.5,.75,1,1.5),(1e-3,10**.5,6))
go("Sr88 689 nm",87.906,689.3,7.5e3,.05,(1,2),(1e-2,10**.5,5),ds=((2,0),(1,0)))
