# Competing losses for the estimate of Section 9: spatial diffusion of the cold group and time of flight of the atoms that have left it. s = I/I_sat per beam.
# Linear friction p' = -(4a/c0^2) gamma p; D = <v^2>/rate; mean time to diffuse to the edge of a ball of radius w: w^2/(6D). Uses <p_i^2> of the cold group as input.
import math
h=6.62607015e-34;hb=h/2/math.pi;u=1.66053907e-27;kB=1.380649e-23
def row(name,m,lam,G,th,p2,s=.05,w=.01):
    M=m*u;k=2*math.pi/lam;Ga=2*math.pi*G;eps=hb*k*k/M/Ga;b=1/(2*eps);a=2*th*b+.5;c0=a*a+b*b;gam=s*Ga*b*b/2;vr=hb*k/M
    p2=p2 or c0/(2*a);fr=4*a/c0**2*gam;v2=p2*vr*vr;D=v2/fr;TD=hb*Ga/4*(2*th+1/(2*th))/kB;Is=math.pi*h*2.99792458e8*Ga/(3*lam**3)
    print(f"{name}: eps={eps:.4g} v_rec={vr*100:.3g} cm/s T_D={TD*1e6:.3g} uK I_sat={Is/10:.3g} mW/cm2 photons/s cold={2*3*gam/c0:.3g} damping rate={fr:.3g}/s v_rms(axis)={math.sqrt(v2)*100:.3g} cm/s D={D*1e4:.2g} cm2/s time to diffuse 1 cm={w*w/6/D:.3g} s flight of 1 cm at 6 v_rec={w/(6*vr)*1e3:.3g} ms fall in 10 ms={9.81*1e-2/vr:.3g} v_rec")
row("Cd-114 326 nm",113.90,326.1e-9,66.6e3,.5,5.5);row("Cd-114 326 nm, -1.0 Gamma",113.90,326.1e-9,66.6e3,1.,0)
row("Sr-88 689 nm",87.906,689.3e-9,7.5e3,.5,6.);row("Sr-88 689 nm, -1.0 Gamma",87.906,689.3e-9,7.5e3,1.,0)
row("Na-23 589 nm",22.99,589e-9,9.79e6,.5,0)
