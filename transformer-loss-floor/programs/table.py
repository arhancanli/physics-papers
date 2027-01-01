# Twelve catalogue cores against the best design in the same outer box. Printed in the maker's catalogue (2025 edition, dimension and magnetic tables): le, Ae, WaAc and the sizes with tolerances.
# Planar cores are the parts 43808EC, 44308EC, 46410EC; their E is the post F plus twice the printed winding width M.
# Sizes below are the middle of the printed tolerance field; "min" marks a window height of which only the minimum is printed. Mean turn = computed from the sizes (not printed). Lengths in mm.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, resource, json, pot2d, boxpot
pi=np.pi; here=os.path.dirname(os.path.abspath(__file__))
#      name       kind  A     2B    C     2D         E      F     hole  le   Ae   WaAc(cm^4)
T=[('Pot 26/16','c',25.5,16.1,0,11.0,21.6,11.3,5.5,37.6,93.9,.39,'min'),('Pot 36/22','c',35.6,21.9,0,14.6,30.4,15.9,5.55,53.2,202,1.53,'min'),
   ('PQ 20/20','r',21.3,20.2,14.0,14.3,18.0,8.8,0,45.7,62.6,.23,''),('PQ 32/20','r',33.0,20.6,22.0,11.5,27.5,13.5,0,55.9,169,.79,''),('PQ 40/40','r',41.5,39.8,28.0,29.5,37.0,14.9,0,102,201,4.84,''),('PQ 50/50','r',51.0,50.0,32.0,36.1,44.0,20.0,0,113,328,8.28,''),
   ('ETD 29','r',29.8,31.6,9.5,22.0,22.7,9.5,0,72.0,76.0,.71,''),('ETD 49','r',48.7,49.4,16.4,36.2,37.0,16.4,0,114,211,5.72,''),('ETD 59','r',59.8,62.0,21.65,44.2,44.7,21.65,0,139,368,13.7,'min'),
   ('Planar E 38','e',38.1,16.52,25.4,8.9,30.48,7.62,0,52.4,194,1.88,''),('Planar E 43','e',43.2,17.02,27.9,8.38,35.05,8.13,0,57.5,227,2.52,'min'),('Planar E 64','e',64.0,20.4,50.8,10.06,53.76,10.16,0,80.2,516,11.10,'min')]
FLOOR={'Pot 26/16':('cyl',1.27),'Pot 36/22':('cyl',1.24)}   # proved floors for a slightly higher cylinder hold for these cores
if __name__=='__main__':
    for n,k,A,H,Cc,h,E,F,hole,le,Ae,Wa,mk in T:
        if sys.argv[1:] and n not in sys.argv[1:]: continue
        ww=(E-F)/2;W=ww*h;WB=Wa*1e4/Ae;MLT=pi*(E+F)/2 if k!='e' else 2*(F+Cc)+pi*ww;g=np.sqrt(MLT*le/(W*Ae));bob=np.sqrt(W/WB)
        if k=='c':
            j=json.load(open(here+'/../fields/cert_%s_%g.json'%FLOOR[n]));assert j['H']>=2*H/A;fl=j['Lambda']/(A/2);V=(pi*A*A/4*H)**(1/3)
            solid=pot2d.pot(A,H,h,E,F,2);withhole=pot2d.pot(A,H,h,E,F,2,hole);best=min((pot2d.pot(2,2*H/A,w,2*(a+b),2*a)[0]/(A/2),a,b,w) for a in np.linspace(.37,.42,6) for b in np.linspace(.41,.46,6) for w in np.linspace(.58,.68,6)*2*H/A)
            print('%-11s %s g %.3f/cm | proved floor %.3f ratio %.3f | best plain closed pot %.3f ratio %.3f | same sizes, field: closed %.3f, with centre hole %.3f | split: proportions %.3f, hole %.3f, slots and rest %.3f | C1 catalogue %.4f closed %.4f hole %.4f | bobbin %.2f'%(n,mk,10*g,10*fl,g/fl,10*best[0],g/best[0],10*solid[0],10*withhole[0],solid[0]/best[0],withhole[0]/solid[0],g/withhole[0],le/Ae,solid[1],withhole[1],bob),flush=True)
            q=min(boxpot.best(*q)[0][2] for q in ((A,A,H),(A,H,A)));print('%-11s    in the square box %.1fx%.1fx%.1f around it: g V^(1/3) %.2f, best closed core with plain winding %.2f, ratio %.3f'%(n,A,A,H,g*(A*A*H)**(1/3),q,g*(A*A*H)**(1/3)/q),flush=True);continue
        dep=max(Cc,E) if k=='r' else Cc+2*ww;dims=(A,dep,H);V=np.prod(dims)**(1/3);B=[boxpot.best(*q) for q in ((A,dep,H),(A,H,dep),(dep,H,A))];s=[b[0][2] for b in B];k0=int(np.argmin(s));p=B[k0][1];err=max(abs(x-s[k0]) for x in B[k0][0])
        print('%-11s %s box %.1fx%.1fx%.1f g %.3f/cm gV^(1/3) %.2f | best closed core with plain winding, axis along height %.2f depth %.2f width %.2f (grids differ by %.2f) ratio %.3f | post %.1f x %.1f, corner radius %.1f, winding %.1f x %.1f | bobbin %.2f'%(n,mk,*dims,10*g,g*V,*s,err,g*V/s[k0],p[0],p[1],p[2]*min(p[:2])/2,p[3],p[4],bob),flush=True)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
