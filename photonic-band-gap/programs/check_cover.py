# exact check (integers) that a list of closed cubes covers the part x>=y>=z>=0, x<=1, x+y+z<=3/2 of the zone
# usage: check_cover.py file denominator half_side_of_the_root_cubes [control]     control: one needed cube is removed first; the check must then fail
import sys
D,h0=int(sys.argv[2]),int(sys.argv[3]); T=[tuple(map(int,l.split()[:4])) for l in open(sys.argv[1])]
def meets(x,y,z,h):
    # does the OPEN cube meet the interior of the zone? The zone is the closure of its interior and the listed cubes are closed, so covering
    # these is enough. All upper constraints increase in x,y,z, so the componentwise smallest point decides.
    zz=max(z-h,0); yy=max(y-h,zz); xx=max(x-h,yy); return zz<z+h and yy<y+h and xx<x+h and xx<D and 2*(xx+yy+zz)<3*D
def check(T):
    S=set(T); need=[]
    def cov(x,y,z,h):
        if not meets(x,y,z,h): return True
        if (x,y,z,h) in S: need.append((x,y,z,h)); return True
        if h%2: return False
        g=h//2; return all(cov(x+a*g,y+b*g,z+c*g,g) for a in(1,-1) for b in(1,-1) for c in(1,-1))
    m=D//(2*h0)+2; return all(cov((2*a+1)*h0,(2*b+1)*h0,(2*c+1)*h0,h0) for a in range(m) for b in range(m) for c in range(m)),need
ok,need=check(T)
if len(sys.argv)>4 and ok:
    T.remove(need[len(need)//2]); print('removed',need[len(need)//2],end=' '); ok,_=check(T)
print('cubes in list',len(T),'needed',len(need),'COVERS' if ok else 'DOES NOT COVER')
