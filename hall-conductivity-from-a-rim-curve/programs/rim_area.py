"""Laboratory tool: sigma_xy from measured rim potentials.   python3 rim_area.py FILE
FILE: first line: current I (1 to 3), current I' (2 to 4), Hall voltage V_H = half the change of V2 - V4 when the field is reversed (state J), in A, A, V.
Then four blocks of four lines "V V'": gap 1-2, 2-3, 3-4, 4-1; in each gap the pad (or the film beside it), the probe at 14.6 per cent,
the probe at 85.4 per cent, the next pad (or the film beside it). Contacts 1, 2, 3, 4 counterclockwise. Result: sigma_xy = V_H I' / area, in 1/ohm per square."""
import sys
def gap_area(p):
    M=lambda i,j:p[i][0]*p[j][1]-p[j][0]*p[i][1]
    return 92/135*(M(0,1)+M(2,3))-4/15*(M(0,2)+M(1,3))+23/270*M(0,3)+128/135*M(1,2)
def area(points):
    A=sum(gap_area(points[4*k:4*k+4]) for k in range(4))
    for k in range(4): a,b=points[4*k+3],points[(4*k+4)%16]; A+=(a[0]*b[1]-b[0]*a[1])/2   # nothing if the pad has one potential
    return A
if __name__=='__main__':
    rows=[[float(x) for x in l.split()] for l in open(sys.argv[1]) if l.strip() and l[0]!='#']; I,I2,VH=rows[0]; A=area(rows[1:]); s=VH*I2/A
    print(f'area {A:.6e} V^2, sigma_xy {s:.6e} per ohm = {s*25812.80745:.4f} e^2/h')
