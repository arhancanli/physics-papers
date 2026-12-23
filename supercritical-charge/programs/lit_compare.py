"""Comparison with arXiv:2201.05925 (radius 1.228935 (2.5Z)^(1/3) fm): which value of hbar/(m_e c) gives their printed numbers?"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys; sys.path.insert(0,HERE)
import core1; from core1 import *
def zcr(k,model,a,b):
    f=lambda x: float(threshold(arb(x),k,model,('A','1.228935'),True)[0].mid())
    for _ in range(45):
        m=(a+b)/2
        if f(m)>0: a=m
        else: b=m
    return m
print("printed there: ball 170.0048 183.0756, sphere 173.613 188.5497, ball level at Z=170: -0.99999"); core1.AINV0=arb("137.036")
for lam in ("386.15926744","386.30"):
    core1.LAMC0=arb(lam); z=[zcr(-1,'ball',165.,175.),zcr(1,'ball',178.,188.),zcr(-1,'shell',168.,179.),zcr(1,'shell',183.,194.)]
    from newton1 import newton
    print(f"hbar/(m c) = {lam} fm: ball {z[0]:.6f} {z[1]:.6f}, sphere {z[2]:.6f} {z[3]:.6f}; 1s level of the ball at Z=170 about {-1+0.0613*(z[0]-170):.6f}")
print("RESULT done")
