"""Interval arrays in double precision; every result is widened by one unit in the last place (numpy, rounding to nearest)."""
import numpy as np
inf=np.inf
class I:
    __slots__=('l','h')
    def __init__(s,l,h=None): s.l=np.asarray(l,float); s.h=s.l if h is None else np.asarray(h,float)
    def __add__(s,o): o=o if isinstance(o,I) else I(float(o)); return I(np.nextafter(s.l+o.l,-inf),np.nextafter(s.h+o.h,inf))
    __radd__=__add__
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(float(o))))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(float(o)); p=[s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h]
        return I(np.nextafter(np.minimum.reduce(p),-inf),np.nextafter(np.maximum.reduce(p),inf))
    __rmul__=__mul__
    def inv(s): assert np.all(s.l>0); return I(np.nextafter(1/s.h,-inf),np.nextafter(1/s.l,inf))
    def sq(s): 
        a=np.maximum(np.abs(s.l),np.abs(s.h)); b=np.where((s.l<=0)&(s.h>=0),0,np.minimum(np.abs(s.l),np.abs(s.h))); return I(np.maximum(0,np.nextafter(b*b,-inf)),np.nextafter(a*a,inf))
    def sqrt(s): return I(np.nextafter(np.sqrt(s.l),-inf),np.nextafter(np.sqrt(s.h),inf))
    def sum(s):  # recursive pairwise with outward rounding
        l,h=s.l.ravel(),s.h.ravel()
        while l.size>1:
            if l.size%2: l=np.append(l,0.);h=np.append(h,0.)
            l=np.nextafter(l[::2]+l[1::2],-inf);h=np.nextafter(h[::2]+h[1::2],inf)
        return I(l[0],h[0])
