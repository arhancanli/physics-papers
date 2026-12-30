# parameter points: us, ut from the two excited states of an isolated pair (B=0 there), smooth weights
import math,sys
RS=math.sqrt(5)
vs=lambda r:max(1/r-1/RS,0)
def p(De,M):
    s=De/(2*M); return math.sqrt(1+s*s)-s
def solve(J,V,M1=1.0,Mt2=2.0):
    us=ut=1.3*J
    for _ in range(500):
        lam=2/us+2/ut
        # straight: holes (-1,0),(1,0), wrong (0,0). hops of the 3 outer neighbours of each hole: q=+2, M=1
        def ups(h1,h2):
            tot=0
            for (h,o) in ((h1,h2),(h2,h1)):
                for e in ((1,0),(-1,0),(0,1),(0,-1)):
                    y=(h[0]+e[0],h[1]+e[1])
                    if y==(0,0): continue
                    my=1+(abs(y[0]-o[0])+abs(y[1]-o[1])==1)
                    q=2-(my-1); dv=vs(math.dist(y,o))-vs(math.dist(h,o)); tot+=p(J/2*q+V*dv,M1)
            return tot
        a=1.5*J-0.5*V+2*lam-ups((-1,0),(1,0)); b=1.5*J-(1-1/math.sqrt(2))*V+2*lam-ups((-1,0),(0,1))
        us,ut=min(a,b)-2e-6,b-2e-6
    return 2/us+2/ut+1e-9,us,ut
if __name__=="__main__":
    for a in sys.argv[1:]:
        J,v=map(float,a.split(',')); l,s,t=solve(J,v*J); print(J,v*J,l,s,t)
