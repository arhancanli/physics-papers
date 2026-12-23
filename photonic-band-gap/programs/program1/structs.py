# eta(x) = 1/eps(x) = (1/10000) sum_s n_s F_s(x); F_s = sum over the 48-element star with signs, +1 on the lexicographically largest vector
# interval (w1,w2) = claimed gap in units of 2 pi c/a ; emax = claimed bound for eps (eps >= 1 always) ; R = cut-off
S={'A':{"000":4220,"111":968,"220":-105,"311":-57,"222":152},
   'B':{"000":5890,"111":1150,"220":137,"311":-117,"222":-126,"400":-37,"331":119,"422":10,"333":-91,"511":-38},
   'C':{"000":6275,"111":1057,"220":95,"311":-94,"222":-87,"400":-57,"331":93,"422":16,"333":-84,"511":-39}}
CL={'A':dict(w1=.4638,w2=.5127,emax=12.,R=7.),'B':dict(w1=.5045,w2=.6000,emax=12.,R=7.5),'C':dict(w1=.6372,w2=.6650,emax=5.76,R=7.),'M':dict(w1=.6980,w2=.7020,emax=4.,R=7.),'N':dict(w1=.60,w2=.601,emax=12.,R=5.5)}
# M, N: controls without a gap (M was optimised for eps <= 4); the programs must refuse them
S['M']={"000":6500,"111":969,"220":61,"311":-90,"222":-55,"400":-38,"331":87,"422":9,"333":-79,"511":-35}
S['N']={'000':5400,'111':300}
