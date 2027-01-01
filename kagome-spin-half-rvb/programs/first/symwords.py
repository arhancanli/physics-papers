"""Action of the two symmetries of window S on the bond words (letters N Z u v U V): used by symfile.py (maker) and two30s.py (checker)."""
import itertools, numpy as np
def wordmap(g,f):               # f: letter -> (sign, letter); returns p, s with (image of word i) = s_i * word p_i
    W=[''.join(w) for w in itertools.product('NZuvUV',repeat=g)]; at={w:i for i,w in enumerate(W)}; p=np.array([at[''.join(f[c][1] for c in w)] for w in W]); s=np.array([float(np.prod([f[c][0] for c in w])) for w in W]); return W,p,s
ROT={'N':(1,'N'),'Z':(1,'Z'),'u':(1,'v'),'v':(-1,'u'),'U':(1,'V'),'V':(-1,'U')}; MIR={'N':(1,'N'),'Z':(1,'Z'),'u':(1,'U'),'v':(-1,'V'),'U':(1,'u'),'V':(-1,'v')}
CH={'N':0,'Z':0,'u':-1,'v':1,'U':1,'V':-1}
def apply(p,s,V): X=np.zeros_like(V); X[...,p]=V*s; return X       # coefficients of the image: sum_w V_w (s_w word p_w)
