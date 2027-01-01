"""both programs: triangles, legs, open bonds of the new windows, compared with the third geometry (geo_v2 conventions: legs T_3 17, W_3 14, pairs T_2S 17, W_2S 14)"""
import os; os.environ['MB']='95'
import cells,two
for rows,g,nm,k0,want in (('65',3,'W3',0,14),('65',3,'L3',0,17),('65',4,'W2',-1,14),('65',4,'L2',-1,17),('54',3,'L2',0,15),('54',3,'W0',0,8),('65',3,'S',0,None),('54',3,'L0s2',0,12),('54',3,'L0s1',0,13),('54',3,'L0s0',0,14),('54',3,'L0b2',0,12),('54',3,'L0b0',0,14),('54',3,'L1s1',0,15),('54',3,'L2s2',0,16),('54',3,'L1b0',0,16)):
    ns=[int(c) for c in rows]; U,L,cut,b=cells.window(ns,g,nm,k0=k0); a=[(len(V),cells.legs(V,cut,b)) for V in (U,L)]; os.environ['TRIALS']='1'; h=[two.HalfCell(ns,nm,g,s,k0) for s in 'UL']; c=[(len(x.tri),x.n) for x in h]; print(rows,nm,'k0',k0,'bonds',len(b),len(h[0].bonds),'(triangles, legs) of the halves: ONE',a,'TWO',c,'equal',a==c,'legs',sum(x[1] for x in a),'as wanted',want is None or sum(x[1] for x in a)==want)
