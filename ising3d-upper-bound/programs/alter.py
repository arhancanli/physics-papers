#!/usr/bin/env python3
"""Writes an altered certificate. usage: alter.py cert.txt out.txt NAME [P Q]   (python3 alter.py --list prints the names)"""
import sys
NAMES = {'r': 'header: another value P Q', 'scale': 'header: scale 34 -> 35', 'version': 'header: format version 2', 'count': 'header: one block fewer than the file holds',
 'class': 'the line of class (1,0,0) names class (1,1,0)', 'pair': 'a pair of sites with the wrong displacement', 'set1': 'one coefficient y_S changed by one unit',
 'setswap': 'two coefficients y_S exchanged', 'f': 'c_(2,0,0) lowered by 0.2 (f becomes negative)', 'side': 'one site of a block moved to the other side of the plane', 'end': 'last line missing', 'sign': 'signs of all y_S reversed'}
if sys.argv[1] == '--list': print(' '.join(NAMES)); sys.exit()
L = open(sys.argv[1]).read().split('\n'); n = sys.argv[3]; h = L[1].split(); ns = int(h[3]); ed = lambda i, k, f: L.__setitem__(i, ' '.join(str(f(int(v))) if j == k else v for j, v in enumerate(L[i].split())))
b0 = 13+ns
if n == 'r': L[1] = ' '.join(sys.argv[4:6]+h[2:])
elif n == 'scale': ed(1, 2, lambda v: 35)
elif n == 'version': L[0] = L[0][:-1]+'2'
elif n == 'count': ed(1, 4, lambda v: v-1)
elif n == 'class': ed(3, 1, lambda v: 1)
elif n == 'pair': L[3] = ' '.join(L[3].split()[:7]+L[4].split()[7:])
elif n == 'set1': ed(13, 1, lambda v: v+1)
elif n == 'setswap': a, b = L[13].split(), L[13+5].split(); a[1], b[1] = b[1], a[1]; L[13], L[18] = ' '.join(a), ' '.join(b)
elif n == 'f': ed(5, 3, lambda v: v-int(.2*2**34))
elif n == 'side':
    while L[b0].split()[0] != '0': b0 += 2+int(L[b0].split()[4])   # first block of the plane x1 = 0
    k = 3*int(L[b0].split()[1]); ed(b0+1, k, lambda v: -v)          # its first site off the plane
elif n == 'end': L = L[:-2]+['']
elif n == 'sign':
    for i in range(13, 13+ns): ed(i, 1, lambda v: -v)
else: sys.exit('unknown name')
open(sys.argv[2], 'w').write('\n'.join(L)); print('altered:', NAMES[n])
