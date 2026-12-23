#!/usr/bin/env python3
"""Writes altered certificates that must be refused.  usage: alter.py IN OUT NAME   (names: beta l1 e33 weight)"""
import json,sys; from fractions import Fraction as F
c=json.load(open(sys.argv[1])); n=sys.argv[3]
if n=='beta': c['beta']='29/10'                                             # the same weights at a smaller coupling: (Q) must fail
if n=='l1': c['l'][0]=str(F(c['l'][0])+F(1,500))                            # a slightly larger credit: (P) must fail
if n=='e33':                                                               # a larger debit: (P) holds, (V) must fail
    for k in ('22','33'): c['e'][k]=str(F(c['e'][k])+F(1,10))
if n=='weight': c['eta'][0]=str(F(c['eta'][0])+F(1,10**6))                  # the weights no longer add up to 1
json.dump(c,open(sys.argv[2],'w'),indent=1)
