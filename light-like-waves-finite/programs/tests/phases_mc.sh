#!/bin/sh
# usage: sh phases_mc.sh BINARY      Coulomb phase (1.27), gapped Z_8 topological phase (3.5, 5), confined phase (0.32); about ten minutes
for x in "1.27 4 40000" "1.27 6 12000" "1.27 8 5000" "3.5 4 40000" "3.5 6 12000" "3.5 8 5000" "5.0 4 20000" "5.0 6 6000" "0.32 4 20000" "0.32 6 6000" "0.32 8 2500"; do "$1" 8 $x 7; done; echo END
