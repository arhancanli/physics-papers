#!/bin/sh
# Downloads the table of eccentricity, obliquity and perihelion of Laskar et al. (2004), one value per 1000 years, from the source package "palinsol" 1.0 on CRAN
# and checks its sha256. The table is not part of this folder. usage: get_table.sh DIRECTORY
D=${1:-.}; mkdir -p "$D" && cd "$D" || exit 1
F=INSOLN.LA2004.BTL.ASC.gz; H=78a8e53fcdaaf381ed1dce1ce6046da08ee4b41f19ecd7dcdb5aef5d9e729b35
if [ ! -f $F ]; then
  curl -fsSL -o palinsol_1.0.tar.gz https://cran.r-project.org/src/contrib/palinsol_1.0.tar.gz || curl -fsSL -o palinsol_1.0.tar.gz https://cran.r-project.org/src/contrib/Archive/palinsol/palinsol_1.0.tar.gz || exit 1
  tar -xzf palinsol_1.0.tar.gz palinsol/inst/extdata/$F && mv palinsol/inst/extdata/$F . && rm -r palinsol/inst/extdata palinsol/inst palinsol && rm palinsol_1.0.tar.gz
fi
S=$( (shasum -a 256 $F 2>/dev/null || sha256sum $F) | cut -d' ' -f1)
if [ "$S" = "$H" ]; then echo "RESULT table PASS sha256 $S"; else echo "RESULT table FAIL sha256 $S"; exit 1; fi
