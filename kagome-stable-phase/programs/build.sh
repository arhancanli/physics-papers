#!/bin/bash
# build.sh          builds the paper with tectonic and refreshes SHA256SUMS
H=$(cd "$(dirname "$0")/.." && pwd); cd "$H" && tectonic kagome-stable-phase.tex >/dev/null 2>&1 || { echo "tectonic failed"; exit 4; }
rm -f SHA256SUMS; find . -type f ! -name SHA256SUMS ! -path './verify-out/*' ! -name '.*' | sed 's|^\./||' | LC_ALL=C sort | while read -r f; do shasum -a 256 "$f"; done > SHA256SUMS; echo "built; $(wc -l < SHA256SUMS | tr -d ' ') files in SHA256SUMS"
