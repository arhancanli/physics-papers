#!/bin/bash
# fetch_large.sh DATA [BASE] : loads the five large certificates (558 MB together) into the folder DATA and compares each one with its checksum in certificates/SHA256.txt.
# BASE = address of the files (default: the line in certificates/RELEASE.txt, otherwise the address below). A file with a wrong checksum is set aside under the name FILE.wrong and must not be used.
# A file that is already there with the right checksum is not loaded again.
H=$(cd "$(dirname "$0")" && pwd); DATA=${1:?folder for the large files}; BASE=${2:-$(grep -v '^#' "$H/certificates/RELEASE.txt" 2>/dev/null | head -1)}; BASE=${BASE:-https://github.com/arhancanli/physics-papers/releases/download/kagome-certificates-1}; mkdir -p "$DATA" || exit 2; bad=0; n=0
sha(){ if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
while read -r s f x; do case "$s" in ''|\#*) continue;; esac
  [ -e "$H/certificates/$f" ] && continue                                   # small file, stored in this folder
  n=$((n+1)); if [ -e "$DATA/$f" ] && [ "$(sha "$DATA/$f")" = "$s" ]; then echo "PASS  $f is already there"; continue; fi
  if ! curl --fail --location --retry 3 --silent --show-error --output "$DATA/$f.part" "$BASE/$f"; then echo "FAIL  $f: could not be loaded from $BASE/$f"; bad=$((bad+1)); continue; fi
  got=$(sha "$DATA/$f.part")
  if [ "$got" = "$s" ]; then mv "$DATA/$f.part" "$DATA/$f"; echo "PASS  $f loaded, checksum agrees ($x)"; else mv "$DATA/$f.part" "$DATA/$f.wrong"; echo "FAIL  $f: WRONG CHECKSUM, set aside as $f.wrong, must not be used. Expected $s, loaded $got"; bad=$((bad+1)); fi
done < "$H/certificates/SHA256.txt"
echo "RESULT fetch_large.sh: $n large files in the list, $bad failed"; [ $bad = 0 ] && [ $n -gt 0 ]
