# Excited singlets and the lowest triplet of alternant molecules in Hubbard models

In the Hubbard model of a balanced alternant molecule (bonds join only atoms of different colour, both colours equally frequent, equal site energies, one electron per atom) no excited state lies below the lowest triplet. With repulsion between different atoms this is false in general; for the ring of four atoms with equal bonds the exact border is computed.

| file | content |
|---|---|
| `alternant-singlet-triplet-rule.pdf`, `.tex` | the paper |
| `programs/ed.py` | exact diagonalisation with bit strings |
| `programs/square.py` | ring of four: all 20 singlets and 15 triplets against the block matrices, exact rational check of the identities, the border |
| `programs/rule.py` | random tests of the theorems and corollaries; controls (an odd-ring frame must invert) |
| `programs/molecules.py` | the table of nine molecules |
| `programs/search.py`, `programs/rings.py` | searches for inversions with repulsion between different atoms |
| `verify.sh` | runs all programs (python3 with numpy and scipy, below 300 MB, about ten minutes); of the searches only the one on four atoms |

Search on six atoms: `python3 programs/search.py 3 1 100 .05 .1 .13 .2` (the third number is the time in seconds for each ratio, so the number of starts depends on the machine).

Each program stops with a message if it has used more than 280 MB. `molecules.py` comes close to this (260 to 266 MB in most runs, above it in one); the message is then a memory guard after the table is printed, not a failed check.

The proofs in this paper were made by AI systems; no human specialist has checked them. The programs work in floating point, except for the rational check in `square.py`, and prove nothing.

Search of the literature, 1 January 2027: Crossref and DataCite (11 queries), arXiv, GitHub, web; a short search. Searched for the relevant words, not read in full: the papers cited from arXiv and the paper of Garner and others. Abstracts only: de Silva; Ehrmaier and others; Koseki and others; Loos and others; Pollice and others; Sobolewski and Domcke. Bibliographic record only: Jorner and others; Kollmar and Staemmler; Lieb; Ohno.

## Author, licence, use of AI

Author: Arhan Canli. Licence: CC BY 4.0. Theorems, proofs, programs and text were produced with AI systems under the author's direction.
