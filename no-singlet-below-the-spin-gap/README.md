# An unfrustrated magnet has no excited singlet below its spin gap

Let the exchange couplings of a magnet be pairwise and not frustrated. If the ground state has spin 0, no excited level of spin 0 lies below the lowest level of spin 1. If the ground state has spin S >= 1/2, the second level of spin S lies at least half as high as the lowest level of spin S + 1 (S = 1/2: second doublet and lowest quartet). Any spins, any finite connected lattice or molecule; a form for levels of given magnetisation allows easy-plane anisotropy and fields along z. Levels with a spin below that of the ground state are not covered: in a ferromagnetic ring of six spins 1/2 the lowest singlet lies below the lowest triplet.

| file | content |
|---|---|
| `no-singlet-below-the-spin-gap.pdf`, `.tex` | the paper |
| `programs/theorem.py` | Theorem 1 on random small systems with mixed spins; controls that must fail; (I) and (II) for clusters with ground states of every spin, and ferromagnetic rings as the control without that condition; the open question; Cu3; three spins; chains; rings |
| `programs/minor.py` | Lemma 2, separate code |
| `programs/ladders.py` | exact levels of small spin-1/2 ladders, sorted by wave vector |
| `verify.sh`, `verify.log` | runs everything (python3 with numpy and scipy, below 300 MB); its output |

The proofs in this paper were made by AI systems; no human specialist has checked them. The programs work in floating point and prove nothing.

Search of the literature, 1 January 2027: Crossref and DataCite (27 queries: ordering of energy levels, excited singlet, lowest excitation of bipartite antiferromagnets, spin rings, ladders), titles of hexagonmath.org for November and December 2026, all titles of arXiv cond-mat.str-el, math-ph and quant-ph for November and December 2026, GitHub repositories and issues, web searches. Opened: arXiv 1107.1266 and 2307.12773 (abstracts), math-ph/0308006, math-ph/0408020, math-ph/0503056, cond-mat/0006317, cond-mat/0501625, cond-mat/0002170, cond-mat/9807272 (word search of the full texts). Found: theorems on the lowest level for each total spin, and a conjecture for even rings; no proof of the statements above by others. HAL was not searched.
