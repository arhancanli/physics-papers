# Convexity of the ground-state energy in the number of pairs for the attractive Hubbard model

| file | content |
|---|---|
| `attractive-hubbard-convexity.pdf`, `attractive-hubbard-convexity.tex` | the paper (version 1) and its source |
| `programs/` | two test programs, `verify_all.sh`, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

E(N) is the lowest energy of N electrons in the Hubbard model on a finite graph with on-site attraction U_x >= 0.

1. For every finite graph, every real symmetric hopping matrix, all site potentials and all U_x >= 0: E(N+2) + E(N-2) >= 2 E(N) for every even N. The next pair never costs less than the one before. Odd numbers cost at least the average of their two neighbours, and every even N is a ground state at some chemical potential. The same holds if the two spins feel opposite magnetic fluxes.
2. For on-site repulsion on bipartite graphs with one electron per site, with any orbital magnetic flux: the lowest energy is a convex function of the magnetisation.
3. The method: each state gets a polynomial of a matrix variable. Hopping and on-site attraction create no zeros in the half space of matrices with positive definite imaginary part.
4. Small examples, solved by hand, in which convexity fails: a true magnetic flux (four sites), attraction between neighbours (two sites) and, for the magnetisation of item 2, repulsion on a graph that is not bipartite (five sites).
5. Two inequalities for pair amplitudes between ground states with N-2, N and N+2 electrons.

## Limits

- The paper does not prove superconducting order. Item 5 contains only an implication: if an amplitude for two pairs between ground states stays above a positive constant in large systems, there is order of pairs. This condition is not proved for any model.
- Different densities at equal energy are not excluded: on some bipartite graphs E(N) has linear pieces.
- For on-site repulsion the convexity in N is open. Nothing is proved about positive temperature.
- Item 3 is a version, for states, of the Lee-Yang theorem for fermions of Rayudu, Misawa, Zhao and Takahashi (arXiv:2609.23942), with a different proof; an expert could derive item 1 from their Remark 5. The inequality between odd and even numbers was known (Lieb; D. Lee). We did not find items 1 (for even N) and 2 in the literature, but our search was short.
- The proof has not been reviewed by a human specialist.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # about a minute; last line: ALL VERIFIED

The theorems are proved on paper; the programs test them and check the examples. The paper compiles with `tectonic attractive-hubbard-convexity.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, version 1, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
