# Bose-Einstein condensation in the Bose-Hubbard model at every repulsion: ground states in three dimensions up to density 0.915

Arhan Canli

| file | content |
|---|---|
| `bose-hubbard-every-repulsion.pdf`, `bose-hubbard-every-repulsion.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

Bosons hop between neighbouring sites of a cubic lattice (hopping amplitude 1) and repel each other with strength U on the same site. rho is the number of particles per site and n_0 the density of the condensate. All statements concern ground states with a fixed number of particles in large periodic boxes; the bounds do not depend on the size of the box.

1. Every repulsion 0 < U <= infinity and every density 0 < r_0 <= rho <= 0.915: n_0 >= 0.01 rho up to density 1/2, and n_0 >= 0.0002 rho between 1/2 and 0.915. The box size needed depends on r_0, not on U.
2. One particle per site: a condensate for 0 < U <= 21. (Numerical transition to the insulator: 29.3. An earlier paper of the author has 9, and the insulator for U > 220.)
3. More regions near one particle per site: density 0.915 to 0.92 for U <= 32 and U >= 50; 0.92 to 0.929 for U <= 25 and U >= 70; 0.92 to 1 for U <= 21; 1 to 1.2 for U <= 16. In two dimensions, at bounded U: densities 0.1 to 1, for example one particle per site for U <= 10. A table in the paper has all constants.
4. Three dimensions, every fixed non-integer density: a condensate for all sufficiently large U. How large is not computed.
5. In the regions of 1 to 3 the charge gap is at most a constant divided by the volume.

## Limits

- Between density 0.915 and 1 there is an open region of intermediate U, and above density 1 most of the plane is open. The paper does not prove that insulators exist only at integer density.
- Nothing is proved at positive temperature. Two dimensions: bounded U only, and the ground state of the finite box.
- The size of the box is not computed. The constants are far from optimal.
- The two-copy fold, the uniform opposite twist and the inequality for the density correlations are due to K. Misaki; that the fold works for every on-site repulsion is due to I. D'Ambrosio. For every repulsion at sufficiently small filling, also at positive temperature, the result is due to D. Goel.
- The two programs for densities above 1/2 share the list of boxes, parameters and trial states. A third program certifies the energies of the trial states with exact sums and ball arithmetic.
- AI systems that had not taken part in the work checked the proofs; the paper says what they did. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer and a C++17 compiler. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about half an hour

The programs prove the finite part: the propositions "certified by two programs" and "certificate for higher densities", and one number in the lemma on the energy. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
