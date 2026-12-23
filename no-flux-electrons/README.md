# No magnetic flux in the ground state below a positive applied field, for designed lattices of electrons with on-site repulsion or attraction

| file | content |
|---|---|
| `no-flux-electrons.pdf`, `no-flux-electrons.tex` | the paper (version 2, 24 December 2026) and its source |
| `programs/` | four programs that the proof uses, with controls, five separate sets of tests, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## Changes

**Version 2, 24 December 2026**

1. Correction. Version 1 said, in the abstract, in the table of Section 2.7, in Section 2.10 and here, that the written proof cannot reach lambda above 10^(-1400)
   for block (I), and in Section 2.10 that H_0 is then below 10^(-2800) g^2. As an upper limit this was wrong. It was the count for keeping half of the constant a_*; a smaller a needs shorter
   slots of imaginary time and so reaches further. The old count also put both letters of a word at the same end of the slot, which gives too small a norm.
   The corrected numbers are 10^(-1280) and 10^(-2560) g^2; for (II) and (III) the same correction gives about 10^(-6) U in the place of about 10^(-7) U.
   No theorem and no proof is affected. The program `four_blocks` no longer prints the old count; the new one is in `five_blocks`.
2. New: block (IV), seven sites with on-site repulsion and site energies, and its programs `cert1`, `cert2`, `five_blocks`. The Hamiltonian of a block and
   condition (P1) now allow site energies; the proofs are the same.

**Version 1, 24 December 2026.** First version.

## What the paper proves

Electrons with spin on a periodic cubic lattice of small designed blocks, exact half filling, zero temperature. They hop inside a block, and weakly,
with amplitude lambda, between neighbouring blocks. The only interaction is an on-site one. A classical static magnetic field with its own
energy (1/2g^2) sum (B_p - H_p)^2 acts on the hops between blocks; the total energy is minimised over the field.

1. No field lowers the energy of the electrons.
2. If the pairs of a block hop more easily between blocks than they repel each other there, and lambda is below a threshold, there is
   H_0 > 0, independent of the volume, such that for |H| < H_0 and all large even L the state of lowest total energy has B = 0 on every
   square of the block lattice. Flux is counted in units h/2e.
3. Examples: (I) a block of five sites with an on-site **repulsion** only, which binds a pair by the motion of its electrons;
   (II), (III) three or five orbitals with a strong on-site attraction, which binds the pairs by itself; (IV) a block of seven sites with an on-site
   repulsion **and** designed site energies of nearly half the repulsion. In (IV) the site energies are necessary, and the pair exists only for a repulsion
   between about 3.74 and 4.46 (floating point; unit: the largest hopping). Its pairs are bound more strongly than in (I).
4. A more explicit form for (II), (III) and (IV), and, for a second model in which the hopping of pairs is put in by hand, an explicit condition
   on the couplings and an explicit bound for the field.

## Limits

- The threshold for lambda is not computed. For block (I) the proof makes it astronomically small: by a rough count below 10^(-1280). For (IV) the same count
  of one condition excludes only values above about 10^(-5), for (II) and (III) above about 10^(-6) U. These are upper limits for what the written proof can
  give, not values of the threshold. H_0 is of order lambda^2. For block (I) the theorem is a statement of existence without any physical size.
- Blocks, site energies, signs (flux pi through the squares), contact orbitals and exact half filling are designed. The paper lists everything that is put in by hand.
- The pairs are bound inside a block before the blocks are coupled. Nothing is said about pairs larger than a block or about the theory of
  Bardeen, Cooper and Schrieffer.
- For equal on-site repulsion without site energies, at half filling on a bipartite lattice, order of pairs is excluded (Fauseweh, arXiv:2612.34872). Blocks (I) and (IV)
  contain triangles, so this theorem does not apply to them. The attractive Hubbard model with one orbital per site, for which order without a field is
  known (Mishra and Senthilkumar, arXiv:2612.23527), is not covered here.
- A torus: no surface, nothing about currents, a penetration depth, positive temperature, or states that are not of lowest total energy.
- The field is static and classical, acts only between blocks, and does not act on the spin. No Coulomb force between different sites.
- Vanishing bulk induction in a microscopic lattice model of fermions was proved before, for a different model (Bru and de Siqueira Pedra, 2013).
  The search for earlier work was limited.
- No specialist from outside has reviewed the proofs. They are proofs on paper. The programs certify four sets of numbers; the tests are floating point.
  Block (I) rests on a computer-assisted statement of the paper in the folder `pair-order-triangles` of the same collection.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 1           # 35 runs, about 15 minutes; last line: ALL VERIFIED

Without a working Python with these packages the script prints FAILED and ends with exit status 1.
