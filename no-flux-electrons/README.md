# No magnetic flux in the ground state below a positive applied field, for designed lattices of electrons with on-site repulsion or attraction

| file | content |
|---|---|
| `no-flux-electrons.pdf`, `no-flux-electrons.tex` | the paper (version 5, 25 December 2026) and its source |
| `programs/` | six programs that the proof uses, with controls, seven separate sets of tests, the test program `block_v`, reference logs, and a README of its own |
| `lean/` | proofs in Lean 4 of a short form of Theorem 2.4 for **two** blocks, with a README of its own: one block with attraction, begin with `NoFluxElectronsStatement.lean`; one block with the same repulsion on every site and with site energies, begin with `RepulsiveElectronsStatement.lean`. One page each |
| `LICENSE` | CC BY 4.0; the folder `lean/` is under the Apache License 2.0, see `lean/LICENSE` |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## Changes

**Version 5, 25 December 2026**

1. New: a formal proof in Lean 4 of the short form of Theorem 2.4 for one designed block in which the only interaction is a repulsion, equal on all sites. Site energies are put in by hand and are essential. lambda_0 is not computed.
   This is not a proof that anything is a superconductor. The block is block (V) of the paper (five sites), the theorem is Theorem 15.1 in the new Section 15.4: with U = 40 on every site there is lambda_0 > 0 such that for 0 < lambda <= lambda_0, every g > 0
   and every |H| < H_1, 1/H_1 = 1/pi + 10^5 pi/(g^2 lambda^2), **every** state of least total energy has B = 0 on **every** square of the block lattice, once the lattice is large; for all numbers of electrons together and at exactly half filling.
   No term of the Hamiltonian is an attraction, but on one site the site energy overcompensates the repulsion, and the block is finely tuned: in floating point the pair exists only for 39.635 < U < 40.287.
   The amplitude of the hopping between the sites 0 of neighbouring blocks is 900 lambda, and the number 10^5 depends on the units.
2. Brought up to date: version 4 said that the absence of flux is not proved in Lean for any block with repulsion. This is now true for blocks (I) and (IV) only. Three more works of others are compared in Section 2.12.
3. Clearer words: "no two electrons attract each other" in blocks (I) and (IV) now reads "no term is an attraction"; the pair of a block is an effective attraction.

No theorem, proof or number of version 4 is changed, all its theorems, equations, tables and sections keep their numbers. The program `block_v` is new, the others are unchanged.

**Version 4, 24 December 2026**

1. New: the folder `lean/` and Section 15.3. For block (II) (three orbitals with an on-site **attraction** U) at the hopping t = 31/224 U a short form of Theorem 2.4 with (2.14), (2.15) is proved in Lean 4,
   from the Hamiltonian to the state of least energy (units: U = 1):
   there is lambda_0 > 0 such that for 0 < lambda <= lambda_0, every g > 0 and every |H| < H_1, 1/H_1 = 1/pi + 10^4 pi/(g^2 lambda^2), **every** state of least total energy has B = 0 on **every** square
   of the block lattice, once the lattice is large. This holds for all numbers of electrons together and at exactly half filling. lambda_0 is **not** computed, and the constant is about 140 times smaller than in the paper.
   **Not** in Lean: this theorem for blocks with repulsion or for block (III), the field H_0, Theorem 2.5 (second model), Theorem 2.6 (explicit threshold).
2. Brought up to date: version 3 said in Section 2.12 that only Theorem 12.1 had been proved in Lean, and here that the proofs are proofs on paper.

No theorem, proof or number of version 3 is changed, all its theorems, equations and sections keep their numbers, and the programs are unchanged.

**Version 3, 24 December 2026**

1. New: Theorem 2.6, an explicit threshold for block (II) (three orbitals with an on-site **attraction** U) at the hopping t = U/8 inside the block, computer-assisted:
   for lambda <= 10^(-4) U, every even L >= 10^5 and every gauge field A, E(A) - E(0) >= K [a M(A) - 1/2] with K = lambda^2 J_0/2, a = 3.4 * 10^(-4); an explicit field H_2, and an explicit
   size of the box. What the numbers mean stands next to the theorem (Section 2.10); the proof is Appendix A; new programs `block2_constants`, `block2_sum`, `six_*`, `seven_*`.
2. Brought up to date: versions 1 and 2 said in several places that no threshold is computed. This is now true for blocks (I), (III) and (IV) only.
3. A negative statement, in floating point: for block (IV) the method of Appendix A gives no useful number.

No theorem, proof or number of version 2 is changed, and all its theorems, equations and sections keep their numbers.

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
   between about 3.74 and 4.46 (floating point; unit: the largest hopping). Its pairs are bound more strongly than in (I). (V) a block of five sites with an on-site
   repulsion and site energies, two of which exceed half the repulsion; finely tuned, made for the formal proof.
4. For block (II) at t = U/8 everything is explicit: lambda <= 10^(-4) U, L >= 10^5 + 2 g^2 K, and |H| < H_2 = 0.99 [pi/(a g^2 K) + 1/pi]^(-1), with K = lambda^2 J_0/2 and a = 3.4 * 10^(-4).
5. A more explicit form for (II), (III), (IV) and (V), and, for a second model in which the hopping of pairs is put in by hand, an explicit condition
   on the couplings and an explicit bound for the field.

## Limits

- The explicit numbers for block (II) are tiny. For U = 1 eV, lambda = 10^(-4) eV and blocks at a distance of 0.4 nm the bound H_2 is 2.7 * 10^(-11) T, two million times weaker than the
  field of the earth. It is a lower bound for the field at which flux can enter, not the critical field. In samples smaller than about 9 mm (2.2 * 10^7 blocks) it says nothing new, because
  there the quantisation of the flux and E(A) >= E(0) already exclude flux. The inequality for E(A) is empty for M(A) < 1471. The margin of the proof is 3.6 per cent of the gain.
  The pairs of this block are put in by an attraction; nothing follows for repulsion.
- For the other blocks the threshold for lambda is not computed. For block (I) the proof makes it astronomically small: by a rough count below 10^(-1280). For (IV) the same count
  of one condition excludes only values above about 10^(-5), for (III), and for (II) with small t/U, above about 10^(-6) U. These are upper limits for what the general proof can
  give, not values of the threshold. H_0 is of order lambda^2. For block (I) the theorem is a statement of existence without any physical size.
- Blocks, site energies, signs (flux pi through the squares), contact orbitals and exact half filling are designed. The paper lists everything that is put in by hand.
- The pairs are bound inside a block before the blocks are coupled. Nothing is said about pairs larger than a block or about the theory of
  Bardeen, Cooper and Schrieffer.
- For equal on-site repulsion without site energies, at half filling on a bipartite lattice, order of pairs is excluded (Fauseweh, arXiv:2612.34872). Blocks (I), (IV) and (V)
  contain triangles, so this theorem does not apply to them. The attractive Hubbard model with one orbital per site, for which order without a field is
  known (Mishra and Senthilkumar, arXiv:2612.23527), is not covered here.
- A torus: no surface, nothing about currents, a penetration depth, positive temperature, or states that are not of lowest total energy.
- The field is static and classical, acts only between blocks, and does not act on the spin. No Coulomb force between different sites.
- Vanishing bulk induction in a microscopic lattice model of fermions was proved before, for a different model (Bru and de Siqueira Pedra, 2013).
  The search for earlier work was limited.
- No specialist from outside has reviewed the proofs. Except for what is in `lean/`, they are proofs on paper. The Lean proof has been accepted by the kernel of Lean and by a second proof checker, `nanoda`; the unchanged proof is refused for
  changed statements. This holds for the block with attraction, (II). For the block with repulsion and site energies, (V): the kernel of Lean accepts the proof. It was also built from an empty folder on a second machine, `nanoda` accepts it, and the unchanged proof is refused for changed statements.
  Each of the two statements is written on one page. The pages have been read by AI systems that had not written the proofs, and by no human specialist. The absence of flux for blocks (I) and (IV) is not in Lean. The programs certify five sets of numbers; for the fifth, block (II), some sums
  and one maximum are in double precision with a safety factor (Section 15.1). The tests are floating point.
  Block (I) rests on a computer-assisted statement of the paper in the folder `pair-order-triangles` of the same collection.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 1           # 60 runs, about 20 minutes, up to 630 MB of memory; last line: ALL VERIFIED
    python3 block_v.py                   # block (V), floating point, a few seconds; last line: ALL AS QUOTED

Without a working Python with these packages the script prints FAILED and ends with exit status 1.

The Lean proofs are compiled as described in `lean/README.md` (about two hours, up to 11.6 GB of memory, after the download of Mathlib).
