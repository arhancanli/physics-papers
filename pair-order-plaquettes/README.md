# Pair order in plaquette Hubbard models with an alternating block potential, and Néel order at flux π

| file | content |
|---|---|
| `main.pdf`, `main.tex` | the paper and its source |
| `certificate/` | the programs behind Table 1, Table 2 and the integrals, controls, reference logs and a README of its own |
| `lean/` | formal proof in Lean 4 of the basic inequality (Theorems 4.1 and 4.2) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

This paper is the companion of "Pair long-range order in a half-filled repulsive Hubbard model on a non-bipartite lattice", folder `pair-order-triangles` of
<https://github.com/arhancanli/physics-papers>. The basic inequality (Gaussian domination for two-electron words) is proved there.

## What the paper proves

1. Take electrons with on-site repulsion U on blocks of two 2x2 plaquettes at the points of the cubic lattice, coupled by a small hopping λ between equal sites of neighbouring blocks, with flux π and with a potential that alternates from block to block: for nine values of U from 1/2 to 9/2 there is long-range order of electron pairs, d-wave on each plaquette, at every fixed λ below some λ₀, uniformly in the volume, at all temperatures 0 ≤ T ≤ θλ² with θ from Table 1.
2. In two dimensions the same holds at temperature zero for blocks of sixteen plaquettes, for the same nine values of U, if the hopping between the plaquettes of a block is small enough.
3. Both statements are cases of one theorem on any block that has two degenerate ground states which differ by an electron pair, if the anisotropy Δ of the pair exchange is below 1 (three dimensions) or below 0.12445 (two dimensions).
4. The half-filled repulsive Hubbard model on the cubic lattice with flux π through every unit square has Néel order for 0 ≤ T ≤ 0.29 t²/U, for all U/t above some constant.

## Limits

- The potential is of order one, has opposite signs on neighbouring blocks, and has to be tuned to within order λ². Lemma 10.1 shows that blocks of this kind (bipartite, repulsive) cannot do without a potential.
- The hopping between blocks has flux π. Zero flux is not covered.
- λ₀ is not computed and is certainly extremely small. In two dimensions the bound on the hopping inside the block is not computed either. No realistic parameter is covered.
- The mean density is exactly one electron per site: half of the blocks are poorer in electrons, the other half richer by the same amount.
- One plaquette per block is not enough for the proof.
- The pairs exist on a block before the blocks are coupled. The theorem is about their phase coherence. A Meissner effect or a superfluid stiffness is not proved.
- The Néel theorem needs an unphysically large U/t: the constant is not computed, and a rough count gives 10¹² or more. For the standard model without flux, Néel order at positive temperature was announced by D. Goel (doi:10.5281/zenodo.25349472), and in the ground state by A. Mishra and A. Senthilkumar (arXiv:2612.23527). We have not checked these preprints and use nothing from them.
- Part 1 and part 2 are computer-assisted. The programs check statements about one block, about one link and about two integrals. That these imply the order is proved in the text, and this part has to be read.
- The formal proof in Lean covers the basic inequality only (Theorems 4.1 and 4.2, the first with Z >= 0, the second including the limit of the time slicing), at positive temperature; the last statements of the two theorems, on Z^(j) and on E(N), are not covered. Pair order, Néel order and the numbers of the tables are not verified in Lean.
- The proof has not been reviewed by a human specialist.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS             # or: sha256sum -c SHA256SUMS
    cd certificate
    python3 -m pip install -r requirements.txt
    sh verify.sh my_logs                    # all programs and controls, one after the other, about 50 minutes on the machine of the reference logs

The last line must be `58 logs compared, 0 differences, 0 missing`, and the line `RESULT TABLES OK` must appear below the printed tables.
Single parts of about two minutes each: `sh verify.sh my_logs row4` runs both programs for the example of Section 2.6 (U = 2). `certificate/README.md` describes the parts.

The Lean files are built with `lake exe cache get` and `lake build` in `lean/`, see `lean/README.md`.

To compile the paper: `tectonic main.tex`, or `pdflatex main.tex` three times.

## Author, licence, use of AI

Arhan Canli, version 3, 23 December 2026 (version 1: 22 December 2026). Paper, programs, logs and Lean files: CC BY 4.0, see `LICENSE`.

Version 3 (23 December 2026): the work of C. Kremer on two-hole binding on a chain of four-site Hubbard rings (doi:10.5281/zenodo.25159312) is cited. No theorem, proof, constant or program has changed.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has reviewed the proof yet. Corrections are welcome.
