# The energy of a phase twist in the quantum rotor model of Josephson junction arrays

| file | content |
|---|---|
| `rotor-twist.pdf`, `rotor-twist.tex` | the paper (version 1) and its source |
| `programs/` | two programs for the constants, tests, controls, Monte Carlo, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Islands on a periodic lattice of side L, charging energy (U/2) n^2 on each island, Josephson energy J between neighbours, no offset
charges. In the units of the paper *Phase order at arbitrary offset charges and Coulomb blockade in Josephson junction arrays*
(folder `josephson-arrays`), U/J = 2 E_C/E_J.

The numbers 4.82, 9.64, 8 and 12 below are the ones of that paper. There they bound the ranges of long-range order and of a charge
gap. New is what they say about a twist of the phase by a fixed angle phi across the array, and about the neutral part of the spectrum.

1. Phase-rigid: for U/J < 4.82 (two dimensions) and U/J < 9.64 (three dimensions) the twist costs an energy between two explicit
   multiples of J phi^2 L^(d-2), for all |phi| <= pi and all large even L. In three dimensions this persists at low temperature.
2. An explicit lower bound for every even L >= 4 and every gauge field, from which item 1 follows.
3. Insulating (gapped), which means here only what this item says: for U/J > 8 and U/J > 12 the cost is exponentially small in L. The ground state without twist is unique, with a
   gap of at least sqrt(U(U-4dJ))/2 for charged and twice that for neutral excitations, for every L.
4. For U/J > 16d there is a gap in every gauge field.
5. One threshold: a single value of U/J below which the cost has the order phi^2 L^(d-2) and above which this fails along a sequence
   of sizes. It lies between 4.82 and 8 (d = 2) and between 9.64 and 12 (d = 3). Its value is not determined.

## Limits

- Nothing is proved about resistance, conductivity, critical currents or moving vortices. The word superconductor is not used for the result.
- No offset charges, no capacitance between islands, no dissipation, equal junctions. Real arrays have all of these (Section 1.2).
- Two dimensions at positive temperature: no phase rigidity is proved. No limit of L^(2-d) times the cost, no exact square law.
- At a nonzero twist and 4d < U/J <= 16d only the charge gap is proved, not a gap above the neutral ground state.
- Between the two ranges only item 5 is proved. The Monte Carlo values 5.73(6) and 10.13(5) are our own runs on small lattices, not
  peer-reviewed, and not part of any proof.
- The search for earlier work was limited. The tools are known. Closest related work: Grover (arXiv:2612.19847) for electrons,
  D'Ambrosio (doi:10.5281/zenodo.25542902) for lattice bosons.
- No human specialist has reviewed the proofs. Programs certify three constants; everything else is proved in the text and has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # 16 runs; last line: ALL VERIFIED

A C compiler is needed for one of the runs (the check of the Monte Carlo program).
