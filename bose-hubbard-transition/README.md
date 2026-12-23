# Condensate and insulator in the Bose-Hubbard model at the same integer density

| file | content |
|---|---|
| `bose-hubbard-transition.pdf`, `bose-hubbard-transition.tex` | the paper (version 2.2) and its source |
| `programs/` | the programs for the computer-assisted steps, tests, controls, reference logs and a README of its own |
| `lean/` | a formal proof in Lean 4 of one case of the condensate theorem, with a README of its own |
| `LICENSE` | CC BY 4.0; for `lean/` Apache 2.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Bosons hop with amplitude 1 between neighbouring sites of a periodic box of side L in d dimensions and repel each other with
energy U n(n-1)/2 on a site; there is no bound on the occupation numbers. All statements hold with bounds that do not depend on L.

1. Condensate, ground state, d = 3 and d = 2. At one particle per site and 0 < U <= 9 (d = 3) or 0 < U <= 3.35 (d = 2), more than
   26 (respectively 30) percent of the particles have momentum zero in all large boxes. The same kind of statement holds at every
   integer density k for U <= 4.5(k+1) (d = 3) and U <= 1.67(k+1) (d = 2), and at a list of other densities.
2. Condensate at low positive temperature in d = 3, for the same U and densities, below a temperature that is not computed.
3. Insulator, ground state. At integer density k and U > U1 = 61 d (k+1) there is a charge gap of at least U - U1, no
   condensate, and the one-particle density matrix decays exponentially. For one particle per site U1 = 220 (d = 3) and
   147 (d = 2) suffice.
4. A gap between the ground state and the other states with the same number of particles, for U > 122 d (k+1); this is 732 (d = 3)
   and 488 (d = 2) at one particle per site. Between U1 and this value only the charge gap and the decay are proved.

So for one Hamiltonian and one density the condensate fraction is bounded below for small U and zero for large U, and at least one
transition lies in between. We know of no earlier proof of both phases for this model at one integer density; our search was limited.

## What has been checked in Lean

Checked in Lean 4 (Mathlib, standard axioms only): for d = 3, one particle per site, 0 < U <= 5.5 and L >= 30000, every ground state
has more than 30 percent of its particles at momentum zero. The range up to U = 9, other densities, d = 2, the charge gap, positive
temperature and the insulator theorem of this paper (U > 220) are not checked in Lean. A weaker statement about the insulator (U >= 468,
another proof), and with it both phases of one model, has been checked since: see the folder bose-hubbard-two-phases.

Changes in version 2: this formal proof, the section of the paper that describes it, one sentence in the abstract, and a paragraph on
the gas in the continuum in the discussion of earlier work. The theorems, the proofs, the constants and the programs are those of version 1.
Version 2.1 only brings the sentences about Lean and the insulator up to date.
Version 2.2 cites two works of 22 December 2026: S. Farhat, M. Lemm, D. Périce and S. Petrat on the mean-field functional, and S. Zhang on the dilute gas.

## Limits

- Nothing is proved for 9 < U <= 220 (d = 3) or 3.35 < U <= 147 (d = 2) at one particle per site. Numerically the transition is
  near 29.3 and 16.7.
- It is not proved that there is a single critical value. Nothing is proved about the order of the transition or its exponents.
- Condensation is not superfluidity. Nothing is proved about superfluid density or flow.
- The box size from which the bound of item 1 holds is large. It is stated as a number only in the case checked in Lean.
- Insulating phases at large U were known in substance (quantum Pirogov-Sinai theory; Yarotsky; Fernandez, Froehlich and
  Ueltschi). The folding of two copies is due to K. Misaki and, for soft-core bosons, to I. D'Ambrosio. The paper says in detail
  what is taken from whom.
- No human specialist has reviewed the proof. The programs check finite inequalities only; that these imply the theorems is proved
  in the text, and outside the case checked in Lean this part has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # about one minute; last line: ALL VERIFIED

The formal proof: see `lean/README.md` (Lean 4.35.0 with Mathlib v4.35.0; `lake exe cache get`, then `sh build.sh`).
