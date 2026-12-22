# Condensate and insulator in the Bose-Hubbard model at the same integer density

| file | content |
|---|---|
| `bose-hubbard-transition.pdf`, `bose-hubbard-transition.tex` | the paper (version 1) and its source |
| `programs/` | the programs for the computer-assisted steps, tests, controls, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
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

## Limits

- Nothing is proved for 9 < U <= 220 (d = 3) or 3.35 < U <= 147 (d = 2) at one particle per site. Numerically the transition is
  near 29.3 and 16.7.
- It is not proved that there is a single critical value. Nothing is proved about the order of the transition or its exponents.
- Condensation is not superfluidity. Nothing is proved about superfluid density or flow.
- The box size from which the bound of item 1 holds is large and not stated as a number.
- Insulating phases at large U were known in substance (quantum Pirogov-Sinai theory; Yarotsky; Fernandez, Froehlich and
  Ueltschi). The folding of two copies is due to K. Misaki and, for soft-core bosons, to I. D'Ambrosio. The paper says in detail
  what is taken from whom.
- No human specialist has reviewed the proof. The programs check finite inequalities only; that these imply the theorems is proved
  in the text, and this part has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # about one minute; last line: ALL VERIFIED
