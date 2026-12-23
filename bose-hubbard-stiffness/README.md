# Strictly positive superfluid stiffness in the ground state of the Bose-Hubbard model at weak repulsion

| file | content |
|---|---|
| `bose-hubbard-stiffness.pdf`, `bose-hubbard-stiffness.tex` | the paper (version 1.3; versions 1.1, 1.2 and 1.3 only add credits, see "Other work" and "The gas in the continuum") and its source |
| `programs/` | the two programs for the computer-assisted step, tests, controls, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

Companion of "Condensate and insulator in the Bose-Hubbard model at the same integer density" (folder `bose-hubbard-transition` of
https://github.com/arhancanli/physics-papers), whose theorems are used.

## What the paper proves

Bosons hop with amplitude 1 between neighbouring sites of a periodic box of side L in d dimensions and repel each other with energy
U n(n-1)/2 on a site. The number of particles is fixed. The stiffness is the second derivative of the ground state energy in a twist
of the hopping phases in one direction whose profile depends only on the other directions: the static transverse response.

1. At every size L >= 3 the stiffness is bounded below by an explicit expression in the momentum distribution of the ground state,
   which tends to n0^2/(2 rho) if there is a condensate of density n0 and the other modes are weakly occupied.
2. At one particle per site it is strictly positive, uniformly in the volume and in the profile, for 0 < U <= 9 (d = 3) and
   0 < U <= 3.35 (d = 2). The lower limit for large L is at least 0.0338 and 0.045; for smaller U it is larger (table in the paper).
   The same kind of statement holds at every integer density k for U <= 4.5(k+1) (d = 3) and U <= 1.67(k+1) (d = 2).
3. For uniform twists of finite size that tend to zero slowly with L the energy grows at least quadratically, with the same constant.
4. In the insulator at integer density k the energy depends on a uniform twist only by exponentially small amounts for
   U > 61 d (k+1) (at one particle per site 220 for d = 3, 147 for d = 2). The stiffness tends to zero,
   first L to infinity and then q to zero, for U > 122 d (k+1) (at one particle per site 732 and 488).

## Limits

- The stiffness is a quantity of linear response. The relevant evidence is the bound for all transverse wave vectors q, where first
  L tends to infinity and then q to zero. The second derivative for the uniform twist in a fixed box alone would not be enough.
- Lieb, Seiringer and Yngvason (2002) define superfluidity by a quadratic law for finite twists with an error that is uniform in the
  number of particles. This is not proved here: item 3 covers only twists that tend to zero.
- Nothing is proved about critical velocities or persistent currents.
- 0.0338 and 0.045 are limits for large boxes, not values for every box. For every single box only some positive constant is proved.
  The constants are not sharp: the method loses a factor 2 even without interaction.
- Nothing is proved for 9 < U <= 220 (d = 3) and 3.35 < U <= 147 (d = 2) at one particle per site, and nothing on the second
  derivative between 220 and 732 (147 and 488). All statements concern the ground state.
- The lower bound n0^2/(2 rho) and its method of proof are due to I. D'Ambrosio (hexagonmath.org, 2612.05908, 22 December 2026, a
  preprint that has not been reviewed). It treats the grand canonical model and has hypotheses: condensation alone implies that the
  stiffness stays positive; for the value n0^2/(2 rho) no other mode may be macroscopically occupied either. New here are the fixed
  particle number, the explicit errors at every L, both hypotheses as theorems and therefore item 2, and items 3 and 4. The paper
  says in detail what is taken from whom.
- No human specialist has reviewed the proof. The two certifying programs check finite inequalities only; that these imply the
  theorems is proved in the text, and this part has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # a few minutes; last line: ALL VERIFIED
