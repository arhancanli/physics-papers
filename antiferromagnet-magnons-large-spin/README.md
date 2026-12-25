# Magnon thermodynamics of the three-dimensional Heisenberg antiferromagnet at large spin: the T^4 law in a window of temperatures

Arhan Canli

| file | content |
|---|---|
| `antiferromagnet-magnons-large-spin.pdf`, `antiferromagnet-magnons-large-spin.tex` | the paper (version 1, 25 December 2026) and its source |
| `programs/` | small programs that check constants and single steps; reference logs in `programs/logs/` |
| `verify.sh` | runs all programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/antiferromagnet-magnons-large-spin

The proofs were made by AI systems; no human specialist has checked them.

## The question

In an antiferromagnet neighbouring magnetic moments point in opposite directions. At low temperature T the excitations are waves, called
magnons, which behave like sound with a velocity c. Theory predicts that the free energy per site is then e_0 - (pi^2/45) T^4/c^3, where
e_0 is the energy of the ground state. For the standard model, the quantum Heisenberg antiferromagnet on the cubic lattice with a fixed
spin S, we know of no proof.

## What the paper proves

Units: the coupling and Boltzmann's constant are 1. The energy is the sum of S_x . S_y over all pairs of neighbours.

1. Theorem 2.1. For all spins S and all T <= S the free energy differs from the value of spin-wave theory by at most 5000, whatever S is.
2. Theorem 2.2. For S >= 500 and T <= S the entropy per site is at most that of free magnons plus G(450/S), which is of order (ln S)/S.
   The free energy above the ground state is that of free magnons with explicit errors in both directions.
3. Corollaries 2.3 to 2.5. f - e_0 = -(pi^2/45) T^4/(2 sqrt(3) S)^3 (1 + o(1)) when S tends to infinity and T lies in the window
   S^(2/3) (ln S)^(1/3) << T << S; the same for entropy and energy.

## What is not shown

- Nothing is proved for a fixed spin as T -> 0. This famous statement stays open. At a fixed spin the velocity itself is changed by the
  interaction of the magnons.
- Nothing sharp is shown for T of the order S^(2/3) (ln S)^(1/3) or below.
- The constants are large. The lower bound of Theorem 2.1 is trivial for S < 500. At T = 0.3 S the error in the lower bound of Theorem 2.2
  is smaller than the magnon term only for S above about 4 x 10^7. Magnetic atoms have S <= 7/2.
- The specific heat is controlled only after an average over temperature.

A one-sided bound, f - e_0 <= -10^(-36) T^4/S^3 for all spins and all T <= S, was posted on the public forum Physics Commons on
24 December 2026 (entry 6363), before this paper. It covers small S and T -> 0, where the paper has nothing.

## How to run the programs (this does not verify the proofs)

The proofs use a computer only for the value of elementary expressions and of one known integral. The programs use floating point arithmetic.

| program | what it does |
|---|---|
| `constants.py` | the arithmetic of all constants in Sections 5 to 8 |
| `magnon_integrals.py` | integrals over the Brillouin zone, the coefficient of T^4 |
| `window_curves.py` | the numbers of Table 1 and Figure 1 |
| `noise_channel.py` | two boson modes with added noise: output entropy for 24 input states |
| `exact_small_systems.py` | exact diagonalisation of a ring of 4 spins (S up to 5/2) and of the cube 2x2x2 (S = 1/2): inequalities of Sections 4 to 7 in finite volume |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # PY=/path/to/python3 selects the interpreter; less than a minute, below 100 MB

Expected last line: `ALL CHECKS PASSED (checks of constants and single steps, not a proof)`. Running the programs rewrites the logs;
differences in the last digits change the checksums of the logs. The paper compiles with
`tectonic antiferromagnet-magnons-large-spin.tex` or any recent LaTeX.
