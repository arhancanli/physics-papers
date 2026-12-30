# Handedness order in the easy-plane quantum antiferromagnet on the triangular lattice for very large spin, ground state included

Paper: `handedness-triangular-magnet.pdf` (source `handedness-triangular-magnet.tex`), 30 December 2026.

**The question.** In the antiferromagnet on the triangular lattice neighbouring moments want to form angles of 120 degrees. If the exchange favours a plane, this pattern exists in two versions, a left-handed and a right-handed one. Does the whole crystal choose one hand, also for quantum spins and in the ground state?

**The result.** Exchange J (S1 S1 + S2 S2 + D S3 S3) between nearest neighbours, two dimensions, -1/2 < D < 1, g = min(1 - D, 1 + 2D), so g = 1 - D for D >= 0.
- Quantum spins: for every S >= 10^20 / g^6 and all temperatures 0 <= T <= 10^-20 g^6 J S^2, the ground state included, the hands of any two distant blocks of the lattice are correlated with at least 0.95, at every distance and in boxes of every size. The infinite magnet then has at least two equilibrium states (two ground states at T = 0) with opposite hands, and a phase transition at a positive temperature.
- Classical moments in the plane: the same for all T <= J/14, with a simpler proof. (Simulations put the transition near T = 0.5 J.)

**What it does not say.**
- The spin is astronomically large. Magnetic ions have S <= 7/2. The number is an artefact of the proof, but we estimate that no argument of this kind gets below S of about 10.
- The hand is ordered, not the 120-degree directions of the moments. Nothing is shown about the directions; whether they order in the ground state is the question asked by Anderson in 1973, and it stays open.
- The exchange has an easy plane. The isotropic magnet, D = 1, is not covered.
- Temperatures between 10^-20 g^6 J S^2 and the classical range are not treated for finite S.

**Earlier work.** Long-range order in frustrated quantum magnets was proved before: T. Kishi and K. Kubo (1989), collinear order with a weak second-neighbour coupling, by reflection positivity. T. Momoi and M. Suzuki (1992) found exact ground states of the magnet studied here for S = 1/2 at D = -1/2. Order at large spin without reflection positivity, for magnets without frustration, was proved by A. Mishra and A. Senthilkumar (19 December 2026); the use of local operations in the variational principle and of tilted states is taken from there. The same authors (22 December 2026) state order in the ground state on the square lattice for large spin. The plan of the classical part is that of H.-O. Georgii (1981), of whose paper we could read only the abstract. We found no earlier proof of handedness order in the quantum magnet; where we searched is written in Section 1.5 of the paper. HAL, OpenAlex and airr.science were not searched.

**How it is proved.** The energy is a sum over triangles, and a triangle with little energy has a definite hand. A wall between two hands is a chain of triangles with energy at least g J S^2 / 4 each. One removes a wall by turning over one side and filling the gap. The directions on both sides need not fit, but they matter only up to full turns, so they can be led to one common direction on a collar at a cost that grows only like a logarithm. In the quantum model this is an operation on the state (measure the spins near the wall and prepare them again), and the ground state cannot gain energy by an operation. No expansion in time is made; therefore the bound for S does not depend on the temperature.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. The numerical conditions are certified by two separately written programs. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the parts proved by hand)

    bash programs/verify.sh python3 OUTFOLDER

A few minutes, one thread, below 800 MB; numpy, scipy and python-flint are needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `const1.py`, `const2.py` | the numerical conditions of both theorems: ball arithmetic, and exact rational numbers (written separately) |
| `gluing_test.py` | test of Lemma 4.1 (gluing) on configurations with fractal, nested, thin and cornered walls, islands and vortices |
| `quantum_test.py` | tests of the operator inequalities on small systems of spins 1/2 and 1; spin-wave numbers |
| `triangle_test.py` | tests of the two lemmas on one triangle and of Lemma 3.1 |
| `chessboard_test.py` | tests of the reflection argument, simulation of the classical model |
| `wall_test.py` | energy of a straight wall between the two hands (used only for the estimate S of about 10) |
| `verify.sh` | runs everything, and one control that must fail |
| `logs` | outputs of a complete run (30 December 2026) |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
