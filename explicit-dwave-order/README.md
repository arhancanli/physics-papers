# Long-range order of d-wave electron pairs at explicit couplings in a designed, finely tuned lattice of plaquettes with localised electrons

| file | content |
|---|---|
| `main.pdf`, `main.tex` | the paper and its source |
| `programs/` | the programs, see below |
| `logs/` | reference output |
| `verify_all.sh` | runs everything, with the inputs that must be refused |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files |

## What the paper proves

Four square plaquettes sit at every point of Z^3. Each plaquette has one more electron, localised on two extra places. lambda is the hopping between neighbouring blocks, in units of the hopping on a plaquette; U = 5, t_p = 6, and the repulsion V satisfies 9 lambda^2 <= V_c - V <= 18 lambda^2, V_c = 7.3608139250... So V has to follow lambda; at a fixed V the theorem covers only couplings within a factor sqrt(2).

- Ground states (average, half filling): off-diagonal long-range order of electron pairs for every 0 < lambda <= 1/1500.
- Gibbs states with one localised electron on each plaquette: the same for every 0 < lambda <= 1/2000 and 0 < T <= lambda^2/4, and for lambda <= 1/3000 up to T = lambda^2/2.
- The pair field changes sign when every plaquette is turned by ninety degrees, an exact symmetry of the Hamiltonian. "d wave" means this symmetry and nothing else. Pairs of another symmetry inside one plaquette are shown to be small.

All for sufficiently large volumes, uniformly in the volume.

## Limits

- The model is designed for the proof and finely tuned. V is prescribed to 5 parts in 10^7 at lambda = 1/1500, for smaller lambda more finely. Several other conditions must hold exactly; Table 1 of the paper lists all of them. Nothing is said about materials.
- The attraction comes from the localised electron: from its repulsion with the mobile electrons together with an attractive one-body potential of exactly -4V. Without it a plaquette with U = 5 does not bind pairs.
- The hopping between plaquettes acts only in two of the four orbitals of a plaquette, with 16 equal amplitudes between neighbouring blocks and flux pi.
- Half filling only. Coupling and temperature are tiny in units of the hopping.
- The volume from which on the bounds hold is not computed. No stiffness, no magnetic response, no uniqueness of the ground state. The theorem does not say that the model is a superconductor.
- The proof rests on one theorem (Gaussian domination) from earlier papers. The form that is used, Proposition 3.4, is proved in Lean 4 for the Hamiltonian (1.2) itself, with exactly half filling and one localised electron on each plaquette; the Lean files are in the folder `explicit-pair-order/lean/` of the companion paper. All later steps, from the infrared bound to Theorem 1.1, and the computer-assisted bounds are not part of the formal proof.
- No human specialist has examined the proof.

## Changes

Version 2, 23 December 2026: the statements on what is checked formally are updated (abstract, Section 1.6, Section 3, one reference). The theorem, the proofs, the constants and the programs are those of version 1 (23 December 2026).

## Programs

| program | content | kind |
|---|---|---|
| `certificate_a.py` | Table 2 and the seven end points of Table 3 | proof; inequalities in ball arithmetic, matrices of one plaquette in floating point with pads and with residuals checked in balls |
| `certificate_b.py` | the same, written separately, no common code; `--budget` prints Table 4 | proof; inequalities in ball arithmetic, matrices in floating point with pads |
| `unit_enclosures.py` | certified enclosures of all numbers of one plaquette, for the whole window of V (one second) | proof; ball arithmetic from exact matrix elements |
| `certificate_c.py` | the seven end points of Table 3, started from `unit_enclosures.py` (twelve seconds) | proof; ball arithmetic only |
| `compare_pads.py` | the pads of A and B against these enclosures | check |
| `test_two_plaquettes.py` | two plaquettes with all electrons, compared with the second-order formula (3.4) | test, floating point |

Section 10.2 of the paper says exactly what is interval arithmetic and what is not. Python 3.11 or newer; tested with numpy 2.5.4, scipy 1.18.1 and python-flint 0.9.0. In this folder:

    shasum -a 256 -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify_all.sh python3        # about five minutes, below 300 MB; last line: ALL VERIFIED

The paper compiles with `tectonic main.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
