# Brus' formula with a fixed dielectric constant for an electron and a hole in a lattice ball of harmonic dipoles

Arhan Canli

| file | content |
|---|---|
| `brus-hamiltonian-dielectric-ball.pdf`, `brus-hamiltonian-dielectric-ball.tex` | the paper (version 1, 25 December 2026) and its source |
| `programs/` | checks of the formulas on small systems, the constants, and the data of Figure 1 |
| `logs/` | output of these programs from our run |
| `verify.sh` | repeats the runs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## What the paper proves

Tiny crystals of a semiconductor, called quantum dots, need more energy to excite an electron when they are smaller. A formula of Brus (1984) describes this. An
electron and the hole it leaves move in a ball of radius R. They pay the confinement energy pi^2/(2 mu R^2), they attract each other with strength
e^2/eps, and they polarize the surface of the ball. The dielectric constant eps is usually put in by hand, as a property of a continuous medium.

The paper derives eps in a model. One electron and one hole live on the points of a cubic lattice inside a ball with hard walls. On every lattice
point sits an atom that can be polarized: a quantum harmonic dipole. All electric forces between the charges and dipoles of different atoms are kept.

1. The lowest energy is a constant that does not depend on R, plus the ground-state energy of the two-particle Hamiltonian of Brus with all image
   charges, up to an error C R^(-9/4). The size-dependent part itself is of order R^(-2). (Both in units in which the hopping energies of
   electron and hole are fixed.) R may be comparable with the Bohr radius. The atoms and the charge can be kept fixed; the effective masses
   of electron and hole must then be small, between the orders 1/R^2 and 1/R, and they change together with R.
2. For smaller R this becomes the formula of Brus: constant + pi^2/(2 mu R^2) - 1.786 e^2/(eps R) + kappa(eps) e^2/R, and for
   R^(-2) << e^2 << R^(-1) every term is larger than the error.
3. eps is given by the formula of Clausius and Mossotti and does not change with R. It may be any number for which the lattice of dipoles is
   stable: up to 7.4 by a proof by hand in the paper, up to 11.79 by the numbers of Costabel, Dauge and Nedaiasl (2023).

## What is not shown

- Nothing about a real quantum dot or a real material. The atoms are harmonic; this is essential for the proof.
- There is one electron and one hole, two distinguishable particles. There is no filled band and no spin.
- There is no periodic potential. The effective masses are put in by hand.
- If masses and charge stay fixed while the ball grows, as in one given material, the question is open.
- The constants in the error bounds are not computed, so there is no statement about a ball of a given size.
- The medium outside is vacuum, and the walls are hard. Nothing is said about the colour or the absorption of light.

## Earlier work

The formula and the two-particle Hamiltonian are due to Al. L. Efros and A. L. Efros (1982) and L. E. Brus (1983, 1984). The model is a lattice form of the electronic polaron of
Toyozawa (1954) and Haken (1958). Cancès and Lewin (2010) and Lewin and Rougerie (2013) derived the macroscopic dielectric response of periodic crystals of electrons in
a mean-field model. The discrete dipole lattice and its stability were studied by Costabel, Dauge and Nedaiasl (2023). The companion
paper `brus-law-many-electrons` (https://github.com/arhancanli/physics-papers/tree/main/brus-hamiltonian-dielectric-ball) treats all electrons, but only for a weak force, where eps tends to 1. Section 1.6 of the paper compares these and other works.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    PY=python3 sh verify.sh out          # about one minute
    FULL=1 PY=python3 sh verify.sh out   # about six minutes, with the balls of 5497 and 9093 atoms as in Figure 1

Needed: Python 3.9 or newer with numpy and scipy, 300 MB of memory. The last line of a good run is `ALL PROGRAMS GAVE THE EXPECTED RESULT`.
Our run used Python 3.12.13, numpy 2.5.4 and scipy 1.18.1.

| program | what it does |
|---|---|
| `constants.py` | the dipole matrix by an Ewald sum, the bound of Lemma 2.1, the constants c_1, c_2, s_inf, and a comparison with the Fröhlich polaron |
| `small_cluster.py` | exact energy of the full Hamiltonian for 7 atoms against the effective operators of second and fourth order |
| `static_balls.py` | static energy of the pair in balls of up to 9093 atoms against the dielectric sphere |
| `figure.py` | writes the TikZ code of Figure 1 |

All programs work in floating point. The proofs are on paper only. The paper was compiled with `tectonic brus-hamiltonian-dielectric-ball.tex`.
