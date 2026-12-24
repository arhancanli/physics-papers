# Size dependence of the electron-hole energy in a lattice ball with polarizable atoms at weak Coulomb coupling

Arhan Canli

| file | content |
|---|---|
| `brus-law-many-electrons.pdf`, `brus-law-many-electrons.tex` | the paper (version 1, 25 December 2026) and its source |
| `programs/` | checks of the formulas on small systems, and the data of Figure 1 |
| `logs/` | output of these programs from our run |
| `verify.sh` | repeats the runs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## What the paper proves

Tiny crystals of a semiconductor, called quantum dots, need more energy to excite an electron when they are smaller. A formula of Brus (1984) describes
this by three terms: a confinement energy pi^2/(2 mu R^2), the attraction 1.786 e^2/(eps R) between the excited electron and the hole it leaves, and
a smaller surface term. Its derivation treats one electron and one hole in a continuous ball and puts in the dielectric constant eps by hand.

The paper studies a lattice model in which every atom keeps its own electrons. The atoms sit on the points of the cubic lattice inside a ball of radius R. There is a full
valence band, an empty conduction band, one polarizable shell on every atom, and the electric forces between the charges and dipoles of different
atoms. For a weak force, e^2 <= g/R, and a shell energy omega > 12 (t_e + t_h):

1. The lowest energy with one electron and one hole is E_g + pi^2/(2 mu R^2) - 1.786 e^2/R up to an error C (R^-3 + e^2 R^(-3/2) + e^4). The constant C does
   not depend on the number of electrons.
2. Making the atoms polarizable changes this energy by a constant plus (eps - 1)(1.786 + 0.345) e^2/R. These are the screening term and the surface
   term of the formula of Brus, to lowest order in eps - 1. They stand above the error if e^2 R log^3 R is small.
3. The same holds in a second model, in which the polarizable electrons are the valence electrons themselves.

## What is not shown

- Nothing about a real quantum dot. The model is designed: a lattice, hard walls, no spin, no states at the surface, no transition dipole between the bands.
- The dielectric constant is not visible in statement 1: the formula there is written with eps = 1, and with the true eps it fits equally well. It is visible only in the comparison of the ball with and
  without polarizable atoms (statement 2), and it is not resolved when R is comparable to the Bohr radius.
- The force must become weaker when the ball grows, so eps is close to 1. A fixed force is open.
- That the smaller ball has the higher energy is proved only for radii that differ by a fixed factor, and only if the smaller ball is small compared with
  the Bohr radius.
- The constant C is not computed, so there is no statement about a ball of a given size.

## Earlier work

The law is due to Al. L. Efros and A. L. Efros (1982) and L. E. Brus (1983, 1984). The mechanism, electron and hole dressed by electronic polarization, is that of
Toyozawa (1954) and Haken (1958). Cancès and Lewin (2010) proved that a dielectric permittivity emerges for infinite crystals in the reduced Hartree-Fock model.
The paper compares these and other works in Section 1.6.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS        # or: sha256sum -c SHA256SUMS
    PY=python3 sh verify.sh out        # about one minute

Needed: a C compiler, Python 3.9 or newer with numpy and scipy, 300 MB of memory. The last line of a good run is `ALL PROGRAMS GAVE THE EXPECTED RESULT`.
Our run used Python 3.12.13, numpy 2.5.4 and scipy 1.18.1.

| program | what it does |
|---|---|
| `four_atoms.py` | builds both models for 4 atoms with all electrons and compares the exact energy with the effective operator of the paper |
| `seven_atoms.py`, `lanczos_ball.c` | the same for the lattice ball of 7 atoms (802,816 states), after the reduction of Section 2 |
| `large_balls.py` | the constants, and the exact coefficient of e^4 in balls of up to 17,071 atoms (Model B: up to 1365 atoms) |
| `pair_formulas.py` | formulas used by the other programs |
| `figure.py` | writes the TikZ code of Figure 1 |

All programs work in floating point. The proofs are on paper only. The paper was compiled with `tectonic brus-law-many-electrons.tex`.
