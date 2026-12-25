# Light through a slab of atoms: every wave travels at c, and the pulse arrives late

Transmission for every thickness, front velocity and group delay in a crystal of dipole atoms

Arhan Canli

| file | content |
|---|---|
| `light-through-a-slab-of-atoms.pdf`, `light-through-a-slab-of-atoms.tex` | the paper (25 December 2026) and its source |
| `programs/` | the programs: three sets written separately (a, b, c), a second certificate of the constants (d), a test for the oblique packet (e), controls |
| `logs/` | the logs of all runs |
| `verify.sh` | repeats all runs, compares the main numbers with the paper, and runs a control that must fail |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/light-through-a-slab-of-atoms

The proofs and the programs were made by AI systems; no human specialist has checked them.

## The question

Between the atoms of a transparent crystal there is vacuum, and there every wave travels with exactly the vacuum speed c: the incident
wave and the wave that each atom sends out. Why does light nevertheless come out late?

## The answer, as proved in the paper

The model: a slab of a perfect simple cubic crystal, M layers thick, infinitely wide. The atoms answer as electric dipoles (small flat
rigid discs); between them acts the full retarded Maxwell field. The wavelength is at least 63 lattice constants, and the light is
polarised parallel to the layers. Its frequency is below the lowest resonance of the atoms, the index is at most about 3.6, and grazing
incidence is excluded.

1. The slab transmits and reflects like a plate with the refractive index of the lattice. The error is explicit and does not grow with the
   number of layers.
2. The index of the lattice equals the Lorentz-Lorenz index up to an explicit small error. If the Lorentz-Lorenz index is used instead, the
   error of the phase grows with the thickness: in the example (0.3 nm, 500 nm, index 1.5) it is below 0.1 rad up to 14 micrometres, below
   1 rad up to 144 micrometres, and 6.3 rad at 1 mm. The delay stays right within 0.15 per cent.
3. The front of a pulse at normal incidence arrives with exactly c. The same pulse arrives later by (n_g - 1) l/c, up to explicit errors and
   weak echoes, where l is the thickness and n_g the group index: 1.834 ps for 1 mm in the example.
4. A packet that falls in obliquely is displaced as Snell's law says, up to explicit errors and a small correction.
5. The atoms may be quantum-mechanical atoms with many electrons and a non-degenerate ground state, if the field is classical and the light
   is weak (how weak depends on the thickness). The statement on the front holds at any
   intensity, as long as the solution of the equations exists.

## What is not shown

- A perfect crystal is not glass, water or air. Atoms at random positions are not covered; that remains open.
- Only one of the two polarisations is treated at oblique incidence.
- The field is not quantised: nothing is said about photons.
- Between neighbouring atoms only the field of their averaged dipoles acts.
- The radius of the discs is a cut-off, not the size of a real atom.
- The explanation is old (Lorentz, Lorenz 1880; Oseen 1915; Ewald 1916; Sommerfeld, Brillouin 1914). At one frequency such crystals and slabs
  were solved in the physics literature (Mahan, Obermair 1969; Philpott 1974; Litzman 1978, 1980; Poppe, Wijers 1990), and Berman (2003)
  described the mechanism for the same lattice. Reali (arXiv, October and November 2026) computed front and delay numerically for a
  continuous slab. What is added are error bounds that hold for every thickness, and the proof that front and
  delay belong to one and the same pulse. We did not find these elsewhere; a limited search does not show that they do not exist.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # PY=/path/to/python3 selects the interpreter; one thread, below 100 MB, about two minutes

Expected last lines: `ALL PARTS OK`, `CONTROL OK: ...`, `VERIFY OK`.

The constants that the proofs use are computed with interval or ball arithmetic (`a_constants.py`, `b_checks.py const`, `d_constants.py`).
All other programs are tests and examples in ordinary floating point. The programs check numbers; whether these numbers imply the theorems is
the content of the written proofs. Running the programs rewrites the logs; memory values in them change the checksums.
The paper compiles with `tectonic light-through-a-slab-of-atoms.tex` or any recent LaTeX.
