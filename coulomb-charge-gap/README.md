# Charge gaps for electrons in the continuum near widely spaced helium nuclei: true Coulomb forces for exponentially many atoms, screened forces for any number

Author: Arhan Canli. Version 1, December 2026.

Scope: fixed nuclei of helium type at enormous distances (with the constants of the proof about 1e18 Bohr radii, that is 5e7 metres, for the true Coulomb force). For the true Coulomb force the energy of ONE extra electron in an unlimited crystal is OPEN. The proofs, the programs and their checks were made by AI systems. No human specialist has checked them.

| file | content |
|---|---|
| `coulomb-charge-gap.pdf`, `coulomb-charge-gap.tex` | the paper and its source |
| `programs/` | seven short test programs (Python and one C file), `verify.sh`, `check_paper.py` |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## In plain words

To move an electron from one atom to a distant one costs the ionisation energy I and gives back at most the electron affinity A. Mott (1949) used this to explain why a crystal of well separated atoms does not conduct, even if its bands are half full. For a crystal with M atoms the argument is not a proof: electrons jump between the atoms all the time, and with the Coulomb force every charge polarises all atoms. The paper proves versions of the statement for electrons with spin in continuous space.

## What the paper proves

Electrons with spin in three dimensions, M fixed nuclei of charge 2 with mutual distances of at least R, R >= C(delta). E(N) is the lowest energy of N electrons, I and A belong to one atom. For helium I - A >= 0.049 Hartree (proved with exact rational numbers).

1. True force 1/r, periodic cubic box, every M, N <= 3M: E(N) - lambda N >= E(2M) - 2M lambda - M exp(-cR) for lambda = -I + delta and lambda = -A - delta. So the charge gap E(2M+1) + E(2M-1) - 2E(2M) is at least I - A - 3 delta if M <= exp(cR/2). For every M, and in the limit of infinite size, the density stays at 2 electrons per atom up to exp(-cR)/delta while the chemical potential runs from -I + 2 delta to -A - 2 delta.
2. True force 1/r in free space, rectangular pieces of the cubic lattice with at most exp(c sqrt(R)) atoms: gap >= I - A - 4 delta.
3. True force 1/r in free space, any arrangement of at most R^(24-nu) atoms, nu > 0 fixed, C depends on nu: the same.
4. Screened force exp(-mu r)/r, any part of the cubic lattice, every number of atoms, mu^2 R^3 >= C(delta): gap >= I - A - 2 delta.

## Limits

- **One extra electron in an unlimited crystal with the true Coulomb force is open.** For M > exp(cR) the paper has a statement on the density and not on a single electron. It does not show a sharp corner of the energy at zero doping. The paper names an inequality that would be sufficient.
- **R is absurdly large.** With the constants of the proof as written: about 1e18 Bohr radii (5e7 metres) in points 1 to 3, and about 3e20 Bohr radii (1.6e10 metres) in point 4 for delta = 0.1 and mu R = 1. The numbers say nothing about any real crystal.
- The nuclei are fixed. The atoms are closed shells of helium type. Nothing is proved about salt, silicon or diamond, and nothing about conductivity.
- In the periodic box an added charge is compensated by a uniform background. A restriction such as N <= 3M is needed there: without it an electron gas in the background should have a lower energy (an estimate, not a proof).
- That helium binds no third electron (A = 0) is not proved and not used.
- The proofs are on paper, written and checked by AI systems. No human specialist has reviewed them, and they have not been checked by a proof assistant.
- Except for the exact arithmetic for helium the programs work in floating point. They look for counterexamples and prove nothing. The correlation bounds of Sections 5.3 and 5.4 have no numerical test.
- The search for earlier work was limited. For lattice models such gaps are known (see the paper). No theorem of this kind for electrons in the continuum was found; that is no proof that there is none.

## How to run the test programs (they do not verify the proofs)

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: reference logs against the paper
    sh programs/verify.sh python3          # one or two minutes, below 100 MB, needs a C compiler: runs all programs again; last line: ALL TESTS PASSED

The paper was compiled with tectonic (`tectonic coulomb-charge-gap.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
