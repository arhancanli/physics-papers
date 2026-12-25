# Kirchhoff's radiation law for light coupled to N thermal atoms, at every collective coupling strength

Paper: `kirchhoff-n-atoms.pdf` (source `kirchhoff-n-atoms.tex`), 25 December 2026.

**Result.** In a model of a cavity with finitely many modes and a hole, filled with N independent atoms that are prepared at temperature T and are each coupled to the light with strength N^(-1/2), we prove from the Schroedinger equation, with an error bound in trace norm: for N to infinity and then large times (or t to infinity with t^5/N to 0, if the photon number has a finite third moment at the start) the light that leaves the hole forgets every initial state of the light and carries, per wave packet of frequency nu, the absorbed fraction times 1/(e^(h nu/kT) - 1) photons, at every strength of the collective coupling. This holds in every channel of the hole if the atoms respect time reversal, and in general only for the sum over the channels if they do not. In a closed cavity a weakly coupled test atom finds Boltzmann's ratio e^(-h nu/kT), while the number of photons in a mode agrees with Planck's value only at very weak coupling.

**Limits.**
- The temperature is put in through the atoms; it is not derived. The light does not change it.
- N goes to infinity first (or fast enough with the time). Each single atom is weakly coupled.
- Finitely many cavity modes. The atoms do not collide.
- This is not a derivation of Planck's law for real matter.
- The formula itself is known, at every coupling strength, for matter that is assumed to be a thermal bath (for example arXiv:1604.01668). New, as far as we found, is the derivation from N atoms with an error bound and from every initial state of the light.
- Two related articles were accessible to us only as abstracts: E. B. Davies, *The infinite atom Dicke maser model II* (Comm. Math. Phys. 34, 237, 1973), and R. Honegger, *The weakly coupled infinite Dicke model* (Physica A 225, 391, 1996). The abstract of the former already states that the radiation field of infinitely many atoms converges to an equilibrium that does not depend on its initial state. According to other works (Merkli and Rafiyi, arXiv:1804.00455; Honegger and Rieckers, Publ. RIMS 30, 111, 1994) the light in these models is driven by the mean dipole moment of the atoms, which is zero here; so we do not expect that the result is contained there, but only a reading of the two articles can decide it.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. The proofs were read again by other AI systems. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about ten minutes, one thread, at most 300 MB)

The last line must be `RESULT ALL PASSED`. Two controls must fail inside the script: a wrong constant in Lemma 4.1 (`b4_covariance.py control`) and a changed digit (`check.py ... control`). If one of them passes, the script reports an error. The programs refuse to start if the computer is busy (load above 48, or less than 40 per cent free memory on macOS); see `guard.py`.

| file | content |
|---|---|
| `programs/a1_spectrum.py` | cavity with a hole at strong coupling, motion in time: emission, absorption, two temperatures, test atom, photon numbers; data of the figure |
| `programs/a2_packets.py` | matrix of three packets in two channels, computed without diagonalisation |
| `programs/b1_finite_atoms.py` | N two-level atoms exactly, with a hole; distance to the limit |
| `programs/b2_channels.py` | emission and absorption with and without time reversal |
| `programs/b3_matched_hole.py` | a hole that lets nothing back at one frequency; two kinds of test atom |
| `programs/b4_covariance.py` | the inequality of Lemma 4.1 on random forms, with a control |
| `programs/b5_closed_cavity.py` | three-level atoms, atoms and light in one box, photon numbers |
| `programs/figure.py` | draws `figure.pdf` from `logs/figure.csv` |
| `programs/check.py`, `programs/verify.sh` | comparison with the paper, controls |
| `programs/logs` | stored outputs |

The programs b1 to b5 were written separately from a1 and a2. All numbers are ordinary floating point numbers. They are tests and examples; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
