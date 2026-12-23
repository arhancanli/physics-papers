# Saturated ferromagnetism with mobile carriers in Hubbard models at finite repulsion, uniformly in the volume

| file | content |
|---|---|
| `saturated-ferromagnetism-carriers.pdf`, `saturated-ferromagnetism-carriers.tex` | the paper (version 1) and its source |
| `programs/` | three test programs, `verify_all.sh`, `requirements.txt` and reference logs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Electrons with real hopping of finite range and on-site repulsion U, no other interaction, on a decorated lattice in d = 1, 2, 3, ... dimensions. The lowest band holds one localised electron per cell. A distance w above it there are d carrier orbitals per cell; the j-th kind of carrier hops with amplitude lambda along direction j. The other bands lie a distance u or more above the lowest band.

1. Under two explicit conditions, which contain neither the volume nor the density, every ground state has the maximal total spin, for every number of carriers from none to one per carrier orbital and for every box with open ends. Roughly: hopping small compared with w, and w small compared with U and u. For d = 1 and a certain choice of the lattice parameter: w <= min(U, u)/121 and |lambda| + |t| <= w/30, where t is a hopping of the localised electrons.
2. The ground state energy and all ground states are given exactly.
3. In the ground states the carriers are free spinless fermions on lines: explicit correlation function, no charge gap in the limit of large systems, finite compressibility, and a current along the lines that, at every fixed time, does not decay in the limit of large systems (in a finite box with open ends it can last only for a time of order L/|lambda|).

## Limits

- The model is designed for the proof and fine-tuned, with several bands. It is not a model of a material.
- The carriers move on straight lines and never turn a corner. For d >= 2 the system consists of crossing wires joined to a ferromagnet with exchange coupling. Carriers that move in all directions, at positive density and finite U, remain open.
- The localised spins are ferromagnetic already without carriers. The mechanism is the exchange that the repulsion creates between localised and mobile electrons, not the motion of the carriers (not Nagaoka's mechanism).
- Ground states only. Nothing is proved about positive temperature, rings, spin waves or general small changes of the hopping matrix.
- For d = 1 the model is, with open ends, that of Tanaka and Tasaki (Phys. Rev. Lett. 98, 116402, 2007), who solved it for infinite U and u, in every dimension and for carriers that move in all directions.
- The search of the literature was short. The paper names works that we have not seen in full.
- The proof has not been reviewed by a human specialist.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # a few minutes, up to 700 MB; last line: ALL VERIFIED

The theorem is proved on paper; the programs test it on small systems, inside and outside the proved range. `exact_checks.py` works in exact rational arithmetic, except the parts marked (float). `diag_matrix.py` and `diag_bits.py` are floating point and share no code. The paper compiles with `tectonic saturated-ferromagnetism-carriers.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, version 1, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`. Programs: https://github.com/arhancanli/physics-papers.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
