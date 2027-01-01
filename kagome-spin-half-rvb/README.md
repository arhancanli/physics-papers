# A uniform spectral gap for a designed spin-1/2 Hamiltonian with resonating valence-bond ground states on the kagome lattice: a computer-assisted proof

Author: Arhan Canli. Version of 1 January 2027.

Version 3 (1 January 2027): the part in Lean is complete: all 554 files were compiled in one clean run, and one theorem, `gap_of_certificate`, joins all parts; its only premise is the seven inequalities, which the programs check. No theorem has changed since version 1.

**What is shown.** A Hamiltonian that is designed for the purpose, with one spin 1/2 on every site of the kagome lattice and with sums of singlet coverings as ground states, has an energy gap that does not close when the system grows. The proof rests on seven inequalities between finite matrices. Each is verified by two separate chains of programs with bounds for all rounding errors. For the largest window, S with 20 legs, the two values are f(S) <= .03916 and f(S) <= .03913; .0434 is needed. The proof gives no value for the gap.

| file | content |
|---|---|
| `kagome-spin-half-rvb.tex`, `figures.tex`, `numbers.tex`, `kagome-spin-half-rvb.pdf` | the paper; the pictures (written by `programs/figures.py`); the last numbers |
| `lean/` | the part of the proof that is written in Lean 4 with Mathlib; `lean/README.md` says which file holds which statement and how to compile |
| `programs/verify.sh` | short mode (about 15 minutes, one thread, at most 320 MB), `fetch` for the large files, and full mode |
| `programs/geometry/` | exact checks with integers: one hexagon (two programs), dead nodes, shields and allowed edges (two programs each), closing windows, ears, replacements of plans |
| `programs/weights/` | the 96 weights of each line of the theorem; `w5.cpp`, `s8.cpp`, `wA3s.cpp`, `wB3s.py`, for the appendix `w5T.cpp`, `s8.cpp`, `wA3Tr.cpp`; the check for long rays (in `w5`, `w5T`, `s8` and `lr3.cpp`), `channel.py`, `families.py` and `rays.py`; the list of inequalities; random walks used as tests (`sim5.cpp`, `walkT.cpp`) |
| `programs/first/` | first chain: search (`s20c.py`, `bigasym.py`, `mkcert.py`), checks (`verify30.py`, `two30.py`, with `fields.py`, `ctl_fields.py`; for S `symfile.py`, `two30s.py` with `half30.py`, `joinS.py`, tests `ctl_half30.py`) |
| `programs/second/` | second chain: `cert.py` with `certrun.py` (own candidates), `certT.py` and `certconv.py` (candidates of the first chain), search `tp.py`, control `ctl_t.py` |
| `programs/direct/` | window T_0 as one matrix, two programs (needs 17 GB); line C of the theorem rests on it |
| `programs/certificates/` | certificates of W_0, W_1, W_2 for both chains; `S14_p.npz`, `S14_m.npz`: a small version of S with 14 legs, only to test the programs; `LIST.txt` (all intervals, dates, programs); `SHA256.txt` (checksums, also of the large files) |
| `programs/enter_numbers.py` | writes `numbers.tex` and `LIST.txt` from the final lines of the last runs |
| `programs/check_paper.py` | compares the numbers of the paper with the list and with the logs |
| `programs/fetch_large.sh` | loads the large certificates from the release named in `certificates/RELEASE.txt` and compares the checksums |
| `programs/pack_large.py` | splits and joins large files, with checksums (not needed for the release) |
| `LICENSE` | CC BY 4.0 |

Programs and data: https://github.com/arhancanli/physics-papers/tree/main/kagome-spin-half-rvb

## In plain words

Two neighbouring magnetic atoms can form a singlet, a pair whose magnetic moments cancel. In 1973 Anderson proposed that in some magnets the atoms are in a superposition of very many ways to pair up. Such a magnet never orders; it is called a quantum spin liquid. The kagome lattice, a net of triangles that share corners, is the standard place to look for one.

The paper takes the sum of all pairings of nearest neighbours on this lattice, with one spin 1/2 on every site, and writes down a Hamiltonian that has these sums as its states of lowest energy. The question is whether the energy gap above them stays open when the system becomes infinitely large. The paper shows that it does. The proof reduces the question to seven inequalities between finite matrices, which are checked by computer with bounds for all rounding errors.

## What the paper proves

1. The gap has a positive lower bound that does not depend on the size, on parallelograms with open boundary, on large tori and for the infinite system.
2. Without any condition: on tori of a x b tiles, a, b >= 4, there are exactly four ground states if ab is even and no covering if ab is odd. (Known in substance since Schuch, Poilblanc, Cirac and Perez-Garcia, 2012.)
3. The four states have no magnetic order of any pattern, and spin correlations decay exponentially. (That there is no magnetic long-range order was stated before, for every superposition of nearest-neighbour coverings, in the public repository udybawe/kagome-nnvb-no-magnetic-order of 13 December 2026.)

4. Part 1 for parallelograms with open boundary was also written in the proof assistant Lean 4 with Mathlib (folder `lean/`). The theorem there is an implication: its premise is that the seven inequalities hold, and these are checked by the programs of this folder, not by Lean. Tori, the infinite system and part 3 are not in Lean. All files have been compiled in one clean run (Section 11 of the paper).

## Limits

- The Hamiltonian is made for the state. Its terms act on 43 spins; two spins of one term are at most 9.2 nearest-neighbour distances apart. It is not the Heisenberg model and not a model of a material such as herbertsmithite. Nothing follows for these.
- The proof gives no value for the gap.
- Not proved here: that the four states look the same locally, decay of all correlations and stability (these three are the subject of the companion folder `kagome-stable-phase`); the phase of the toric code; a gap for the smaller Hamiltonians on 12 or 19 spins.
- Near the dimer end of the path to the toric code others proved a gap in the last days: Q. Qian (27 December 2026), F.-Y. Kuang (29 December 2026) and the account JRMark-Lab (30 December 2026). For spins S >= 5/2 see our paper `kagome-higher-spin-gap`.
- Gapped models with one spin 1/2 on every site and full rotation symmetry are not new: our model on the star lattice (25 December 2026) and the model of D. Goel on the square lattice (26 December 2026).
- The proofs in this paper were made by AI systems; no human specialist has checked them. The same holds for the programs.

## How to check

    bash programs/verify.sh                 # short mode
    bash programs/verify.sh fetch DATA      # loads the large files into the folder DATA
    bash programs/verify.sh full DATA       # all windows

The checking programs write only into the folder OUT (default `./verify-out`) and into a private temporary folder that is removed at the end.

Python 3 with numpy and scipy, and a C++ compiler. The short mode repeats all exact checks and the certificates of W_0, W_1 and W_2 with three checking programs, tests the programs for S on a small version with 14 legs, and runs controls: false or too sharp statements that must be refused. `ONLY=REGEX` runs only the checks with these names, so that the full mode can be split into jobs. The full mode needs the large files and, for S, up to 26 GB of memory and days of processor time.

## Large files

**Five certificates are not in this folder.** Without them the short mode works; the values for T_0, T_1, T_2 and S can then only be compared with the logs in `programs/logs/`.

| file | size | content |
|---|---|---|
| `T0.npz` | 11.4 MB | certificate of T_0 |
| `T1.npz` | 84.8 MB | certificate of T_1 |
| `T2.npz` | 53.9 MB | certificate of T_2, blocks of total spin |
| `S_p.npz`, `S_m.npz` | 204.2 MB each | certificates of S, one for each sign, one half of the window, blocks of total spin |

Together 558.5 MB. They are files of a release, at

    https://github.com/arhancanli/physics-papers/releases/download/kagome-certificates-1/FILENAME

`bash programs/verify.sh fetch DATA` loads all five into the folder DATA and compares each with its checksum in `programs/certificates/SHA256.txt`; a file with a wrong checksum is set aside. `pack_large.py` splits and joins such files for places with a limit for single files.

Rebuilding without the files is possible, but the search does not give the same bits on another machine: `first/bigasym.py` for T_j (minutes to 2.5 hours, 12 GB for T_2), `first/s20c.py 54 3 OUT` with SGN=1 and SGN=-1 for S (about 10 hours each on four threads, 28 GB). A new certificate is as good as the old one if the checking programs accept it.
