# Dimer order in a half-filled Hubbard chain with quantum vibrations of the bonds

Paper: `dimer-order-vibrating-bonds.pdf` (source `dimer-order-vibrating-bonds.tex`), 30 December 2026.

**Question.** Why do short and long bonds alternate in polyacetylene, the plastic that conducts after doping (Nobel Prize in Chemistry 2000), although its atoms vibrate even at zero temperature and its electrons repel each other?

**Model.** One electron per site, repulsion U on a site, hopping t - alpha q_j with one quantum oscillator q_j (frequency omega, spring constant K) on every bond, zero temperature, infinite chain. Units J = 2 alpha^2/K; a = t/J, u = U/J, nu = hbar omega/J.

**Results.**
1. Strong and weak bonds alternate along the whole infinite chain, with two states of lowest energy per site exchanged by a shift by one site, for ALL 0 < nu <= nu_0 in the boxes of Table 1 of the paper: <!--BOXES-->without repulsion for 0 <= a <= 0.88, with nu_0 falling from 0.091 at small a to 0.0106 at the largest a; with repulsion in 5 boxes, among them 0.89 <= a <= 0.91, 3.95 <= u <= 4.05 with nu_0=0.0154<!--/BOXES-->.
2. A criterion that reduces the infinite chain to a Schroedinger operator in two variables.
3. If the chain with classical atoms dimerises, so does the quantum chain with heavy enough atoms; how heavy depends on a and u, not on the length of the chain. Without repulsion this covers every coupling. Certified values with repulsion are in Table 2.

**Limits.**
- The real material lies in NO proved region: no box contains its values of a, u and nu together. Parameters of Su, Schrieffer and Heeger 1980 (fitted without repulsion): <!--REAL-->no box contains this a; nu is 6.1 to 9.7 times the nu_0=0.0106 of the nearest box 0.84 <= a <= 0.88<!--/REAL-->. The published set with repulsion (Jeckelmann 1998: a = 2.6, u = 8, nu = 0.12 to 0.27, repulsion between neighbours) is outside in a, u and nu.
- The oscillators of different bonds are independent (optical phonons). No acoustic phonons, no neighbouring chains, no positive temperature, no repulsion between neighbours.
- The order is that of the moduli of the hopping amplitudes.
- Computer-assisted: ONE program, with interval arithmetic, certifies the inequalities. The second program works in ordinary floating point, was applied to a part of the runs only (number in Section 11.2 of the paper), and is a test, not a second certificate.
- No statement on electrical conduction.

**Earlier work on this model.** Without repulsion dimer order was proved before by Yu and Qian (19 December 2026, [physics-commons 3648](https://github.com/OpenRSI-Foundation/physics-commons/issues/3648)) for a <= 2^-26, nu/a <= 2^-23, and by Kuang (23 December 2026, [physics-commons 5493](https://github.com/OpenRSI-Foundation/physics-commons/issues/5493)) for nu <= 2^-40, 2^20 nu^2 <= a, a^2 <= 2^-36 nu. Both regions are explicit and lie inside our box a <= 0.04; both papers prove a stronger order there (of the bond energy, at least 2/3). Classical atoms: Kennedy and Lieb 1987, Lieb and Nachtergaele 1995.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

Quick check for readers: `verify.sh quick`; it took 4 minutes on a laptop that was busy with other work.

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh quick python3     # tests, control, coverage, a sample of the runs: a few minutes, about 100 MB
    sh programs/verify.sh full python3      # every certified run again, below 700 MB; full14 adds the ring of 14 sites

The full run takes hours: one certified run took about a minute on average on that laptop, and there are 233 of them; the second program and the static chain come on top. The full script has not been timed in one piece. The folder has less than 1 MB; the programs download nothing and remove their temporary files.

A C++17 compiler is needed. The last line must be `RESULT ALL PASSED`. One control inside the script must fail: the enumeration of contours with the wrong rule for the letters of vertical edges (parity of the column only). If it passes, the script reports an error. The programs do not start on a busy computer (load of 48 or more, or, on macOS, less than 40 per cent free memory; see `guard.py`); `verify.sh` then waits up to ten minutes for each step and reports a failure if the computer stays busy.

| file | content |
|---|---|
| `programs/certify.cpp` | the certifying program: six numbers, contour sum, small-nu bound (Sections 6, 8, 9) |
| `programs/ring_bound.cpp`, `uniform_chain.py` | lower bounds of the static energy with repulsion (Section 10.1) |
| `programs/trial_state.py` | upper bound of the energy with repulsion, with all rounding errors (Section 10.2) |
| `programs/check_float.py` | second program: another discretisation, another formula for the contour sum, floating point |
| `programs/bond_energy.py` | Remark 12.1: electronic bond energies, floating point, not certified |
| `programs/contour_test.py` | letters of the contour edges against the definition; with the argument `column` the control that must fail |
| `programs/run_lines.py`, `ring_check.py`, `table_check.py`, `guard.py`, `verify.sh` | repetition of stored lines and comparison |
| `programs/make_tables.py`, `figure.py` | coverage of (0, nu_0], tables of the paper, figure |
| `programs/inputs` | every input line of the certifying program, nodes of the static chain, start values of the trial states |
| `programs/logs` | outputs of the certifying program for these lines (17 digits for nu and r) |

**More boxes.** Put the input lines into `programs/inputs/NAME.in`, run `run_lines.py CERTIFY inputs/NAME.in logs/NAME.log`, then `make_tables.py write ../dimer-order-vibrating-bonds.tex` and `figure.py`. The tables stand between the marks `%BEGIN ...` and `%END ...` in the source of the paper.

## Literature searches (26 December 2026; the line OpenAlex: 30 December 2026; the last line of the GitHub searches: 30 December 2026)

| place | words (separately) | result |
|---|---|---|
| GitHub repositories, by last change | dimerization phonon; Peierls Hubbard; polyacetylene proof; SSH phonon; Peierls chessboard; dimer phonons; bond phonons; Peierls instability | the repository of issue 5493; on the Holstein chain the repositories of issues 5603 and 5996; nothing else on this question. Repeated at 03:10 with: peierls dimerization; ssh dimer; schrieffer heeger; bond phonon; peierls lean; dimer order; spin peierls; holstein order; reflection positivity |
| GitHub code and documents | Peierls phonons Hubbard dimerization theorem; dimerization quantum phonons reflection positivity; Su-Schrieffer-Heeger quantum phonons theorem; Peierls dimer order phonons lean; polyacetylene dimerization proof tex; electron-phonon chessboard estimate Hubbard; Peierls-Hubbard ground state long-range order | the problem page, the two solutions named above and their repositories (hmyuuu/OP, fykuang02/PC-90291); nothing else |
| physics-commons issues | dimerization phonon; Peierls Hubbard; polyacetylene; Peierls phonon; dimer phonon | 2864 (problem), 3648, 5493 (solutions). Holstein model: 5291 (problem, chain), 5603 (strong coupling), 5996 (heavy atoms, every coupling), 5727 (problem, two dimensions), 6356 (strong coupling) |
| open-math-agents pull requests | Peierls phonon; dimerization; polyacetylene; Hubbard phonon; bond alternation; annulene; Nachtergaele | only atoms at rest: 354013 (problem, rings of 4k atoms with repulsion), 354647 and 368461 (24 and 25 December 2026, proofs checked in Lean for rings of 4k atoms with U = 0 and general elastic energies) |
| GitHub again, 30 December 2026: repositories, physics-commons issues, open-math-agents pull requests | dimer; peierls; SSH phonon; polyacetylene; bond order; peierls dimerization; dimer order; peierls hubbard; schrieffer heeger; phonon dimer | nothing new on chains with quantum phonons; open-math-agents 395724, 396906, 402944, 405033 (28 and 29 December 2026): reductions and one part of the problem 354013 (atoms at rest, rings with repulsion), which stays open there |
| airr.science index (3708 entries) | Peierls; dimer; polyacetylene; electron-phonon; Hubbard; Schrieffer; chessboard; reflection positivity | nothing on this model |
| arXiv month lists math-ph and cond-mat.str-el, November and December 2026 | Peierls; dimeriz; Schrieffer; polyacet; electron-phonon; chessboard; reflection positivity; Holstein | nothing on dimer order with quantum phonons |
| web, four searches | rigorous proof, Peierls dimerization, quantum phonons, Hubbard, SSH | Kennedy and Lieb; Lieb and Nachtergaele; Macris and Piguet; Gontier, Kouande and Sere; no proof with repulsion and quantum bond phonons |
| OpenAlex | words and citing works | not searched (daily allowance used up on 26 and on 30 December 2026); instead, on 30 December 2026: the fourteen questions of this search in DataCite (arXiv, Zenodo; thirteen answered) and in Crossref, titles and abstracts since 2024: no proof of dimer order for this chain with quantum phonons found |
| Zenodo and other DOIs through DataCite, titles since 26 October 2026 | Peierls; dimerization phonon; dimerisation; polyacetylene; Su-Schrieffer-Heeger; electron-phonon Hubbard; bond alternation; Holstein order | nothing on this question (newest 15 titles of each search read) |
| arXiv, listings math-ph and cond-mat.str-el of 21 to 25 December 2026 | as above | nothing on dimer order with quantum phonons |
| Crossref | all references that are journal articles | titles, volumes and pages agree; one article (Helv. Phys. Acta) checked in the arXiv entry |
| HAL, search page of Zenodo | - | closed to programs by robots.txt, not used |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
