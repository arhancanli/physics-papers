# Winding states in homogeneous rings of quantum rotors: exponential lower bounds for their life

| file | content |
|---|---|
| `winding-states.pdf`, `winding-states.tex` | the paper (version 1) and its source |
| `part-b.tex` | source of the section on equal sides, included by one line | <!-- part B -->
| `programs/` | programs for the tables, two separate sets of tests, controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: rotors with charging energy (U/2) n^2 and Josephson energy J between neighbours, on a ring of N layers with a periodic cross-section
of L^(d-1) sites, d = 2 or 3, at temperature zero. The ring is homogeneous: no flux is a variable, no large islands. U/J is fixed below 4.82 (d = 2)
or 9.64 (d = 3), and s = 1 - I_d (U/2J)^(1/2) up to a term that vanishes for large L. The winding number is the number of turns of the means of
exp(i theta) over slabs of L/2 layers.

1. Every state with an energy up to c J L^(d-2) above the ground state keeps the probabilities of all winding numbers up to a rate exp(-c L^(d-1)).
2. For every k with k^2 <= c N/L there is a state of winding k that keeps it for a time exp(c L^(d-1)) at least.
3. Currents. For fixed k and long rings the mean current is between (2s - 1) times and 1 times 2 pi k J L^(d-1)/N, up to small corrections. The lower bound is
   positive for U/J < 1.20 (d = 2) or 2.41 (d = 3). For larger U/J at least one k in an explicit finite range has a current of this order.
4. Equal sides, N = L: a lower bound for H - E of the order J L^(d-2) ln L between the winding sectors, and lives exp(c L^(d-1)) for every fixed winding. A statement of principle about L to infinity: for k = 1, d = 2 the proof with our parameters needs L of at least 10^2353 (U/J = 0.1). <!-- part B -->

## Limits

- The ring must be long. For k = 1 the proof needs N/L >= 560/s^3; with optimised parameters, in the limit of large L, d = 2: 34 at U/J = 0.1 and 207 at U/J = 1
  (close to these values L must be very large).
  Statement 1 has content only for N/L >= 108/s^2.
- The current is small: O(J L^(d-2)) in total. Its density goes to zero with the size.
- The energy window is not a positive temperature. There is no upper bound for the life.
- The cross-section is periodic; free edges are not covered. Rotors only: no electrons, no offset charges, no disorder, no bath. Nothing is said about a real sample.
- The tables are floating-point values. The search for earlier work was limited; three related papers were read in abstract only. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about 5 minutes: runs everything again; last line: ALL VERIFIED

The proofs use no computer. The paper was compiled with tectonic (`tectonic winding-states.tex`).
