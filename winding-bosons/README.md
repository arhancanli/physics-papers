# Long-lived winding numbers of lattice bosons on a homogeneous ring

| file | content |
|---|---|
| `winding-bosons.pdf`, `winding-bosons.tex` | the paper (version 1) and its source |
| `programs/` | two programs for the constants, two separate sets of tests with controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: hard-core bosons with nearest-neighbour hopping (the spin-1/2 XY model) at half filling on a homogeneous ring of N layers with a
periodic cross-section of L^(d-1) sites. The winding number is defined by a measurement, in coherent states of the total spin, of the averages of
S^- over slabs of about L/2 layers.

1. d = 3, every even L >= 1000, 2L <= N <= exp(L^2/20000), explicit constants. In all states with energy up to 0.28 L above the ground state (hopping = 1) the distribution of the
   winding number changes at most at the rate exp(-L^2/10^4).
2. For every k with 100 k^2 L <= N <= exp(L/20) there is a state of winding k, with exactly V/2 particles and energy close to the ground state, that keeps
   it for a time of the order exp(L^2/10^4). Single smaller rings are in Table 1, for example L = 300, N = 45000.
3. d = 2: the same with exp(-cL) and N >= 1000 k^2 L, for L >= L_0; L_0 was not computed.

## Limits

- The ring must be long compared with its width, and these rings are large: the smallest in Table 1 has 4 x 10^9 sites.
- The energies are just above the ground state. This is not a positive temperature.
- The current is controlled at time zero only, and only for the twisted ground state. Nothing is said about the current later.
- Half filling only; no disorder, no bath; the winding number belongs to one partition into slabs.
- No program tests the theorem itself. The programs compute the constants and test single steps on systems of 2 to 16 sites.
- The search for earlier work was limited; two related papers were read in abstract only. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about a minute: runs everything again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic winding-bosons.tex`).
