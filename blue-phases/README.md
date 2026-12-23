# One-dimensional states are not ground states of the chiral Landau-de Gennes energy near the cholesteric clearing line

Arhan Canli

| file | content |
|---|---|
| `blue-phases.pdf`, `blue-phases.tex` | the paper and its source |
| `figures/` | Figure 2 |
| `programs/` | the programs and the trial fields, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

The model is the Landau-de Gennes energy of a chiral liquid crystal in reduced units, with temperature t and chirality kappa.

1. Among all states that depend on one coordinate only, periodic or not, the classical helix has the lowest energy. The isotropic liquid is the best one-dimensional state exactly for t >= t_ch(kappa) = (1 + kappa^2 + (1 + kappa^2/3)^(3/2))/2 (kappa <= 3), and t_ch = kappa^2 for kappa >= 3.
2. One elastic constant: for every kappa >= 0.3 a cubic state has strictly lower energy than every one-dimensional state in an interval of temperatures around t_ch(kappa). For 0.4 <= kappa <= 1.5 this holds in an explicit region; at kappa = 1 it contains -1.4 <= t <= 1.929, while t_ch(1) = 1.7698. A closed-form body-centred cubic state does the same for kappa >= 0.94 and t_ch <= t < kappa^2 + 1587/1996.
3. For kappa >= 30000 and 0.78 <= t - kappa^2 < 1587/1996 all one-dimensional and all planar states have energy >= 0, and a cubic state has negative energy.

## Limits

- It is not proved that the ground state is three-dimensional or cubic. Near kappa = 1 a planar state (depending on two coordinates) also lies below all one-dimensional states; this is a floating-point result.
- Result 3 is far outside the physical range: in cholesterics kappa is at most about 1.2. The proof does not work below about 20000.
- Published numerical phase diagrams have blue phases only for kappa above about 0.45 (Dupuis, Marenduzzo, Yeomans 2005) or 0.33 (Alexander, Yeomans 2009); our cubic states beat the helix also at 0.3. The older truncated diagram of Grebel, Hornreich and Shtrikman has the helix at kappa = 1 below t of about 1.1, where our cubic states are lower. The paper discusses both.
- Second elastic constant: only c >= 0, and only in results 1, 3 and for the closed-form state. Splay and bend have equal constants.
- Mean-field energy without fluctuations.
- The helical line and the constants of the closed-form state are classical (Grebel, Hornreich, Shtrikman 1983). New, as far as we know, are the lower bound over all one-dimensional states and the proof of the comparison.
- Two AI systems that had not taken part in the work checked it, one an earlier version, the other the present one; the paper says what they did. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about three minutes

The programs prove the finite part: the constants of the closed-form state, the energies of the trial fields, the inequalities on the clearing line and at the corners of the region, and the constants of result 3. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
