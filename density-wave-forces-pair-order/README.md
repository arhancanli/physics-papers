# A density wave forces off-diagonal order: an inequality for hard-core bosons with repulsion up to twice the hopping

Paper: `density-wave-forces-pair-order.pdf` (source `.tex`), 30 December 2026.

**Question.** Bosons on a lattice, for example tightly bound pairs of electrons, can condense and flow, or settle into a periodic pattern (a density wave). Can repulsion between neighbours produce a pattern in which nothing flows?

**Model.** Hard-core bosons (at most one per site) on any finite graph, hopping amplitude t_xy >= 0, interaction energy V_xy between x and y with |V_xy| <= 2 t_xy for every pair, any site energies. Spin language: XXZ model with |D| <= 1, D = V/(2t), in any magnetic field.

**Results** (ground states with N particles on a connected graph; grand canonical states at T > 0):
1. |<n_x n_y> - <n_x><n_y>| <= [rho_x(1-rho_x) rho_y(1-rho_y)]^(1/4) <b*_x b_y> <= (1/2) <b*_x b_y> for x != y. The constant 1/2 is best possible. At half filling without a field this is known (see "Earlier work"); here the density and the site energies are arbitrary.
2. On tori: a density wave S(k) >= s V, k != 0, forces a condensate a_0/V >= s/(rho(1-rho))^(1/2) - 0.21/V, at every density and in every dimension.
3. Tori of dimension one and two, T > 0, nearest neighbours, |V| <= 2t: no long-range order of the density, at any density.
4. The gap at fixed particle number is at least half the charge gap. A density wave closes the charge gap: at most 4dt/(sV). If N/L_1 is not an integer, the charge gap is at most 4 pi^2 t V/L_1^2.
5. Sharpness: at T > 0 the inequality holds on one bond (site energies -V/2) if and only if |V| <= 2t. In the ground state it fails for every V > 2t on a ring of four sites, and on complete bipartite graphs there is full density order without a condensate.

**Limits.**
- The inequality compares two unknown quantities. It proves neither a condensate nor a density wave in any system.
- Item 3 is a statement on correlations. It does not say that every equilibrium state of the infinite system has a constant density.
- An insulator WITHOUT a density wave is not excluded, for example on cubes with sides 4m at density 1/4.
- No statement for repulsion between sites without hopping between them, for canonical states at T > 0 (there it is false), or for the cubic lattice with V > 2t.
- Electrons: the result holds for the hard-core pair model that the attractive Hubbard model gives in second order in t/|U|; that model sits exactly at the end point V = 2t. It is not a theorem on the Hubbard model and not a proof of superconductivity.

**Earlier work.** V = 0: stronger inequality |cov| <= G^2 and factor 1 in item 4, in the folder `lattice-boson-laws` (23 December 2026). Convexity of E(N) and stability of the ground states for |V| <= 2t: folder `stable-bosons`. Half filling without a field: |cov| <= G/2 is known: Ueltschi 2013 (random loops, arXiv:1301.0811, Theorem 3.3 and equation 7.7) and Froehlich and Ueltschi 2015 (every spin, arXiv:1412.2534, Theorem 4.1). That off-diagonal order closes the charge gap: Tasaki and Watanabe 2021 (arXiv:2105.10692). Method: Lee-Yang theorem for quantum spins (Asano 1970; Suzuki and Fisher 1971), stable polynomials (Borcea, Braenden, Liggett 2009).

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant. The programs test the statements on small systems in floating point; they prove nothing, except the exact fractions for the ring of four sites.

## How to run

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3        # about ten seconds, below 300 MB; last line: RESULT ALL PASSED

| file | content |
|---|---|
| `programs/random_graphs.py` | random graphs with 2 to 6 sites: items 1 and 4 at T = 0, imaginary time and T > 0; controls V = 2.4t, 4t, -2.4t, and fixed N at T > 0 must fail |
| `programs/tori_and_controls.py` | written separately: exact fractions, one bond at T > 0, complete bipartite graphs, tori up to 16 sites; controls V > 2t must fail |
| `programs/reference-output.txt` | output of `verify.sh`, 30 December 2026 |

## Literature searches (30 December 2026)

| place | words | result |
|---|---|---|
| DataCite and Crossref, titles and abstracts since 2024 (13 lists) and Crossref since 1960 (14 lists) | density wave and off-diagonal order; supersolid inequality; transverse and longitudinal correlations, XXZ; correlation inequalities; Lee-Yang and XXZ; charge and neutral gap; attractive Hubbard model, pairing and charge density wave; Kubo-Kishi; Tian; Shen-Qiu-Tian | no inequality of this kind. Near: Tian 1992, Kubo and Kishi 1988, Shen and Qiu 1993 (half filling or other statements; full texts not read) |
| the same two services, 28 other lists (Lorentzian polynomials, plane rotator, quantum lattice gas, decay of correlations and others) | transverse and longitudinal correlations in a field | no version with a field along the axis of the density |
| full texts opened and searched | Ueltschi 2013; Froehlich and Ueltschi 2015; Bjoernberg and Ueltschi 2022; Benassi, Lees and Ueltschi 2017; Benassi, Froehlich and Ueltschi 2017; Tasaki and Watanabe 2021 | the inequality at half filling without a field (see above); not with site energies |
| arXiv listings of the last week (math-ph, quant-gas, str-el), catalogue of airr.science | bosons, XXZ, supersolid, density wave, correlation inequality | Heeney, Lis, Ryan and Ueltschi, arXiv:2612.37706 (22 December 2026): Simon-Lieb and monotonicity inequalities for the XY model, other statements |
| web, five extended and seven normal searches | the same words | nothing |
| GitHub repositories and code | density wave order; supersolid; XXZ; off-diagonal order; correlation inequality; stable polynomials; hard-core bosons | nothing. Condensation at V = 0: sultan11th/boson-condensation-3d (24 December 2026); square lattice, zero field: takkyu2/square-xxz-lean (22 December 2026) |
| physics-commons issues; open-math-agents pull requests | the same; density wave condensate; supersolid bosons; triangular | issues 5776 (problem), 9105 and 12841 (26 and 29 December 2026): triangular lattice at STRONG repulsion, both orders, other statements |
| HAL | - | search and API search are closed to programs by robots.txt, not used |
| not searched | OpenAlex | - |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
