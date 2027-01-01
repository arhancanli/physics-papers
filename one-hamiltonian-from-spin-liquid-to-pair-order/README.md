# One local Hamiltonian on the kagome lattice from a gapped spin liquid to pair order at every doping

Paper: `one-hamiltonian-from-spin-liquid-to-pair-order.pdf` (source `one-hamiltonian-from-spin-liquid-to-pair-order.tex`), 1 January 2027.

**The question.** Anderson wrote in 1987: "The preexisting magnetic singlet pairs of the insulating state become charged superconducting pairs when the insulator is doped sufficiently strongly." Is there a model in which a step of this kind can be proved?

**The answer.** For a designed model, in part. Electrons live on the kagome lattice, no site holds two of them, and they feel half a flux quantum per cell of three sites. One Hamiltonian with terms of finite range (43 sites) has these properties:

- At one electron per site it is a known spin model: its ground states are gapped resonating valence-bond spin liquids.
- At every smaller even number of electrons, on tori of at least 4 x 4 tiles of nine sites with an even number of tiles, it has exactly one ground state, the projected pair state.
- This state has long-range pair order at every doping 0 < delta < 1.
- Near delta = 0 the pair amplitude per bond lies between two constants times delta; it is not of the order of the square root of delta. The two constants are not computed.
- If one electron is removed, its charge (an empty site without spin) and its spin (an unpaired electron) can be moved apart at bounded energy. This is a statement about states, not about eigenstates.

**What is not shown.** The ground-state energy is zero for every even number of electrons. The model sits at the edge of phase separation, so no superfluid stiffness, critical current or critical temperature follows. The gap is proved at one electron per site only. The Hamiltonian is not the Hubbard or t-J model and not that of a material. Without the flux, no translation-invariant nearest-neighbour pair function of electrons leads to the same spin liquid.

**What was known.** Unique condensed ground states at every even number of electrons, all with the same energy and with off-diagonal long-range order, were constructed by A. Tanaka in 2003 (arXiv:cond-mat/0309301) for a model with copper and oxygen sites. New here are the gapped spin liquid as the end point of the same Hamiltonian, a lattice without any doubly occupied site, the linear law, and the separation of spin and charge.

**Check it.** `./verify.sh` (Python 3 with numpy 2 and scipy, about four minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/tile.py` and `programs/ranks.py` test the finite lemma twice, independently; `programs/ground.py` counts ground states by exact diagonalisation of a smaller relative of the Hamiltonian on 12 and 18 sites, with a control without the flux; `programs/holes.py` computes the weight of two empty sites at distances 1 to 3 (flat); `programs/cylinder.py` makes the numbers of the table (`cylinder.py F 5 4 2 1 .5 .25 .125 .0625 .03125`), and `programs/cylcheck.py` tests it.

The linear law, the separation of spin and charge and the gap use inequalities of two companion papers that were proved with the help of a computer. Nothing here was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
