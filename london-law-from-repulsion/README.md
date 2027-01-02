# How a magnetic field enters electrons that only repel each other: bounds of London's form in the bulk and for two slabs with surfaces

Paper: `london-law-from-repulsion.pdf` (source `london-law-from-repulsion.tex`), 2 January 2027, Arhan Canli. It continues the folder `meissner-from-repulsion`.

**The question.** In 1933 Meissner and Ochsenfeld found that a weak magnetic field leaves the inside of a metal when it becomes superconducting. In 1935 F. and H. London described how: the field enters a thin layer at the surface, and the depth does not depend on the field as long as it is weak. Their equation was assumed. Can one prove such a law for electrons whose only interaction is a repulsion, if the field may take any form and has an energy of its own?

**What is proved**, for one designed crystal (cells of two Hubbard plaquettes, U = 2, weak hopping lambda between the cells), at temperature zero, for small lambda, with a classical static field on every face. g is the coupling of the currents to their own field; in all results it is below the threshold at which a single cell lets a field in by itself.

- *Inside the crystal, without a surface (a torus).* For every weak applied field without sources, of any shape, the energy gained by field and electrons lies between two constants times the gain in London's theory, up to a term that is small for large samples. For two thin sheets of external current inside the crystal the mean depth of the field lies between c/(g lambda) and C/(g lambda) cells in every state of lowest total energy, for every weak current, if the crystal is large enough for this current.
- *The folded crystal, a special body with two open surfaces.* Two copies of the crystal lie in the same region of space, woven into each other without touching, and are joined at both surfaces by one common layer of cells. So no cell has lost a bond, and as a network of bonds the body is the torus. A weak field H outside, parallel to the surfaces, enters to a mean depth between c/(g lambda) and C/(g lambda). The two bounds do not depend on H, but the body has to be thicker when the field is weaker (thickness at least m^3/(2H^2), m proportional to g lambda, and the width is twice the thickness).
- *The ordinary slab with two open surfaces*, at least twice as wide as thick, in a weak field H parallel to them. The flux inside is at most C per unit of surface, for every thickness. Without an applied field the only state of lowest energy has no field.

**What is not proved.**

- D. Goel's open question about a slab (doi:10.5281/zenodo.25747378, version 3, Open Question 7.4): exponential decay of the field inside a slab or half-space, and an upper bound for the depth. An upper bound for the mean depth is proved for the folded crystal only, at a thickness that depends on H; exponential decay is not proved for any body. For the ordinary slab the constant C does not become small with H, so the bound for the depth is C/|H| and grows when the field gets weaker. That is not London's law.
- Where the field sits; exponential decay, also in the bulk.
- Numbers: there are none for the largest lambda, the largest field and the constants; the proofs would give only useless ones.
- For a crystal of a fixed size nothing is said about the very weakest currents and fields.
- The applied field passes between the cells only; its flux through the small faces of the cells is neglected.
- The site energies alternate and have to be tuned within a window proportional to lambda squared, and the signs of the hops between cells are prescribed.
- Nothing above temperature zero, nothing about strong fields, and no material.

**What was known.** D. Goel (December 2026) proves, for crystals of the same kind, that the static linear response to a prescribed potential between the cells lies between two constants; a bound for the depth in linear response, without flux in the cells, would follow from it. Here the field is found as the minimiser among all fields on all faces, at a finite strength. Our earlier papers on slabs treat rotors or models with pairs built into the Hamiltonian.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about two minutes, below 280 MB; `PYTHON=...` chooses the interpreter). It compares all files with `SHA256SUMS` and runs `spins.py`, `shapes.py`, `open_row.py`, `twist.py` and `folded.py`: floating point tests of single steps on small systems, with false versions that have to fail. They are no part of the proofs. The certified numbers of the cell come from the programs in `meissner-from-repulsion`.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
