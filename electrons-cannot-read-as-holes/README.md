# Electrons cannot read as holes when the four contacts are on the rim: proof of a known rule for any sheet

Paper: `electrons-cannot-read-as-holes.pdf` (source `electrons-cannot-read-as-holes.tex`), 1 January 2027.

**The question.** The sign of the Hall voltage tells whether a film conducts by electrons or by holes. Uneven n-type samples have been read as p-type. When can this happen?

**The answer.** Not if three conditions hold (a rule known from computations since 1993; here is a proof for every film): the film is one thin conducting sheet; the four contacts are on its outer rim (not inside, not on the edge of an opening); and they are used in order, each current running between opposite contacts. Then the Hall reading [R_13,24 - R_24,13]/2 at one field (or half the difference between field up and field down) is an average of the local Hall resistances with weights that are nowhere negative. This holds for every shape, every unevenness and anisotropy, every field, also with openings and metal islands.

**What it does not protect from.**
- Stacked layers with opposite carriers: a thin layer of a few mobile holes can turn the sign of the whole sheet.
- Two carrier types at the same place; the local sign can then change with the field.
- Thick, three-dimensional samples.
- Layers that are fed through windows inside the film.

**With contacts inside** the protection is lost. Even a film of uniform density can then read the wrong sign, if the mobility is uneven. A table gives the unevenness that is enough.

**Earlier work.** The rule itself is not new. Koon and Knickerbocker (1993) computed the weights for square and circular samples and state that they are non-negative if all probes lie at the edge. Bierwagen, Ive, Van de Walle and Speck (2008) found with finite elements that contacts at the corners recover the correct carrier type. Koon and others (2013) obtained the weight for weak unevenness and weak field from two solutions of Laplace's equation. Of these papers only the abstracts were read. The sign of the weight for a film without openings also follows, after a limit, from a theorem of Alessandrini and Nesi (arXiv:0707.0727, Theorem 2.4). Added here, as far as searched: the exact link of that theorem to the Hall reading, a direct proof that also covers openings, electrodes, metal islands and layers joined at the contacts, and the section on contacts inside.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too.

## How to run the programs (they illustrate the theorem; the proof is in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About ten seconds (measured: 10), one thread, about 100 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. Five controls break one condition each and must fail. `programs/disc.py` makes the table, `programs/film.py` the finite-element tests, `programs/figure.py` the figure (needs matplotlib). Logs of our run are in `programs/logs/`.

Licence: CC BY 4.0, see `LICENSE`.
