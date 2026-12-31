# The minimal conductivity of long clean graphene strips is a maximum over fixed contacts that keep the valleys apart

Paper: `graphene-contact-ceiling.pdf` (source `graphene-contact-ceiling.tex`), 1 January 2027.

**The question.** Graphene conducts even when it is neutral and has no charge carriers. For a clean, wide, short strip the textbook value of the conductivity is 4e^2/(pi h), and the noise is one third of the full shot noise (Fano factor F = 1/3). Both were calculated for special contacts. How much current, and how much noise, can other contacts give?

**The result**, for free electrons on the honeycomb lattice, for fixed contacts in the limit of long strips, sigma in units of e^2/h:
- *Contacts with the period of the lattice, current across the zigzag lines.* They do not mix the two valleys. Then 4/pi = 1.273 is the largest conductivity, 1/3 the smallest Fano factor, and the two measured numbers obey 1/3 <= F <= 1 - (pi/6) sigma.
- *Periodic contacts that mix the valleys* (period of three atoms, or current along the zigzag lines). They can exceed 4/pi, but not by more than the factor 1.0738287 if they respect time reversal. This number is sharp.
- *At finite length* a given strip, say of 200 nm, need not obey these bounds for every contact. They hold up to C/M (M rows) for contacts whose response does not change sharply with the transverse momentum (short reach). For the conductivity the constant C is explicit if the valleys stay apart; for contacts that mix the valleys, and for the noise, it was not computed. The condition is needed: nearly closed contacts tuned to the length exceed the bounds, in our search at 200 nm up to 3.1 x 4/pi across the zigzag lines (both valleys tuned) and 2.5 x 4/pi along them. The same contacts fall below or close to the ceiling on longer strips.
- *For experiments*, contacts of short reach: conductivity and noise measured on the same strip tell an interface (F above 1/3) from a series resistor (F below 1/3), but only if the contact is known not to mix the valleys; an interface that mixes them can also give F below 1/3. The value 4e^2/h often quoted for large samples is 2.9 times the ceiling; contacts of short reach on clean strips do not explain it, and nothing is claimed for other contacts.

**What it does not say.**
- Nothing about disorder, charge puddles, interaction, finite temperature or charge carriers. The strip must be neutral, wide (three times its length or more) and long compared with the lattice.
- Nothing proved about contacts without any period, about other directions of the current, or about magnetic contacts with a potential that mix the valleys.
- The noise law fails for contacts that mix the valleys: F goes down to 0.199 in a numerical search.

**Whose work this rests on.** The value 4/pi with F = 1/3: Katsnelson 2006; Tworzydlo, Trauzettel, Titov, Rycerz and Beenakker 2006. Two equal contacts described by one number: Schomerus 2007. Independence of the strength of the interface: Blanter and Martin 2007. Square-lattice leads in both directions: Hu and others 2011. A potential line inside the strip that raises the conductivity: Titov 2007. New here, as far as our searches show: the maximum over contacts, the law between conductivity and noise, and the ceiling for contacts that mix the valleys.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About fifteen minutes, one thread, below 280 MB; numpy, scipy and mpmath are needed. The last line must be `RESULT ALL PASSED`. All numbers are floating point, except the enclosure of the constant 1.0738287, which uses interval arithmetic.

| file in `programs` | content |
|---|---|
| `steps.py` | every step of the proofs at random points, the constant, a dense solution of whole strips, strips of finite width; two controls that must fail |
| `strip.py` | random contacts on the lattice in both directions against the limit formulas; four controls that must fail |
| `mixing.py` | contacts with a period of two and three atoms; three controls that must fail |
| `search.py` | direct search for the largest conductivity and the smallest Fano factor; one control that must fail |
| `exact.py` | written independently: strips of any length and period eliminated exactly, random contacts, gradient ascent |
| `periods.py` | infinite length, periods of 1, 2, 3, 6 and 12 cells in both directions; three controls that must fail |
| `finite.py`, `tuned.py` | finite length: contacts tuned to the length, their sensitivity, temperature, share among random contacts; three controls that must fail |
| `uniform.py` | contacts of limited reach, and contacts tuned at 1 K and 4 K; one control that must fail |
| `direct.py` | a third program: tuned contacts at 200 nm at 0, 1, 4 and 10 K, one valley against both; one control that must fail |
| `common.py` | lattice, contacts, limit formulas, memory limit, tests and controls |
| `verify.sh` | runs everything and counts the controls |
| `logs` | outputs of a complete run (1 January 2027), the source of the numbers and of the points in the figure (`figures/points.tex`) |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
