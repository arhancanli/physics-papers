# Hall conductivity of uneven films from rim potentials

Paper: `hall-conductivity-from-a-rim-curve.pdf` (source `.tex`), 1 January 2027.

**The rule.** Pass a current from contact 1 to contact 3 and note the potential u along the rim; pass it from 2 to 4 and note u'. The Hall conductivity of the sheet is the antisymmetric Hall resistance divided by the area inside the closed curve (u, u'). This is exact for every unevenness and anisotropy of the longitudinal conductivity and every contact resistance (proved), if the Hall conductivity itself is uniform.

**In practice (computed).** Square film, pads half a side long, two probes in each gap: wrong by less than 1 per cent when the longitudinal conductivity differs by a factor of 4 between patches, where inverting the resistivity tensor is wrong by 6 to 20 per cent (rms) if it is ten times the Hall conductivity.

**What spoils it.** Pad potentials used in place of film potentials when the contacts are bad (too low), a hole whose edge is not read (always too low, proved), probes inside the edge (too high), no probes between the pads (too low). The Hall voltage must be read as a fine difference: if every potential is wrong by 1 per cent, the result is wrong by about (longitudinal / Hall conductivity) per cent. Table 1 has the sizes.

**Heat.** With a loss to the bath and a sink held at the bath the value comes out too high, by half the lost part of the power in a symmetrical film and by 0.25 to 0.9 times the lost part in uneven ones. Reverse the field; exchanging heater and thermometers can show a Hall signal where there is none.

**When it does not help.** Hall conductivity itself uneven, for example through thickness or, in the ordinary Hall effect, mobility (only a mean between the smallest and the largest value is read, low if it follows the longitudinal conductivity), parallel layers or phonons (only the sum), longitudinal conductivity not larger than the Hall conductivity or nearly even (the usual way is good enough).

**What is known.** The core, a uniform antisymmetric part acts only at the rim, is common knowledge; the paper lists what was read and what not. Five older papers were not open to us and were not read (van der Pauw 1958, Volger 1950, Stroud and Bergman 1984, Koon and others 2013 and 2014); one of them may have the rule.

**Use it.** `python3 programs/rim_area.py FILE` turns twelve potentials per state into the Hall conductivity; `programs/example.txt` shows the format.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about two minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `rim_rule.py`: all tables, potential formulation. `second_stream.py`: stream function, where the rule is not built in. `crossing_test.py`: the closed curve on finer meshes. `practice.py`: written without the others; random resistor network, nonconforming elements, real probes and voltmeters, uneven thickness and mobility, heat loss. Controls that must miss are in each. `figure.py` draws the figure (needs matplotlib).

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0.
