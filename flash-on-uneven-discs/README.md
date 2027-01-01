# What an uneven disc can do to a laser-flash thermal conductivity

Paper: `flash-on-uneven-discs.pdf` (source `flash-on-uneven-discs.tex`), 1 January 2027.

**The question.** The laser-flash method takes the disc to be uniform. How wrong can the thermal conductivity be when it is not?

**The answer, without heat loss.**
- Layers, skins and glue lines across the whole disc: the half-time value is never below 0.7545 of the steady value of the same disc, the area method never below 2/3 (proved). There is no upper limit: two skins of 5 per cent, 100 times worse, read 4.1 times too high (computed).
- Unevenness sideways: the same floors hold against the steady value at uniform heat flux (proved), but not against the value between isothermal plates. A wide delamination under 60 per cent of the face reads 0.13 of the plate value (computed).
- One curve can show the difference: in every layered disc the half-time value is at most 1.2014 times the area value, and the rise from 60 to 80 per cent takes no longer than the rise from 20 to 60 (proved). A curve that keeps these rules is no proof of an even disc.
- With loss at the faces both tests stay valid if the curve is divided by its own late exponential (proved).

**When the test 1.2014 may be used.** Divide out the loss first, with a line fitted late in the curve (30 to 50 half times for a disc 16 times as wide as thick: a line fitted at 6 to 10 half times hides every delamination we computed). Know the plateau to about 1 per cent, let the detector average the whole rear face, use an opaque sample. Otherwise a perfectly uniform disc can fail it (computed): with a loss of 0.1 k/L per face left in, the ratio reads 1.27; with a detector at the centre of a disc ten times as wide as thick, a flash 2 per cent weaker at the centre gives 1.21. The paper lists the sizes.

**What is not covered.** The floor for the half time of an undivided curve with loss (computed only), loss at the rim, light or radiation inside the sample, measured data, the best constant for the half time (between 0.7545 and 0.7617).

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about a minute and a half, below 210 MB; `PYTHON=...` chooses the interpreter). `programs/verify.py` repeats the tables and tests random discs, with six false statements that have to fail. `programs/second_check.py` is a second program with other methods: it repeats six rows of the table and the three sheets, and computes all sizes for loss, pulse, plateau, light, flash and detector, with two false statements that have to fail. `programs/figure.py` draws the figure (needs matplotlib). Results: `programs/logs/verify.log` and `programs/logs/second_check.log`.

The proofs in this paper were made by AI systems; no human specialist has checked them.
