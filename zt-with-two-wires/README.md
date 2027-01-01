# A thermoelectric figure of merit that an uneven sample cannot fake

Paper: `zt-with-two-wires.pdf` (source `zt-with-two-wires.tex`), 1 January 2027.

**The problem.** zT = S^2 sigma T / kappa is usually put together from separate four-probe measurements. In an uneven sample this value has no upper limit.

**The rule (proved).** Put a solid metal block on each of two opposite faces of ONE piece. Read the electric power P of the heater (not the heat at the sink), the full temperature difference dT between the blocks (heater T_h, sink T_c), the open-circuit voltage V, and the steady resistance R between the blocks, contacts included. Then

    T_c V^2 / (P dT R)  <=  largest local zT in the sample

for every shape and every kind of unevenness, without magnetic field, as long as no place is hotter than the heater (otherwise up to the factor T_max/T_h). Contact resistance and lost heat cannot push it above the best local zT.

**What a small mistake does (limits proved, in units of the best local zT).** Heat lost, P read at the heater: 1. Steady resistance: 1. Heat read at the sink while 5 per cent is lost on the way: 1.053. Five per cent of heat from outside: 1.05. dT read 5 per cent too small: 1.053. Wires of 40 microvolt/K not corrected at 200 microvolt/K: 1.44. Resistance read at too high a frequency, with probes on the sample or with contacts that are not ohmic: no limit.

**Large temperature differences (proved).** If the piece delivers the electric power W, then zT_max >= 4e/(1-e)^2 with e = ln(1/(1-W/P)) / ln(T_h/T_c).

**How false the usual value can be (computed, model bar).** Probes on an edge piece behind a seam of a tenth of the height: 1.25 times too high if the seam conducts ten times worse, 4.8 times if a hundred times worse. In 600 random patchworks it never exceeded the best place: the special situation is needed.

**The price (estimated).** A leg of 3 mm with good contacts reads about 0.9 of its zT at room temperature. Films on a substrate: not usable.

**Not shown.** Magnetic fields, magnetised samples, moving ions, readings from different pieces or directions, contacts that are not ohmic. The value is a floor for the best place, not the zT of the whole sample.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant. The idea goes back to Bergman and Levy (1991), who proved that a composite never has a higher figure of merit than its best component.

**Programs.** `programs/verify.sh` runs everything (Python 3 with numpy and scipy, about two minutes, below 150 MB) and must end with `ALL PASSED`.

| program | checks |
|---|---|
| `networks.py` | random bodies in three dimensions, small differences; two controls must fail |
| `finite.py` | networks with Joule and Peltier heat, large differences; one control must fail |
| `elements.py` | second method (finite elements): 50 random bodies, a seam, the mistakes of Table 1; three controls must fail |
| `seam.py` | the bar of Figure 1 and 600 random patchworks |
| `legs.py` | losses by contacts and side faces |
| `figure.py` | draws Figure 1 from `seam.log` (needs matplotlib; not part of `verify.sh`) |

Licence: CC BY 4.0, see `LICENSE`.
