# The certificates

`torus.json` is for every flat torus with shortest period at least 9 sqrt(2) magnetic lengths, `plane.json` for the plane.
Both contain the same matrices and allowances; only the entry `lam` differs.

Each file is one JSON object. The names on the right are those of the paper (Sections 5, 7 and 8).

| key | value | meaning |
|---|---|---|
| `q` | 70 | all integers below are in units of 2^-70 |
| `lam` | `"9"` or `null` | lower bound for the shortest period divided by sqrt(2) magnetic lengths; `null` is the plane |
| `Dt` | 40 | N_0, the largest degree n of the explicit four-body blocks |
| `theta` | `"570791/10000000"` | theta, the share of the four-body term that pays the prices |
| `families` | 25 objects, keys `"-11"` to `"13"` | the matrices G^t, t = D - k |
| `b` | 40 lists, keys `"0"`, `"2"` to `"40"` | the allowances b_(n,d), d = 0, ..., n (n = 1 is not needed) |

An object in `families` has two entries.

- `basis`: the rows of G^t in order. A row is `[k, D]` with D - k = t, D not 1, or `"T"` (only for t = 0).
- `low`: the lower triangle, row by row. The integer in row a, column c is

      2^70 * G_ac * sqrt(k_a! D_a! k_c! D_c!)

  with the factor 1 in place of sqrt(k! D!) for the row `"T"`. So the file does not contain G itself. Read as G, the numbers do not satisfy the inequalities.

The programs accept only files of exactly this form:

- the six keys of the first table and no others, no key twice in an object;
- with the largest k and the largest D that occur, every row `[k, D]` with D not 1 exactly once, and `"T"` exactly once; k + D at most 25 for these two;
- lower triangles of the right size; complete lists `b` for n = 0, 2, 3, ..., N_0, with no negative number; N_0 at most 60;
- integers as strings in the usual decimal form; `lam` and `theta` as positive fractions `"p"` or `"p/q"`, `lam` at least 9, `theta` below 1.

With this scale the four-body inequalities have rational coefficients in the coordinates of Section 8.2, and exact arithmetic can decide them.
A small example: the entry `"T"`, `"T"` is 581165258173344579584, so G_TT = 581165258173344579584 / 2^70 = 0.492266...
