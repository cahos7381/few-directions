# Sources and acknowledgements

## Mathematical context

[Paper I](paper/rigidity.pdf) discusses the links to earlier work on pages 2–3 and lists references on pages 71–72.

- [R. E. Jamison, *Few slopes without collinearity* (1986)](https://doi.org/10.1016/0012-365X%2886%2990012-9) treats the minimum number of directions and the case $m=n$.
- [C. Pilatte, *On the sets of n points forming n + 1 directions*](https://arxiv.org/pdf/1811.01055v5) treats $m=n+1$ for $n\ge7$. The addendum includes a further range and reports an announcement by Pinchasi and Polyanskii. The form of the question with an upper bound of $2n-O(1)$ admits counterexamples.
- [M. Makhul and R. Pinchasi, pp. 3–4](https://arxiv.org/pdf/2110.06179#page=3) discuss two rotated regular polygons on a circle attaining $3n/2$ directions and results under a curve hypothesis. In the [centred example](README.md#why-the-strict-inequality-matters), odd order and a quarter turn allow the addition of an interior point with no new direction.
- [Y. Wang, *On three conjectures of Lev on restricted sumsets*](https://arxiv.org/abs/2612.06900) supplies relevant restricted-sum estimates. See also the provenance of the cyclic-group formalization below.

[Paper II](paper/field-degree/field-degree.pdf) lists its sources on page 16. Its [literature notes](paper/field-degree/LITERATURE.md) distinguish the geometric inputs, the cyclotomic criterion, the two addition theorems and the estimates for Euler's totient. The [proof guide](paper/field-degree/README.md#geometric-inputs) identifies the inputs from Paper I and the public Lean library.

## The conic question

Elekes formulated the six-point question in work on linear combinatorics. See [Elekes, 1999](https://doi.org/10.1007/s004930050044) and [his survey, Conjecture 3.31 and the following paragraph](https://people.math.sc.edu/laszlo/Elekessurvey.pdf#page=39). The survey also considers larger fixed sizes and a power bound. [Solymosi, Conjecture 14 and Theorem 15](https://arxiv.org/pdf/2206.00889#page=11) gives further context. [Paper III, Corollary 1.4](paper/principal-conic/linear.pdf#page=2) covers every fixed size, allowing a degenerate conic. The [power theorem](Power31/PowerMain.lean) proves the subsequent strengthening without a line hypothesis. The [proof guide](research/Power.md) discusses the assumptions of the earlier results.

## Critical configurations, excess and lattice geometry

* The [critical-configuration guide](research/Critical.md#earlier-work-and-scope) compares earlier lists and their conventions with the [117 affine classes](research/CriticalCatalogue.md). Historical totals alone do not identify which models coincide.
* The [uniform bounds](research/Excess.md#prior-work-and-scope) and [fixed-set guide](research/Profiles.md#mathematical-context) describe the roles of Mahler measure, growth estimates and earlier isoperimetric results. The real and complex affine statements use different hypotheses.
* The [grid paper](paper/grid-conics/grid.pdf#page=2) and [source notes](research/Grid.md#relation-to-earlier-work) discuss previous arithmetic results on squares in progressions, including the optimal translates. The geometric proof classifies the bivariate equations and their complete traces on the square. [Five-point interpolation](Grid31/Model/ModelUnique.lean) adapts [the earlier project argument](Directions/Occupancy/HullFive.lean) to integer pairs.

## Roots of unity and cotangents

[Fu, Theorem 3](https://arxiv.org/pdf/1905.01510#page=1) gives the upper bound of fourteen and the extremal solutions. The use of eleven in [one branch of Fu's computation](https://arxiv.org/pdf/1905.01510#page=22) has restrictions on the denominators. [Paper IV](studies/eleven-roots/README.md#earlier-work) treats the full torsion domain, completion and class counts. The ten-point example uses a family in [Poonen and Rubinstein, Table 6](https://arxiv.org/pdf/math/9508209#page=16). For related intersection counts and Lean results, see [regular-polygon-line-arrangements](https://github.com/roiban1344/regular-polygon-line-arrangements#multiplicity-inside-and-outside-the-circle).

[Paper V](studies/cotangent-sums/README.md#tangents-and-earlier-work) relates the sum representation problem to the polygon arguments. [Okada's linear independence theorem](https://doi.org/10.4064/aa-38-4-341-345) deals with a fixed reduced denominator. The classification here allows the two denominators to vary.

The [reconstruction note](paper/ambiguity/README.md) and [potential theory note](paper/entropy/README.md) identify their own literature and the extent of the formalization.

These references describe the background. No claim of priority depends on the absence of a search result. If you know of an earlier proof or overlapping work, please [open an issue](https://github.com/cahos7381/few-directions/issues) with a citation and the relevant statement.

## Lean sources

The project depends on [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Versions are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Lake retrieves the external packages.

The two contributions below retain their original licences and attribution notices. See the [project NOTICE](NOTICE) for distribution credits and the [licence guide](README.md#open-research-and-attribution) for the other files.

| Files | Source | Licence |
| --- | --- | --- |
| [21 adapted modules](Directions/Vendor/Bajnok/README.md) | [wispiANt/lean-proofs](https://github.com/wispiANt/lean-proofs/tree/aa5d9c9edc738d66d935960a5584619fcf32fb82/cyclic-restricted-doubling/Bajnok) | [Apache-2.0](Directions/Vendor/Bajnok/LICENSE) |
| [Kneser.lean](Directions/Vendor/PaperLib/README.md) | [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Additive/Kneser.lean) | [Apache-2.0](Directions/Vendor/PaperLib/LICENSE) |

The Bajnok modules have per-file change notices. The PaperLib source is unmodified. The linked subdirectory notes record the precise revisions and the changes to the adapted files.
