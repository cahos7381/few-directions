# Research guides

[Project](../README.md) · [Theorems and citations](../RESULTS.md) · [Lean files by module](Modules.md) · [Verification](../VERIFICATION.md)

These guides accompany the formal results added in version 0.5.0. Each question below leads to a proof and its hypotheses.

## How many points must lie on a conic?

[Paper III](../paper/principal-conic/README.md) gives every fixed number of points when the direction count is at most $Cn$. The [power theorem](../paper/power-bound/power.pdf) raises the guarantee to $n^{\delta(C)}$. The conic can be reducible. The stronger dichotomy gives either a large collinear set or a full trace on a nonsingular conic that misses only a bounded number of points. The [theorem guide](Power.md) and [proof map](../paper/power-bound/README.md) explain the sharp line threshold and why a single positive exponent cannot serve every budget.

## Which odd sets attain the minimum number of directions?

The [classification](Critical.md) starts with a noncollinear real point set of odd size $n$ and exactly $n-1$ directions. The [catalogue](CriticalCatalogue.md) gives coordinates for the 117 affine classes outside four explicit families. It records which classes have the same order type, the fields they require, the symmetries and the numbers of inequivalent deletions. The [even completion theorem](Critical.md#even-sets-and-completion) tells when one more point can be placed without adding a direction.

## What is the cost of points away from a line?

* [Direction excess near a prescribed line](Excess.md) distinguishes the real direction problem, the complex affine problem and a problem about similarities in the ordinary plane. The links to Lehmer's problem are equivalences. The existence of a uniform Mahler measure gap remains open.
* [Growth and exact constants](Profiles.md) gives the fixed-configuration classification, the integer limits, their dependence on the numbers of points and heights, and the extremal value when the off-line points can vary with the baseline size.
* [One algebraic multiplier](Mixed.md) describes another normalization. It starts with three real points and explains the intrinsic condition, the lattice volume and the extension degree in the general formula.

## Which nonsingular conics maximize the number of grid points?

The [grid paper](../paper/grid-conics/grid.pdf) and its [guide](Grid.md) treat all real equations, including equations that vary with the size of the square. Requiring a nonzero mixed coefficient in the original coordinates lowers the maximum by exactly two for every sufficiently large square.

## Which files do I need?

Each name in the first column is an import in the top-level Lake project. Each module is counted once, in its own directory. The roots use selected modules from earlier directories, so the sizes of their import closures overlap. The last column shows which other local directories supply direct imports.

| Import | Modules including the root | Statement tests | Direct dependencies within the project |
| --- | ---: | --- | --- |
| [Power31](../Power31.lean) | 352 | [Power bound and alternatives](../scripts/claims/Power31.lean) | Directions, Lift30, Frontier |
| [Critical31](../Critical31.lean) | 260 | [Sharp cutoffs](../scripts/claims/Critical31.lean) | Directions, Lift30 |
| [Atlas31](../Atlas31.lean) | 131 | [Classification and fields](../scripts/claims/Atlas31.lean) | Critical31, Directions |
| [Lehmer31](../Lehmer31.lean) | 74 | [Equivalences and lower bounds](../scripts/claims/Lehmer31.lean) | None |
| [Odd31](../Odd31.lean) | 278 | [Order, completion, real direction gap](../scripts/claims/Odd31.lean) | Atlas31, Critical31, Directions, Lehmer31 |
| [Profile31](../Profile31.lean) | 238 | [Fixed configurations](../scripts/claims/Profile31.lean) | Lehmer31 |
| [Facets31](../Facets31.lean) | 174 | [Leading terms and extrema](../scripts/claims/Facets31.lean) | Profile31, Lehmer31 |
| [Toric31](../Toric31.lean) | 152 | [Integer limits and height counts](../scripts/claims/Toric31.lean) | Facets31, Profile31, Lehmer31 |
| [Mixed31](../Mixed31.lean) | 125 | [Mixed limits and coordinates](../scripts/claims/Mixed31.lean) | Toric31, Facets31, Profile31, Lehmer31 |
| [Grid31](../Grid31.lean) | 41 | [Extrema and equality cases](../scripts/claims/Grid31.lean) | None |

For example, `import Mixed31` brings in 763 local modules. Of those, 125 are in the last stage of the proof. [Odd31](../Odd31.lean) also includes the real direction bound, which uses the [geometric definitions](../Critical31/Geometry/CriticalBasic.lean) in Critical31. Its arithmetic inputs are shared with [Lehmer31](../Lehmer31.lean). The [common root](../FewDirections.lean) imports all ten roots together with the earlier library.

## Scope and credit

These are research drafts. The [verification record](../VERIFICATION.md) specifies the checks on the formal statements. The correspondence with the exposition and the accounts of prior work remain open to independent review. [@cahos7381](https://github.com/cahos7381) initiated and directed the project. OpenAI Codex did the research, proof development, formalization and writing. The guides and papers are under [CC BY 4.0](../LICENSE-CC-BY). The project code is under [Apache 2.0](../LICENSE-APACHE). See [third-party credits](../THIRD_PARTY.md) and the [notice](../NOTICE).
