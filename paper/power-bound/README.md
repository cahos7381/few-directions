# A Power Bound for Planar Sets with Few Directions

[Manuscript](power.pdf) · [TeX source](power.tex) · [Theorems and prior work](../../research/Power.md) · [Lean entry](../../Power31.lean) · [Verification](../../VERIFICATION.md#research-statement-and-export-checks)

Given a fixed linear direction budget, how large a subset must lie on a conic? [Paper III](../principal-conic/README.md) guarantees every fixed size. Theorem 1 of this paper gives a positive power of the number of points without any assumption on collinearities. Theorem 2 explains when a long line is unavoidable. The exponent is existential and may depend on the budget. Theorem 5 shows why the dependence is necessary.

## Where to start

The first nine pages give the statements, the structure of the proof and the sharp examples for the line threshold. To follow the argument in the rest of the paper, first read the reduction in M3–M4. A hypothetical sequence of counterexamples gives a stationary law of moving ranks. Its speeds must fall into one of three cases. The authors exclude all three by returning to finite observations.

| Part | Argument | Formal entry |
| --- | --- | --- |
| [M1–M4](power.pdf#page=1) | Statements and reduction to the three cases | [Power theorem](../../Power31/PowerMain.lean) · [Reduction](../../Power31/Limit/PowerCases.lean) |
| [M5–M7](power.pdf#page=7) | Principal conic, dense subsets and examples | [Dichotomy and sharpness](../../Power31/MainStatements.lean) · [Density](../../Power31/DenseLines.lean) |
| [B, F](power.pdf#page=12) | Rank process and recovery of coordinates from the moving columns | [Finite boards](../../Power31/Limit/PowerBoards.lean) · [Earlier inputs](../../Frontier/Flows) |
| [A, §§1–12](power.pdf#page=36) | Angular estimates on products, selection of one scale, transfer to many observers | [Angular estimates](../../Power31/Angular) · [Scales](../../Power31/Scales) · [Finite transfer](../../Frontier/Windows) |
| [L, §§13–16](power.pdf#page=60) | Localization and observation bounds | [Localization](../../Power31/Localization) |
| [T, §§17–23](power.pdf#page=77) | Exactly two speeds | [Two speeds](../../Power31/Two) |
| [R](power.pdf#page=88) | Three or more speeds with repetition | [Repeated speeds](../../Power31/Repeated) |
| [I](power.pdf#page=101) | Injective speeds and the bounded-step obstruction | [Injectivity](../../Power31/Injective) · [Bounded steps](../../Power31/Limit/StepEnd.lean) |
| [U](power.pdf#page=126) | Projected integer boxes and the upper bound on the exponent | [Endpoint obstruction](../../Power31/Box/SieveExponent.lean) |
| [G](power.pdf#page=130) | Independent criterion for conics in generic affine projections | [Projection criterion](../../Power31/Projection/ProjectCriterion.lean) |

Parts T and R use the finite estimates in A and L. Part I uses the common recovery argument. Part U has a direct proof independent of Part G. Sections G5–G7 discuss consequences, interpretation and earlier work. The [separate square-grid paper](../grid-conics/README.md) concerns nonsingular conics in fixed grid coordinates.

## Reproduction and scope

From this directory, run `tectonic power.tex` to build the manuscript. All sections are required. The January 2027 draft was built with Tectonic 0.17.0. The [contents](power.pdf#page=10) and the Lean notes in each part locate the arguments.

After building the library, run `python scripts/research.py claims Power31` at the repository root. The [client](../../scripts/claims/Power31.lean) tests the direction count in coordinates, the interval below three, the conclusion for subsets containing at least half the points and the obstruction at the endpoint. The [selected export](../../verification/research/Power31.txt) has its own target list. The formal checks cover the Lean declarations. The manuscript and its correspondence to the formalization remain open to independent review.

[Contributions](../../README.md#contributions) · [Sources](../../THIRD_PARTY.md) · [CC BY 4.0](../../LICENSE-CC-BY)
