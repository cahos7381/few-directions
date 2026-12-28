# Restricted doubling in cyclic groups

The 21 Lean files in this directory come from [wispiANt/lean-proofs, cyclic-restricted-doubling/Bajnok](https://github.com/wispiANt/lean-proofs/tree/aa5d9c9edc738d66d935960a5584619fcf32fb82/cyclic-restricted-doubling/Bajnok), commit `aa5d9c9edc738d66d935960a5584619fcf32fb82`, under the [Apache License 2.0](LICENSE). The mathematical input is Proposition 2.1 of [Yu-jie Wang, *On three conjectures of Lev on restricted sumsets*](https://arxiv.org/pdf/2612.06900v1#page=4). Credit for that result and the upstream formalization belongs to their respective authors.

The copy contains [Bound.lean](Bound.lean) and its dependencies. The original namespaces `Bajnok` and `Bajnok.Wang` remain. The local project uses Lean and Mathlib 4.37.1. The upstream project used 4.37.0.

## Changes

- Imports now use the prefix `Directions.Vendor`. The end-of-file axiom queries have been replaced by the project audit in [Check.lean](../../../Check.lean).
- [Lifts.lean](Lifts.lean) omits the unused projection argument. It retains the definitions, the doubling map and the diagonal case of Scherk–Kemperman.
- [Spectrum.lean](Spectrum.lean) omits the character construction over an algebraic closure. The complex-valued character used here is constructed in [FiniteImage.lean](../../Occupancy/FiniteImage.lean).

[Approximation.lean](../../Occupancy/Approximation.lean) models the required finite subsets of the circle and their products in a group of roots of unity. [GapSix.lean](../../Occupancy/GapSix.lean) uses the transferred bound in the one-interior-point problem. Kneser's theorem is supplied separately by [PaperLib](../PaperLib/README.md).
