# The main conic theorem and its consequences

[Paper III](../paper/principal-conic/README.md) · [Guide to the proof](../paper/principal-conic/Guide.md) · [Module index](MODULES.md) · [Audit](../CheckAll.lean)

Use `import Lift30` for this development. Its [root](../Lift30.lean) imports the [earlier results](../Directions.lean) and adds the theorems below. In the paper, short file names such as `JointProfile` are file stems. For example, its import path is `Lift30.Thresholds.JointProfile`. Most results are in the namespace `Directions.BandGap.Lift`.

## Main statements

| Claim | Start here |
| --- | --- |
| A nondegenerate conic with sharply bounded exceptions under a fixed line bound | [CapLinear](CapLinear.lean) · [FanFloor](FanFloor.lean) · [FanStrip](FanStrip.lean) |
| A possibly degenerate conic through any fixed number of points, without a line bound | [`elekes_any`](CapLinear.lean) |
| Seven saved directions in general position force an ellipse with its centre allowed | [`seven_directions`](Linear.lean) |
| One totient formula for every budget from $n$ through $2n-7$ | [`Drop.finite_minimum`](PaperFinite.lean) |
| The full general-position staircase | [StairGeneral](StairGeneral.lean) · [StairLimits](StairLimits.lean) · [`exclude`](BelowCorollary.lean) |
| Simultaneous deletion at every fixed jump | [`Drop.sharp_deletion`](PaperChain.lean) · [The $5/3$ case](Deletion.lean) |

`Exclusion` is an intermediate geometric statement. Use `Directions.BandGap.Lift.exclude` as its proof when reading the limit theorems. The predicate `Drop.Five` in the arithmetic development also has a proof, [`Drop.five`](Thresholds/Spectrum.lean).

## Following the argument

1. [DrawingAll](DrawingAll.lean) assembles the geometric argument. [Flows](Flows) and [Ranks](Ranks) encode the order in rotating projections and passage to a stationary law. [Local](Local) contains the changes of coordinates, field estimates and the obstruction to persistent motion. See [BelowTwo](BelowTwo.lean) and [RatioObstruction](RatioObstruction.lean).
2. [Incidence](Incidence) treats bounded collinearity, sharp examples and the exceptional configurations. [Background](Background) contains the additional geometric, combinatorial and algebraic inputs. The original [Directions](../Directions/README.md) files remain in their previous locations.
3. [Fields](Fields) and [Thresholds](Thresholds) assemble the arithmetic. Compare [the uniform spectrum](Thresholds/Spectrum.lean), [the deficit-three case](Thresholds/FringeGlobal.lean), [simultaneous jump profiles](Thresholds/JointProfile.lean), [boundary behaviour](Thresholds/JointBoundary.lean) and [infinite optimal chains](Thresholds/JointInfinite.lean).
4. [Pencils](Pencils) and [Torsion](Torsion) study intersections of direction sets and the action on roots of unity. The [companion notes](../paper/principal-conic/README.md#companion-results) distinguish formal statements and further written deductions. Papers IV and V can be built [independently](../studies/README.md).

The [complete verification](../VERIFICATION.md) includes this library, [Addenda](../Addenda/README.md) and [Frontier](../Frontier/README.md). Individual theorem records include auxiliary lemmas.
