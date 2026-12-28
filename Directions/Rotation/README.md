# The cost of a half-turn

[Proof guide](../README.md) · [Paper guide](../../paper/README.md) · [All modules](../../MODULES.md)

A full half-turn requires at least $69880/45961$ units of slope mass.

**Entry point** · [JamisonRotationBudget.lean](../JamisonRotationBudget.lean)

## Supporting modules (59)

Descriptions use the source headings where available. Otherwise the list shows the first few declaration names.

[K](#k) · [V](#v)

### K

- [Kinetic27Anchor](Kinetic27Anchor.lean) — Two separated persistent windows in a fast turn
- [Kinetic27Approx](Kinetic27Approx.lean) — Piecewise paths with accumulated exceptional time
- [Kinetic27Budget](Kinetic27Budget.lean) — The cost of a complete sweep
- [Kinetic27Cell](Kinetic27Cell.lean) — Transverse limits on a horizontal window disjoint from the pivot
- [Kinetic27Clock](Kinetic27Clock.lean) — Finite absolutely continuous clocks and their densities
- [Kinetic27Compact](Kinetic27Compact.lean) — Pointwise compactness of the rank and exceptional time
- [Kinetic27Conclusion](Kinetic27Conclusion.lean) — A direction budget from controlled rotating cuts
- [Kinetic27Control](Kinetic27Control.lean) — Scalar functions controlled by CDF increments
- [Kinetic27Dichotomy](Kinetic27Dichotomy.lean) — Slow motion or simultaneous crossings on both sides of a probe
- [Kinetic27Endpoint](Kinetic27Endpoint.lean) — Endpoint estimates near the vertical direction
- [Kinetic27Envelope](Kinetic27Envelope.lean) — Pointwise Lipschitz bounds via upper and lower envelopes
- [Kinetic27Exchange](Kinetic27Exchange.lean) — A fast probe forces a bounded slope for the intercept
- [Kinetic27Greedy](Kinetic27Greedy.lean) — Finite adaptive motion with a minimum attempted step size
- [Kinetic27Jump](Kinetic27Jump.lean) — Local motion robust under perturbations of the starting state
- [Kinetic27Local](Kinetic27Local.lean) — A one-dimensional pointwise differentiability lemma
- [Kinetic27Lower](Kinetic27Lower.lean) — Assumptions for motion on the full slope chart
- [Kinetic27Motion](Kinetic27Motion.lean) — Metric families parametrized by a clock and a rank
- [Kinetic27Moving](Kinetic27Moving.lean) — Moving the transverse slice to zero intercept
- [Kinetic27Nearby](Kinetic27Nearby.lean) — The strict local step prevents nearby exceptional increments
- [Kinetic27Norming](Kinetic27Norming.lean) — Countable norming families for horizontal half-plane probes
- [Kinetic27Paste](Kinetic27Paste.lean) — Pasting bounded-speed rank curves at prescribed clock times
- [Kinetic27Pivot](Kinetic27Pivot.lean) — Removal of the pivot and all real horizontal distribution functions
- [Kinetic27Plane](Kinetic27Plane.lean) — Distances and scalar probes for moving half-planes
- [Kinetic27Primitive](Kinetic27Primitive.lean) — The fundamental theorem for functions controlled by a clock
- [Kinetic27Rank](Kinetic27Rank.lean) — Absolutely continuous majorants and representatives of mass ranks
- [Kinetic27Reach](Kinetic27Reach.lean) — Removal of the exceptional time in the path limit
- [Kinetic27Regular](Kinetic27Regular.lean) — Transfer of local first variation to a regular motion
- [Kinetic27Relative](Kinetic27Relative.lean) — Relative two-scale estimates and existence of limits
- [Kinetic27Short](Kinetic27Short.lean) — Uniform short steps along arbitrary curves of controlled rank
- [Kinetic27Slice](Kinetic27Slice.lean) — A finite atomless slice from vertical increments
- [Kinetic27Speed](Kinetic27Speed.lean) — An upper speed from a countable family of scalar probes
- [Kinetic27Splice](Kinetic27Splice.lean) — Splicing two opposite paths at a common rank
- [Kinetic27Subdivision](Kinetic27Subdivision.lean) — Rational subdivisions away from the pivot
- [Kinetic27Thin](Kinetic27Thin.lean) — Local diffuseness from paired windows and rectangle tests
- [Kinetic27Transverse](Kinetic27Transverse.lean) — Comparison between the moving boundary and a fixed transverse increment
- [Kinetic27Turn](Kinetic27Turn.lean) — Observation bounds from the two signs of a half-plane change
- [Kinetic27Wedge](Kinetic27Wedge.lean) — The first variation of half-plane distance at an ordinary slice

### V

- [Volterra27Affine](Volterra27Affine.lean) — Transport of normalized tests under increasing affine changes
- [Volterra27Atlas](Volterra27Atlas.lean) — A common full set of slopes, independent of the origin
- [Volterra27Benefit](Volterra27Benefit.lean) — The shorter of two unselected rank tails
- [Volterra27Clipping](Volterra27Clipping.lean) — A pointwise CDF comparison for clipped tail masses
- [Volterra27Comparison](Volterra27Comparison.lean) — A finite-mesh comparison for the cumulative mass variable
- [Volterra27Cross](Volterra27Cross.lean) — Exact cross terms for unequal upper and lower tails
- [Volterra27First](Volterra27First.lean) — First moments and same-side energies in reversed rank coordinates
- [Volterra27Fold](Volterra27Fold.lean) — From the whole-slice test to a folded first moment
- [Volterra27Inverse](Volterra27Inverse.lean) — From a weighted median inequality to a uniform moment bound
- [Volterra27Median](Volterra27Median.lean) — The weighted median estimate for an arbitrary atomless slice
- [Volterra27Moment](Volterra27Moment.lean) — Tail masses and backward moments of a monotone profile
- [Volterra27Normalized](Volterra27Normalized.lean) — The normalized obstruction using only equal-rank pairs of tails
- [Volterra27Outer](Volterra27Outer.lean) — The CDF order for outer portions of a quantile law
- [Volterra27Polynomial](Volterra27Polynomial.lean) — Polynomial certificates for the weighted median comparison
- [Volterra27Sampled](Volterra27Sampled.lean) — Admissible velocities at an arbitrary product tangent
- [Volterra27Saving](Volterra27Saving.lean) — Pointwise clipping increases the energy of the unselected remainder
- [Volterra27Shape](Volterra27Shape.lean) — Normalized quantiles, their tails and the middle measure
- [Volterra27Test](Volterra27Test.lean) — A scalar tail test with a prescribed weighted median
- [Volterra27Transfer](Volterra27Transfer.lean) — Clipping transfers every tail test to the scalar inequality
- [Volterra27Translate](Volterra27Translate.lean) — Translating interval tests to a possibly nonzero median
- [Volterra27Velocity](Volterra27Velocity.lean) — An admissible velocity from an arbitrary realized trace
- [Volterra27Whole](Volterra27Whole.lean) — An explicit obstruction from the whole-slice test

<!-- Generated by scripts/proof_index.py -->
