# Direction counts on marked subsets

[Proof guide](../README.md) · [Paper guide](../../paper/README.md) · [All modules](../../MODULES.md)

Count the missing directions on a marked subset and follow the consequences for the convex hull.

**Entry point** · [JamisonOccupancy.lean](../JamisonOccupancy.lean)

## Supporting modules (265)

Descriptions use the source headings where available. Otherwise the list shows the first few declaration names.

[A](#a) · [B](#b) · [C](#c) · [D](#d) · [E](#e) · [F](#f) · [G](#g) · [H](#h) · [I](#i) · [L](#l) · [M](#m) · [N](#n) · [O](#o) · [P](#p) · [Q](#q) · [R](#r) · [S](#s) · [T](#t) · [U](#u) · [V](#v) · [W](#w)

### A

- [Affine](Affine.lean) — The real affine invariances used in the reduction
- [AllModels](AllModels.lean) — Classification with a fixed additive gap below twice the point count
- [Alternating](Alternating.lean) — Three products and a forbidden triangle
- [Alternatives](Alternatives.lean) — Four alternatives up to and including twice as many directions as points
- [Amplify](Amplify.lean) — Combining the two grid arguments for a positive proportion on an ellipse
- [Apex](Apex.lean) — The two tangents adjacent to the vertex 1
- [ApexCount](ApexCount.lean) — Exact direction count for the one-pole configurations
- [Approximation](Approximation.lean) — Model finite unit-circle configurations by roots of unity
- [Atom](Atom.lean) — A one-atom lemma for the small product argument

### B

- [Basic](Basic.lean) — Real directions in the plane
- [Boundary](Boundary.lean) — Matching the ordinary formulation "exactly one interior point"
- [Branches](Branches.lean) — The two branches of a hyperbola with its centre
- [Buckets](Buckets.lean) — Counting triples in small blocks
- [Burnside](Burnside.lean) — The counting identity for affine equivalence classes

### C

- [Centre](Centre.lean) — How a centre forces a quarter turn
- [Chain](Chain.lean) — Extracting an ordered convex chain from the hull
- [Chart](Chart.lean) — A Cartesian chart on the circle of directions
- [Circle](Circle.lean) — A structural dichotomy for few directions on a circle
- [CircleExceptions](CircleExceptions.lean) — Amplifying a positive fraction on a circle to all but boundedly many points
- [CircleGraph](CircleGraph.lean) — The complex rational graph in a real chart
- [Colours](Colours.lean) — The two-colour problem in an odd-order group
- [CompleteLifts](CompleteLifts.lean) — Realization and arbitrary deletions for general cyclic patterns
- [Concurrency](Concurrency.lean) — The conic from two parallel perspective triangles
- [Conic](Conic.lean) — Uniqueness of the unit circle through any five of its points
- [ConicPull](ConicPull.lean) — Returning a conic to the original coordinates
- [ConvexTriangle](ConvexTriangle.lean) — Elementary supporting triangles and restrictions of convex position
- [Coordinates](Coordinates.lean) — Explicit real affine maps and determinants in the plane
- [Core](Core.lean) — A positive proportion on a conic from a large set of hull vertices
- [Cosets](Cosets.lean) — Elementary finite coset calculus
- [Count](Count.lean) — No three collinear points and the exact directions of the model
- [Counterexample](Counterexample.lean) — The counterexample to the ellipse question
- [Cycles](Cycles.lean) — Counting invariant subsets of a permutation with equal cycle lengths
- [Cyclic](Cyclic.lean) — The general cyclic model for one interior point

### D

- [Deletions](Deletions.lean) — Exact direction counts after arbitrary deletions
- [Dense](Dense.lean) — Dense cosets give all directions with distinct endpoints
- [DivisorFormula](DivisorFormula.lean) — An integer-only formula for all affine class counts
- [DoubleFan](DoubleFan.lean) — Matching direction fans from two off-centre exceptional points

### E

- [EffectiveColours](EffectiveColours.lean) — Effective exclusion of the two-colour case
- [Ellipse](Ellipse.lean) — From a large ellipse to the exact model
- [Energy](Energy.lean) — Elementary second moments for restricted products
- [EvenFour](EvenFour.lean) — Realizing 2n−4 for every even n at least six
- [Exceptions](Exceptions.lean) — A common numerical bound for the first grid
- [Explicit](Explicit.lean) — Concrete bounds for the sufficient thresholds
- [Exterior](Exterior.lean) — Noncentral exceptions in the last four directions force central symmetry
- [ExtremalCounts](ExtremalCounts.lean) — Closed counts for the minimizers in the four residue classes

### F

- [Fan](Fan.lean) — Direction fans from points off the circle
- [FanBound](FanBound.lean) — A quantitative two-thirds bound off the centre
- [Fibres](Fibres.lean) — From a subgroup atom to a small set of phases
- [Filling](Filling.lean) — Restoring a missing vertex at a pair of opposite exceptions
- [FiniteImage](FiniteImage.lean) — Transport Wang's diagonal estimate to arbitrary points on the unit circle
- [FiniteOdd](FiniteOdd.lean) — Effective completeness in a finite group
- [Five](Five.lean) — The geometric reduction with only five directions saved
- [FourDensity](FourDensity.lean) — Alternating paths with one extra mixed product
- [FourGeometry](FourGeometry.lean) — Off-centre points at 2n−4
- [FourNecessary](FourNecessary.lean) — The centred obstruction at 2n−4
- [FourPhases](FourPhases.lean) — The only three- or four-phase possibilities
- [Fragment](Fragment.lean) — A two-element fragment in the absence of small subgroup expansion
- [Fresh](Fresh.lean) — Adding a point in new directions
- [FullOverlap](FullOverlap.lean) — Every noncentral exception costs almost twice the circle size

### G

- [GapFive](GapFive.lean) — Exact spectrum through 2n−5
- [GapSeven](GapSeven.lean) — Seven directions below twice the point count
- [GapSix](GapSix.lean) — Excluding the even value 2n−6
- [GeometricIff](GeometricIff.lean) — Both directions of the classification with no implicit admissibility test
- [GraphFamily](GraphFamily.lean) — Applying the grid bound to a family of algebraic relations
- [Grid](Grid.lean) — A grid bound for monotone graphs
- [GridCircle](GridCircle.lean) — A single off-centre point forces a regular polygon at a linear direction bound
- [GridCuts](GridCuts.lean) — Counting the grid strips crossing a common height
- [GridFans](GridFans.lean) — A bound for the intersection of two direction fans on a root layer
- [GridHyper](GridHyper.lean) — Two samples from a dilated hyperbolic fan, including poles on the axes
- [GridJoin](GridJoin.lean) — Joining two partitions by their lowest common heights
- [GridOpen](GridOpen.lean) — The common counting argument for parabolas and hyperbolas
- [GridOpposite](GridOpposite.lean) — Two off-centre points must be opposite once 3800 points occupy a root layer
- [GridPack](GridPack.lean) — Rectangular packing with a fixed number of graphs through a pair
- [GridPara](GridPara.lean) — Two samples from a translated parabolic fan
- [GridSplit](GridSplit.lean) — Splitting only those columns that contain a pole
- [GridTwice](GridTwice.lean) — Each excess sample gives two ordered pairs

### H

- [Hull](Hull.lean) — The convex hull, with an explicit neighbourhood of the centre
- [HullConcentrate](HullConcentrate.lean) — Two rounds of conic concentration
- [HullCycle](HullCycle.lean) — The projective order seen from any one vertex
- [HullEdges](HullEdges.lean) — Parallel edges of a strictly convex polygon point in opposite directions
- [HullEnergy](HullEnergy.lean) — A weighted common-neighbour inequality for consecutive triples
- [HullEstimate](HullEstimate.lean) — Polynomial bounds for the two counting inequalities
- [HullExtract](HullExtract.lean) — Starting the concentration argument in a convex subset
- [HullFive](HullFive.lean) — Five points in general position determine a unique conic
- [HullFull](HullFull.lean) — `narrow_full`, `full`, `alternatives_of_large_conic`
- [HullMatches](HullMatches.lean) — A matched conic passes through its three anchors
- [HullOrder](HullOrder.lean) — Cyclic order of convex vertices and direction ranks
- [HullQuarter](HullQuarter.lean) — A large conic at the extremal number of directions
- [HullRanks](HullRanks.lean) — One circuit of the direction ranks from a hull vertex
- [HullWindows](HullWindows.lean) — Weighted windows on the boundary of a convex polygon
- [HyperAtom](HyperAtom.lean) — A maximal subgroup of small expansion and its quotient
- [Hyperbola](Hyperbola.lean) — The first grid on a hyperbola
- [HyperSharp](HyperSharp.lean) — Excluding a noncentral exception to a large hyperbola

### I

- [Interiors](Interiors.lean) — Counting interior points
- [Intersections](Intersections.lean) — A common-neighbour count with explicit constants

### L

- [Lift](Lift.lean) — Lifting a finite set of phases to regular polygons
- [LookBound](LookBound.lean) — Counting incidences on the two planes of a table
- [LookBridge](LookBridge.lean) — The sublinear inverse theorem from explicit or uniform incidence estimates
- [LookConflict](LookConflict.lean) — An explicit contradiction for arbitrary linear direction bounds
- [LookConic](LookConic.lean) — Lines in the plane of records pull back to nonzero conics through the anchors
- [LookFraction](LookFraction.lean) — From a sublinear convex set to a conic through two thirds of the observers
- [LookHalf](LookHalf.lean) — At least half the points on a real conic can be chosen in convex position
- [LookLayers](LookLayers.lean) — Summing the weighted incidence bound over multiplicity intervals
- [LookRow](LookRow.lean) — Recovering planar point sets from successful readings
- [LookScale](LookScale.lean) — Parameters for the incidence bounds with a variable direction ratio
- [LookShape](LookShape.lean) — A triangle shape and the planar point determined by a triple of viewing slopes
- [LookTable](LookTable.lean) — Two simultaneous point–line incidence representations
- [LookThreshold](LookThreshold.lean) — Combining explicit bounds and uniform incidence estimates for the size of a convex subset
- [LookTrim](LookTrim.lean) — Remove records supported by rich lines and control all remaining matches
- [LooseClean](LooseClean.lean) — Removing observations collinear with two row vertices
- [LooseFactor](LooseFactor.lean) — A quadratic sharing three distinct zeros with a line
- [LoosePeel](LoosePeel.lean) — Extracting dense rows without a general position assumption
- [LooseRows](LooseRows.lean) — Protecting all three anchors against reducible curves

### M

- [Main](Main.lean) — One interior point: classification, minimum and direction spectrum
- [Match](Match.lean) — Translates of an overlap of two direction fans
- [Mixed](Mixed.lean) — A two-part obstruction for signed restricted products
- [MixedEquality](MixedEquality.lean) — Equality in the mixed positive product bound
- [MomentBound](MomentBound.lean) — Comparing upper and lower bounds on the same energy
- [Monotone](Monotone.lean) — Dense monotone samples from quadratic fractions

### N

- [NearTwo](NearTwo.lean) — A corrected 2n minus a constant theorem
- [NormalForm](NormalForm.lean) — Affine normal forms for conics through a general-position set

### O

- [OccupancyAngular](OccupancyAngular.lean) — The extreme rays seen from an exterior observer
- [OccupancyCensus](OccupancyCensus.lean) — Interior points in the convex hull of a marked subset
- [OccupancyCharge](OccupancyCharge.lean) — Weights for observer incidences and the lower bound
- [OccupancyFaces](OccupancyFaces.lean) — The two exposed faces force a loss of four units
- [OccupancyFacet](OccupancyFacet.lean) — Exact contributions on the two exposed faces
- [OccupancyFront](OccupancyFront.lean) — Occupancy in the sharp range
- [OccupancyFunctional](OccupancyFunctional.lean) — Functional form and the boundary set
- [OccupancyGap](OccupancyGap.lean) — Local restrictions on a six-vertex hull
- [OccupancyIdentity](OccupancyIdentity.lean) — An exact count of missing directions and interior points
- [OccupancyInside](OccupancyInside.lean) — Interior observers see both sides of every line
- [OccupancyLoss](OccupancyLoss.lean) — The shortfall per direction
- [OccupancyParity](OccupancyParity.lean) — An odd surplus forces missing directions at all but two boundary points
- [OccupancyProjection](OccupancyProjection.lean) — The cost in a fixed direction and an exposed endpoint
- [OccupancyResidue](OccupancyResidue.lean) — The parity-refined interior bound and congruences for six vertices
- [OccupancySeparation](OccupancySeparation.lean) — Strictly separating an exterior observer
- [OccupancyShadow](OccupancyShadow.lean) — Counting missing directions between the two exposed faces
- [OccupancySides](OccupancySides.lean) — At most two supporting lines from an observer
- [OddCosets](OddCosets.lean) — The larger colour misses a square
- [OffCentre](OffCentre.lean) — Excluding points off a structured circle, except the centre
- [OrbitFormula](OrbitFormula.lean) — The full orbit formula at the low end of the direction spectrum
- [OrderCore](OrderCore.lean) — Lower bounds on the two unbounded real conics
- [OrderedProducts](OrderedProducts.lean) — The sharp two-branch bound
- [Orthogonal](Orthogonal.lean) — Orthogonal rigidity of an affine map sending five circle points to the circle
- [OwnerFibres](OwnerFibres.lean) — Missing squares in a subgroup of small expansion

### P

- [PairedCharges](PairedCharges.lean) — A single unit of slack in the tangent bound
- [PairedFull](PairedFull.lean) — Opposite poles leave no holes
- [PairGrid](PairGrid.lean) — A two-sample grid estimate for a family of bounded multiplicity
- [PairRigidity](PairRigidity.lean) — Two samples determine at most two input and output rotations
- [Parabola](Parabola.lean) — The first grid on a parabola
- [ParaSharp](ParaSharp.lean) — Excluding a single exception to a large parabola
- [Partners](Partners.lean) — Every phase has a quarter-turn partner
- [Patterns](Patterns.lean) — Encoding close triples of slopes
- [PolarBound](PolarBound.lean) — At most sixteen non-diametral endpoints at a noncentral point
- [PolarConjugate](PolarConjugate.lean) — Transporting a pencil of chords by cyclotomic conjugation
- [PolarQuartic](PolarQuartic.lean) — Quadratic and quartic bounds for a pencil through a noncentral point
- [PolarSigns](PolarSigns.lean) — A sign decomposition for even order
- [ProductTriples](ProductTriples.lean) — Four labels and fifth roots
- [Progression](Progression.lean) — A one-point boundary gives an interval in a generating direction
- [Projection](Projection.lean) — A single odd group after squaring

### Q

- [QuarterArc](QuarterArc.lean) — Excluding perpendicular contacts
- [QuarterPairs](QuarterPairs.lean) — Quarter turns in small phase sets
- [Quartet](Quartet.lean) — Complete four-polygon constructions at equality

### R

- [Reduction](Reduction.lean) — The quotient phases choose one element per antipodal pair
- [ReflectedArc](ReflectedArc.lean) — Reflection of the full regular polygon
- [Restricted](Restricted.lean) — Restricted products and values missed by the off-diagonal
- [RichBundle](RichBundle.lean) — Controlling repetitions by a common trace rather than by an equation
- [RichEnergy](RichEnergy.lean) — The weighted direction energy from an unweighted input
- [RichEstimate](RichEstimate.lean) — An explicit interface for the unweighted incidence estimate
- [RichFraction](RichFraction.lean) — Transferring the numerical estimate to convex chains
- [RichHolder](RichHolder.lean) — Fifth-power interpolation for multiplicities
- [RichParams](RichParams.lean) — Simultaneous row, cut, and incidence parameters
- [RichPiece](RichPiece.lean) — A large irreducible piece of a quadratic trace
- [RichPower](RichPower.lean) — Converting one power inequality into the two numerical requirements
- [RichRange](RichRange.lean) — Picking a threshold between the incidence scale and the direction bound
- [RichRate](RichRate.lean) — Applying the trace estimate at one threshold
- [RichSummation](RichSummation.lean) — Summing two opposing bounds without a logarithm
- [RichUniform](RichUniform.lean) — A uniform power condition for the density parameter
- [Rigidity](Rigidity.lean) — Rational graphs determined by three samples
- [RobustHull](RobustHull.lean) — Stability of the central disk under arbitrary deletions
- [RootBound](RootBound.lean) — Eighteen root pairs on a nondegenerate fractional linear graph
- [RootDivisibility](RootDivisibility.lean) — A divisibility test for products of differences of roots of unity
- [RootFan](RootFan.lean) — Shared directions between any input layers and any output layers
- [RootIncidence](RootIncidence.lean) — Root endpoints and their chord involution
- [RootPencil](RootPencil.lean) — Elimination for a fractional linear graph on two root cosets
- [Roots](Roots.lean) — Regular polygons and their directions
- [RootSigns](RootSigns.lean) — Sign changes in the power maps on an even polygon
- [RootTransfer](RootTransfer.lean) — Linear transport of relations at roots of unity

### S

- [Saturated](Saturated.lean) — Equality in the overlap bound
- [Scherk](Scherk.lean) — A unique product and missing squares
- [SecondGrid](SecondGrid.lean) — Small axes for a second grid on unbounded conics
- [Sequence](Sequence.lean) — Ordered triples and observers on a convex chain
- [SevenQuarters](SevenQuarters.lean) — Classification up to and including seven quarters of the circle size
- [Shapes](Shapes.lean) — Counting actual affine equivalence classes
- [Sidon](Sidon.lean) — Elementary growth estimates for a Sidon two-atom
- [Signed](Signed.lean) — A signed product set below twice the size lives in a finite group
- [SignedInverse](SignedInverse.lean) — Inverse theorem for signed products below doubling two
- [SignTransfer](SignTransfer.lean) — Transferring the sign and all pair products to roots of unity
- [SmallAxis](SmallAxis.lean) — A small set of output shifts by the Plünnecke–Petridis inequality
- [SmallProduct](SmallProduct.lean) — From &#124;AA&#124; &lt; 5&#124;A&#124;/3 to one or two dense cosets
- [SmallShifts](SmallShifts.lean) — Effective control of diagonal products by a small translation
- [Spectrum](Spectrum.lean) — Arithmetic form and realization of the entire direction spectrum with a fixed gap
- [Stability](Stability.lean) — Exact value and stability when the exceptional point is the centre
- [Statement](Statement.lean) — Direct formulation without direction codes or geometric model predicates
- [STCross](STCross.lean) — Crossing pairs of consecutive incidences
- [STIncidence](STIncidence.lean) — A parameterized Szemerédi–Trotter inequality for real points and lines
- [STRich](STRich.lean) — The sum of degrees of rich lines
- [STSample](STSample.lean) — Exact integer weights for a random vertex sample
- [STSegment](STSegment.lean) — Line segments and proper crossings for the incidence bound
- [STWedge](STWedge.lean) — Charging adjacent segments to the first vertex inside their angle
- [SweepBands](SweepBands.lean) — Subdividing a band only when its accumulated variation pays for it
- [SweepBranch](SweepBranch.lean) — Ordering every pair of branches by finitely many signs
- [SweepCells](SweepCells.lean) — A cell uses at most five bands of mass
- [SweepChoice](SweepChoice.lean) — Selecting a branch which keeps half of a prescribed set of hits
- [SweepConic](SweepConic.lean) — Two height functions for a conic, including the linear case
- [SweepCrossings](SweepCrossings.lean) — From a bounded number of sign cuts to bounded variation
- [SweepFamily](SweepFamily.lean) — Indexing a weighted family of conic incidences
- [SweepFive](SweepFive.lean) — A weighted count using five distinct columns
- [SweepLight](SweepLight.lean) — Summing the costs of cells with bounded ties
- [SweepRadicals](SweepRadicals.lean) — Sign tests for a sum of two square roots
- [SweepRanks](SweepRanks.lean) — Sorting curves at a fixed column and tracking changes of order
- [SweepSigns](SweepSigns.lean) — Signs of polynomials between consecutive cuts
- [SweepTies](SweepTies.lean) — Heavy equal heights and the weighted incidence bound
- [SweepVariation](SweepVariation.lean) — Discrete variation and disjoint intervals of ranks
- [Symmetries](Symmetries.lean) — The affine symmetries of dense subconfigurations

### T

- [TangentChords](TangentChords.lean) — Two tangents and a secant at roots of unity
- [Tangents](Tangents.lean) — Charging shared directions to holes or tangencies
- [TenthAnchors](TenthAnchors.lean) — Determination by two triples with at most one common vertex
- [TenthColumns](TenthColumns.lean) — Balancing the columns of the sweep without real powers
- [TenthCopies](TenthCopies.lean) — Shared zeros in the reducible and irreducible cases
- [TenthEnergy](TenthEnergy.lean) — From the weighted sweep to the energy of all matching records
- [TenthEvents](TenthEvents.lean) — Pairs of a row and an incident line in the projected shape table
- [TenthFraction](TenthFraction.lean) — Two thirds of the observers from a convex set of order n^(7/10)
- [TenthMass](TenthMass.lean) — Weight and overlap bounds for the sweep
- [TenthParams](TenthParams.lean) — Simultaneous choice of all integer parameters for the sweep
- [TenthPull](TenthPull.lean) — Records indexed by a projected line and a triangle
- [TenthRatio](TenthRatio.lean) — Converting the ten-power hypothesis to the hull classification threshold
- [TenthRecord](TenthRecord.lean) — The pullback of an observation line determines the line in each row
- [TenthRow](TenthRow.lean) — Controlling one row before the projection to conics
- [TenthScale](TenthScale.lean) — Integer scales for the exponent seven tenths
- [TenthSupport](TenthSupport.lean) — Charging repeated occurrences of one conic to pairs of rows
- [TenthWeight](TenthWeight.lean) — The five-thirds moment of line multiplicities
- [Thin](Thin.lean) — Only the square of one thin coset can fail to fill
- [ThirdCross](ThirdCross.lean) — Cross directions and point sets in convex position
- [Transversal](Transversal.lean) — A small signed product set in the reduced group is a transversal
- [Twin](Twin.lean) — The regular polygon with two opposite tangent intersections
- [TwoAtom](TwoAtom.lean) — Two-atoms for a finite ambient subgroup
- [TwoExceptions](TwoExceptions.lean) — There are at most two off-centre exceptions to a large circle
- [TwoRecurrences](TwoRecurrences.lean) — Restricted products via two moment recurrences

### U

- [Unbounded](Unbounded.lean) — Ruling out the unbounded conics, uniformly in the affine map
- [UnitGroup](UnitGroup.lean) — Passing between the circle and a commutative group
- [Upper](Upper.lean) — Realizing 3h directions at every size from h + 2 to 2h + 1

### V

- [Vandermonde](Vandermonde.lean) — Vanishing of weighted power sums
- [ViewBridge](ViewBridge.lean) — The combined threshold for the inverse and spectrum theorems
- [ViewBudget](ViewBudget.lean) — Fourth-power incidence estimates
- [ViewConic](ViewConic.lean) — Common records force a conic through an anchor even for different observer sets
- [ViewCut](ViewCut.lean) — Crossing a line from a convex polygon, with an unrestricted observer
- [ViewEnergy](ViewEnergy.lean) — Bounding the number of retained incidences with a variable observer set at each row
- [ViewMajority](ViewMajority.lean) — At most one conic can capture more than half the anchors by over two
- [ViewPeel](ViewPeel.lean) — Removing large conics while keeping the observations outside their anchor sets
- [ViewRow](ViewRow.lean) — Ordered triples in a common slope bin for arbitrary observers
- [ViewThreshold](ViewThreshold.lean) — A convex subset of order n^(3/4) forces almost all points onto a conic
- [VisibleArc](VisibleArc.lean) — Points between two contacts

### W

- [Winding](Winding.lean) — Arcs in a winding order
- [Window](Window.lean) — Inverse theorem at the seven-quarters threshold

<!-- Generated by scripts/proof_index.py -->
