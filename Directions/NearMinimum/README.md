# Rigidity near the minimum

[Proof guide](../README.md) · [Paper guide](../../paper/README.md) · [All modules](../../MODULES.md)

For an excess of $k$ directions, this earlier bound assumes $10^{84}(k+10)^7\le n^4$.

**Entry point** · [Jamison.lean](../Jamison.lean)

## Supporting modules (420)

Descriptions use the source headings where available. Otherwise the list shows the first few declaration names.

[A](#a) · [B](#b) · [C](#c) · [D](#d) · [E](#e) · [F](#f) · [G](#g) · [H](#h) · [J](#j) · [L](#l) · [M](#m) · [O](#o) · [P](#p) · [R](#r) · [S](#s) · [T](#t) · [V](#v) · [W](#w)

### A

- [ActualFold](ActualFold.lean) — Recovering an actual colouring of the punctured root group
- [ApexAxis](ApexAxis.lean) — Recovering the pole and its axis
- [ApexRigid](ApexRigid.lean) — Affine recognition of the two examples with a pole
- [ArcSwitch](ArcSwitch.lean) — Switches on a half-circle of exponents
- [AxialHole](AxialHole.lean) — One missing vertex on the axis of the tangents
- [AxisNormal](AxisNormal.lean) — A saturated polygon with an odd number of interior points

### B

- [BoundaryClosed](BoundaryClosed.lean) — Closed class counts for every parity
- [BoundaryFormula](BoundaryFormula.lean) — Closed formulas for the finite boundary counts
- [BoundaryList](BoundaryList.lean) — Finite boundary cases for arbitrary positive hull density

### C

- [CapHigh](CapHigh.lean) — High direction counts at any prescribed small interior count
- [CapRank](CapRank.lean) — A tangent intersection cutting off exactly k prescribed-by-count vertices
- [Caps](Caps.lean) — A cap cut by a tangent intersection persists under perturbation
- [CapTangent](CapTangent.lean) — One common direction on a moving tangent
- [CentralRowsAttain](CentralRowsAttain.lean) — Exactly Dn distinct rows with Dn distinct records
- [CentralRowsCapacity](CentralRowsCapacity.lean) — The upper capacity of a linear number of records
- [CentralRowsClasses](CentralRowsClasses.lean) — Row classes on a single standard conic
- [CentralRowsClosed](CentralRowsClosed.lean) — Closing the last exceptional orbit
- [CentralRowsCommon](CentralRowsCommon.lean) — First coordinates not obtained from one common vertex
- [CentralRowsCost](CentralRowsCost.lean) — An extra central point cannot fit at the limiting integer budget
- [CentralRowsMixed](CentralRowsMixed.lean) — A mixed row contributes new labels except at a bounded number of points
- [CentralRowsModel](CentralRowsModel.lean) — Parameters on a centered conic and the missing antipode
- [CentralRowsPack](CentralRowsPack.lean) — Selecting a nearly exhaustive family of rows through one first vertex
- [CentralRowsRadial](CentralRowsRadial.lean) — Directions through the center as products of antipodes
- [CentralRowsRotate](CentralRowsRotate.lean) — Full orbits of ordered triangles on a regular polygon
- [CentralRowsShape](CentralRowsShape.lean) — A row label from ratios of successive directions
- [CentralRowsShift](CentralRowsShift.lean) — The set lost by one multiplicative shift
- [CentralRowsSize](CentralRowsSize.lean) — Bounding the total number of classes and rows
- [CentralRowsSparse](CentralRowsSparse.lean) — Counting labels of rows not using the center
- [CentralRowsTwice](CentralRowsTwice.lean) — Two successive shifts would produce a forbidden antipode
- [CircleRange](CircleRange.lean) — All chord counts from a to a choose two on a circle
- [ClassSpectrum](ClassSpectrum.lean) — Cardinality of every fibre of the direction count
- [CompleteObs](CompleteObs.lean) — Exact maximum number of exceptions from a linear budget of observed triples
- [CompleteObsAdjoin](CompleteObsAdjoin.lean) — Adding a generic opposite pair costs precisely one column
- [CompleteObsAll](CompleteObsAll.lean) — Realizing the sharp exceptional count for every sufficiently large order
- [CompleteObsAnchor](CompleteObsAnchor.lean) — The anchor set sees few directions and controls the number of lost rows
- [CompleteObsCode](CompleteObsCode.lean) — Coding complete observation lists by triples of complex numbers
- [CompleteObsColumn](CompleteObsColumn.lean) — Records as seen from one exceptional point
- [CompleteObsDensity](CompleteObsDensity.lean) — Attainment at every fixed rational density strictly between zero and one
- [CompleteObsExceptions](CompleteObsExceptions.lean) — From a positive fraction of complete rows to a sharp exceptional set
- [CompleteObsIntersections](CompleteObsIntersections.lean) — Few overlapping directions from observers outside the supporting conic
- [CompleteObsInverse](CompleteObsInverse.lean) — A rational row-density bound with arbitrary fixed slack
- [CompleteObsLoss](CompleteObsLoss.lean) — Transferring one-direction intersection bounds to full observer columns
- [CompleteObsModel](CompleteObsModel.lean) — Exact counts for every admissible even number of rows
- [CompleteObsOdd](CompleteObsOdd.lean) — Deleting a vertex without losing a single recorded triple
- [CompleteObsOrbit](CompleteObsOrbit.lean) — A single rotation orbit of ordered triangles
- [CompleteObsOrbits](CompleteObsOrbits.lean) — Sharp integer rounding for the number of exceptional orbits
- [CompleteObsPalette](CompleteObsPalette.lean) — Linear bound for all directions determined by the supporting conic
- [CompleteObsPoint](CompleteObsPoint.lean) — Each vertex occurs only a bounded number of times
- [CompleteObsProducts](CompleteObsProducts.lean) — Every product is produced once at the level of distinct records
- [CompleteObsSelect](CompleteObsSelect.lean) — Selecting an arbitrary even number of rotation parameters
- [CompleteObsStage](CompleteObsStage.lean) — A rich conic and many complete rows in standard coordinates
- [CompleteObsTransport](CompleteObsTransport.lean) — Affine invariance and injectivity at each observer
- [CompleteObsUnion](CompleteObsUnion.lean) — Counting the union of columns and one internal row
- [Concentration](Concentration.lean) — Inverse theorems for arbitrary ordered triangles
- [ConvexSpectrum](ConvexSpectrum.lean) — The zero-interior case and the elementary direction lower bound
- [CountAll](CountAll.lean) — Counting the affine equivalence classes for all m ≤ 2n−4

### D

- [DenseBoundary](DenseBoundary.lean) — Prescribing a positive density of convex hull vertices
- [DenseRows](DenseRows.lean) — Exact deletion counts from dense complete triangle observations
- [DilationBalance](DilationBalance.lean) — A fifth-power inequality for the energy of normalized differences
- [DilationCenter](DilationCenter.lean) — Six points formed by three pairs with a common midpoint
- [DilationCodegree](DilationCodegree.lean) — Two neighbours with different scales leave at most two choices
- [DilationCount](DilationCount.lean) — Finite collision counts for maps and fibres
- [DilationEnergy](DilationEnergy.lean) — Normalized displacement expansion from additive energy
- [DilationGraph](DilationGraph.lean) — A two-colour codegree estimate inside fibres of a product
- [DilationLayer](DilationLayer.lean) — The contribution of the frequently used scale factors
- [DilationLight](DilationLight.lean) — A fourth-power estimate for the less frequent scales
- [DilationMap](DilationMap.lean) — Relative homotheties and a bound on the second moment of the number of matches
- [DilationMidpoint](DilationMidpoint.lean) — Bounded additive energy from the absence of conic six-sets
- [DilationMoment](DilationMoment.lean) — Counting transformation matches by two preimages and the first image
- [DilationRelative](DilationRelative.lean) — Fixing a product of scale factors in the relative homothety energy
- [DilationSidon](DilationSidon.lean) — Normalized displacements without a conic six-set
- [DilationSplit](DilationSplit.lean) — Grouping coincidences according to any labelling
- [DuoProducts](DuoProducts.lean) — From cross directions to a product set

### E

- [EvenFourCount](EvenFourCount.lean) — Counting all affine classes at the even boundary
- [EvenFourModel](EvenFourModel.lean) — The three families at the even boundary
- [EvenOddClasses](EvenOddClasses.lean) — Even size and an odd number of interior points
- [ExtraRowsArrange](ExtraRowsArrange.lean) — Choosing several rotation classes while avoiding a specified root
- [ExtraRowsBasis](ExtraRowsBasis.lean) — One more large row than the integer part of the density
- [ExtraRowsBudget](ExtraRowsBudget.lean) — Dense complete rows and the column budget
- [ExtraRowsCap](ExtraRowsCap.lean) — A density-dependent bound valid even above one row per point
- [ExtraRowsCharge](ExtraRowsCharge.lean) — Each external column meets any row in a small set
- [ExtraRowsChoose](ExtraRowsChoose.lean) — A usable coordinate in every ordered triangle
- [ExtraRowsDense](ExtraRowsDense.lean) — Pulling the improved density bound back from the standard conic
- [ExtraRowsEmbed](ExtraRowsEmbed.lean) — Realizing the rows after optionally omitting a vertex
- [ExtraRowsMixed](ExtraRowsMixed.lean) — An external row and an internal row have very few matching observers on the conic
- [ExtraRowsPaint](ExtraRowsPaint.lean) — Covering the records by one palette per rotation and half the outer pairs
- [ExtraRowsParallel](ExtraRowsParallel.lean) — No side-direction class occupies a positive fraction
- [ExtraRowsPile](ExtraRowsPile.lean) — Pigeonholing many rows with a common first vertex
- [ExtraRowsPrice](ExtraRowsPrice.lean) — Rounding the price of the exceptional columns
- [ExtraRowsRound](ExtraRowsRound.lean) — Rounding an even number of rows once across the rotation classes
- [ExtraRowsSeed](ExtraRowsSeed.lean) — Selecting disjoint pairs of oriented rows
- [ExtraRowsStack](ExtraRowsStack.lean) — A lower bound on records from multiple rows and multiple columns

### F

- [FamilyCard](FamilyCard.lean) — Affine classes of families with one or more moving points
- [FarTangent](FarTangent.lean) — A point far out on the tangent at 1
- [FiveTriangles](FiveTriangles.lean) — A sharp five-row theorem with a small explicit point threshold
- [FixedClassCount](FixedClassCount.lean) — Cardinalities for every positive prescribed number of interior points
- [FixedSpectrum](FixedSpectrum.lean) — Direction spectra at each prescribed number of interior points
- [FreePoles](FreePoles.lean) — Freely moving opposite poles
- [FullSpectrum](FullSpectrum.lean) — The full spectrum with one interior point

### G

- [GapFour](GapFour.lean) — Exact arithmetic criterion for 2n−4 and the whole range below it
- [GapRowsAdmissible](GapRowsAdmissible.lean) — An admissible start has three distinct parameters
- [GapRowsAllowance](GapRowsAllowance.lean) — Number of starts left after charging the other classes
- [GapRowsCommon](GapRowsCommon.lean) — How many equal-size squares can miss the same products?
- [GapRowsExpand](GapRowsExpand.lean) — Doubling anchors when the polygon is even
- [GapRowsJoin](GapRowsJoin.lean) — Joining a short orbit to whole rotation classes
- [GapRowsLower](GapRowsLower.lean) — Sharpness in all three final budgets
- [GapRowsOrdinary](GapRowsOrdinary.lean) — The small class on a complete polygon
- [GapRowsPrime](GapRowsPrime.lean) — A nontrivial period of a set of prime size
- [GapRowsPuncture](GapRowsPuncture.lean) — Six starts on the punctured polygon
- [GapRowsRebase](GapRowsRebase.lean) — Recenter a large coset without leaving the parameter group
- [GapRowsSingle](GapRowsSingle.lean) — Common omissions with one missing point
- [GapRowsSquares](GapRowsSquares.lean) — Parity and the multiplicity of a square in a finite subgroup
- [GapRowsStencil](GapRowsStencil.lean) — Row validity and the missing products in a parameter group
- [GapRowsThree](GapRowsThree.lean) — Three overlapping stencils from one polygon direction
- [GapRowsTotal](GapRowsTotal.lean) — Budget for the sole short class
- [GapRowsTwo](GapRowsTwo.lean) — Two missing points cannot support five starts
- [GapRowsUpper](GapRowsUpper.lean) — The three exceptional budgets at the top of a step

### H

- [HalfExceptions](HalfExceptions.lean) — The three exceptional lines for 2n−4 and the fourth for 2n−6
- [HalfSpectrum](HalfSpectrum.lean) — Complete spectrum and class counts up to nearly half interior points
- [HiddenNormals](HiddenNormals.lean) — Supporting lines lost to an exterior pole
- [HighEndpoint](HighEndpoint.lean) — All large direction counts with up to (n−2)/2 interior points
- [HullRigidity](HullRigidity.lean) — An explicit conic rigidity criterion independent of hull size
- [HullSeven](HullSeven.lean) — The closed seven-quarters range with sixteen thousand points
- [HullSpectrum](HullSpectrum.lean) — Quantitative low spectrum and class counts

### J

- [JointChoice](JointChoice.lean) — Maximizing the number of complete observations through a given row
- [JointDichotomy](JointDichotomy.lean) — Joint conic concentration or a high additive energy
- [JointLinear](JointLinear.lean) — A complete conic subconfiguration from linearly many records
- [JointMoment](JointMoment.lean) — A second moment converts individual row maxima to one common conic
- [JointOutside](JointOutside.lean) — Bounding cross-class collisions by row maxima
- [JointSharp](JointSharp.lean) — Sharp conic stability from arbitrary distinct triangles

### L

- [LevelRowsBuild](LevelRowsBuild.lean) — Realizing a table of rotations on the given point set
- [LevelRowsClass](LevelRowsClass.lean) — Exact restricted products for a saturated triangle shape
- [LevelRowsEquiv](LevelRowsEquiv.lean) — All point sets and exact record counts on a constant interval
- [LevelRowsFilled](LevelRowsFilled.lean) — A full class gives every parameter as a starting point
- [LevelRowsLabels](LevelRowsLabels.lean) — Counting labels at the left endpoint of a constant interval
- [LevelRowsWeights](LevelRowsWeights.lean) — A cost attached to each available ordered pair of rotations
- [Linear](Linear.lean) — Sharp conic concentration under a linear upper bound on directions
- [LinearAdjoin](LinearAdjoin.lean) — Adding an antipodal pair with a prescribed number of new slopes
- [LinearChords](LinearChords.lean) — How many directions from an external point are chord directions?
- [LinearCircle](LinearCircle.lean) — Two observers of an arbitrary subset of the unit circle
- [LinearGrid](LinearGrid.lean) — The two packing estimates with a variable direction ratio
- [LinearHyperEq](LinearHyperEq.lean) — A resultant for common hyperbolic directions
- [LinearLocus](LinearLocus.lean) — Extracting a conic with at most 2(D−1) exceptions
- [LinearModel](LinearModel.lean) — A regular even polygon and arbitrarily many interior pairs
- [LinearOpen](LinearOpen.lean) — Chord grids on the two unbounded standard conics
- [LinearPairs](LinearPairs.lean) — Packing the common directions seen from two points
- [LinearParaEq](LinearParaEq.lean) — The additive resultant for common parabolic directions
- [LinearPrincipal](LinearPrincipal.lean) — The shape of all exceptions without general position
- [LinearSharp](LinearSharp.lean) — Sharpness and uniqueness of the main conic
- [LinearUnbounded](LinearUnbounded.lean) — Double fan intersections on parabolas and hyperbolas
- [LinearUnion](LinearUnion.lean) — Counting fans with collisions and pairing opposite points
- [LowCounts](LowCounts.lean) — Exact affine class counts through 2n−5
- [LowRowsArc](LowRowsArc.lean) — Sending a finite part of either real parameter group into the circle
- [LowRowsAttain](LowRowsAttain.lean) — Six and two starts at minimum cost
- [LowRowsBuild](LowRowsBuild.lean) — Turning a palette of allowed products into an example
- [LowRowsCompare](LowRowsCompare.lean) — Comparing a quartic against four distinct roots
- [LowRowsCube](LowRowsCube.lean) — The trace identity cannot hold through two successive cubings
- [LowRowsEmbed](LowRowsEmbed.lean) — A unit-valued chord parametrization for every real conic in the problem
- [LowRowsEnlarge](LowRowsEnlarge.lean) — Completing a six-point configuration with part of an outer orbit
- [LowRowsExact](LowRowsExact.lean) — No spare value outside the three-divisible case
- [LowRowsHalves](LowRowsHalves.lean) — Two translates of the same three-element set
- [LowRowsImpossible](LowRowsImpossible.lean) — Exclusion of four starts at odd size
- [LowRowsMissing](LowRowsMissing.lean) — A single missing record in each row
- [LowRowsModel](LowRowsModel.lean) — One profile on a conic in unit coordinates
- [LowRowsMoment](LowRowsMoment.lean) — Missing values and their power sums
- [LowRowsNewton](LowRowsNewton.lean) — The third elementary symmetric function on short sets
- [LowRowsNonzero](LowRowsNonzero.lean) — The vertex sum cannot vanish at the exceptional residue
- [LowRowsOdd](LowRowsOdd.lean) — Three rows on a punctured even polygon
- [LowRowsOutput](LowRowsOutput.lean) — Extracting the occupied and excluded parameters of a single shape
- [LowRowsParity](LowRowsParity.lean) — Four starts would force a common power of order prime to three
- [LowRowsPartners](LowRowsPartners.lean) — Opposites and equal products of pairs on the circle
- [LowRowsPower](LowRowsPower.lean) — Separation under cubing and quadratic vanishing
- [LowRowsQuartic](LowRowsQuartic.lean) — A quartic from the square of the missing value
- [LowRowsRelations](LowRowsRelations.lean) — Two quartic comparisons for any power of the starts
- [LowRowsSix](LowRowsSix.lean) — A degree six bound on the number of rows
- [LowRowsSmall](LowRowsSmall.lean) — Three and four starts at cost two below the point count
- [LowRowsTrace](LowRowsTrace.lean) — Consequences of four distinct starts with nonzero sum
- [LowRowsUpper](LowRowsUpper.lean) — Upper bounds on the lowest four budgets
- [LowRowsValues](LowRowsValues.lean) — Sharp upper bounds at the three low budgets

### M

- [ManyInterior](ManyInterior.lean) — The full high interval with as few as six hull vertices
- [ManyQuarter](ManyQuarter.lean) — Orthogonal contacts force many interior points
- [MovingFan](MovingFan.lean) — Exactly one old direction along a tangent
- [MovingPoint](MovingPoint.lean) — A moving point gives continuum many affine classes
- [MovingTangent](MovingTangent.lean) — An open segment on a tangent for every regular polygon of order ≥ 4
- [MovingTriangle](MovingTriangle.lean) — A continuum of configurations with 2n−3 directions
- [MultiFixed](MultiFixed.lean) — The exact minimum with any fixed positive number of interior points
- [MultiStatement](MultiStatement.lean) — Multiple interior points and at most 2n−5 directions
- [MultiUpper](MultiUpper.lean) — Three small direction counts at prescribed interior size

### O

- [ObservationBill](ObservationBill.lean) — Comparing the two sources of repeated observations
- [ObservationBlocks](ObservationBlocks.lean) — Many rows using few directions give a small set of records
- [ObservationChart](ObservationChart.lean) — Recovering direction records from a chart
- [ObservationClass](ObservationClass.lean) — Applying the normalized difference bound inside one class of triangles
- [ObservationExpansion](ObservationExpansion.lean) — Expansion without restrictions on the shapes or intersections of distinct triangles
- [ObservationPair](ObservationPair.lean) — Two different side triples constrain all the matching observers to a conic
- [ObservationRatio](ObservationRatio.lean) — Equal base directions and two matching rays fix a normalized displacement
- [Observations](Observations.lean) — Direction records with arbitrary signed homotheties and overlaps
- [ObservationSample](ObservationSample.lean) — Arbitrary observation lists with no repeated ordered triangle
- [ObservationScale](ObservationScale.lean) — Compressing dense data with an average line intersection bound
- [ObservationSides](ObservationSides.lean) — Classifying arbitrary ordered triangles by their three side directions
- [ObservationStabbing](ObservationStabbing.lean) — A superlinear direction bound without any shape hypothesis
- [ObservationSum](ObservationSum.lean) — Adding the fifth-power bounds over all direction classes
- [ObservationThreshold](ObservationThreshold.lean) — The energy alternative for a linear number of triangles
- [ObservationWindow](ObservationWindow.lean) — Short observations for arbitrary lists of triangles
- [OddFour](OddFour.lean) — Classification at 2n−4 when n is odd
- [OddFourCount](OddFourCount.lean) — Number of affine classes at the odd boundary
- [OddInterior](OddInterior.lean) — Odd interior count forces a single pole at even size
- [OddMultiCount](OddMultiCount.lean) — Odd total size with at least two interior points at 2n−4 directions
- [OddMultiple](OddMultiple.lean) — Odd configurations at the boundary 2n-4
- [OddReduction](OddReduction.lean) — Boundary reduction without a small interior assumption
- [OddRim](OddRim.lean) — An odd rim with two missing directions
- [OffFour](OffFour.lean) — Exactly two noncentred classes for even n at 2n−4
- [OpenConics](OpenConics.lean) — Hull sizes for the unbounded conics
- [OuterHalf](OuterHalf.lean) — Simplifying all low counts on and beyond the two final rows
- [OverChord](OverChord.lean) — A distant point over a longest chord

### P

- [PaintActions](PaintActions.lean) — Elementary actions on the pentagon colourings
- [PaintInverse](PaintInverse.lean) — The four forbidden products determine the pentagon colours
- [PaintParameters](PaintParameters.lean) — Independent colour choices in the upper half-plane
- [PaintRigid](PaintRigid.lean) — No hidden rotation of a painted polygon
- [PairedCut](PairedCut.lean) — Removing a prescribed number of opposite pairs
- [PairedFans](PairedFans.lean) — Directions of a punctured polygon with opposite poles
- [PairedRange](PairedRange.lean) — A double-pole construction from two directions below twice the size to three times the size
- [Pentagon](Pentagon.lean) — Choosing signs over the punctured n-gon
- [PentagonModel](PentagonModel.lean) — A free choice on each inverse pair of noncentral pentagons
- [PhaseBurnside](PhaseBurnside.lean) — Deletion orbits of an arbitrary template
- [PhaseClasses](PhaseClasses.lean) — All classes at a prescribed polygon order
- [PhaseCycles](PhaseCycles.lean) — The cycle lengths on a full template
- [PhaseHoles](PhaseHoles.lean) — Missing products and rotational symmetries
- [PhaseMobius](PhaseMobius.lean) — Möbius inversion for antipodal patterns
- [PhaseMotions](PhaseMotions.lean) — The full symmetry group of a template
- [PhaseOrders](PhaseOrders.lean) — Partitioning the marked transversals by their periods
- [PhasePairs](PhasePairs.lean) — All transversals with a prescribed missing product
- [PhaseQuotient](PhaseQuotient.lean) — Removing the full rotation group
- [PhaseRecover](PhaseRecover.lean) — Recovering the full rotational order from any allowed deletion
- [PhaseRigid](PhaseRigid.lean) — An equivalence after deletion extends to the full rims
- [PhaseTemplates](PhaseTemplates.lean) — A canonical orientation for the full rim
- [PolarReduction](PolarReduction.lean) — One or two poles for sets with more than one interior point
- [PoleDelete](PoleDelete.lean) — Removing a single vertex from a tangent construction
- [PoleIso](PoleIso.lean) — Affine rigidity for configurations with at most two exceptional points
- [ProgressionCommon](ProgressionCommon.lean) — Common neighbors force frequently represented differences
- [ProgressionEnergy](ProgressionEnergy.lean) — Uniform decay of additive energy for planar sets in general position
- [ProgressionGraph](ProgressionGraph.lean) — Three-layer graph for a small difference set
- [ProgressionNeighborhood](ProgressionNeighborhood.lean) — A dense set whose differences mostly lie in a small set
- [ProgressionPopular](ProgressionPopular.lean) — From large additive energy to a dense graph of popular sums
- [ProgressionPrune](ProgressionPrune.lean) — Recovering a large set with a genuinely small difference set
- [ProgressionRemoval](ProgressionRemoval.lean) — A uniform bound for a general-position set with small doubling
- [ProtectedArcs](ProtectedArcs.lean) — Removing points while keeping the four tangent contacts

### R

- [RateRowsBasis](RateRowsBasis.lean) — A small set representing every residue by distinct summands
- [RateRowsEnds](RateRowsEnds.lean) — Distinct end products of a short interval in an odd cyclic group
- [RateRowsException](RateRowsException.lean) — The exceptional count two n minus six
- [RateRowsFixed](RateRowsFixed.lean) — Recognizing a regular polygon by the cost of a full table
- [RateRowsFourth](RateRowsFourth.lean) — The fourfold case costs at least two per diagonal product
- [RateRowsGeometric](RateRowsGeometric.lean) — From the group costs back to the original line directions
- [RateRowsHole](RateRowsHole.lean) — Exactly two absent first directions from a fourfold class
- [RateRowsPeriod](RateRowsPeriod.lean) — Period size and the number of usable ordered rotation pairs
- [RateRowsPool](RateRowsPool.lean) — Choosing only directions from a prescribed subgroup
- [RateRowsPower](RateRowsPower.lean) — Contracting every rotation orbit to a single point
- [RateRowsPrice](RateRowsPrice.lean) — An explicit interval in which all classes cost exactly the ordinary direction count
- [RateRowsRead](RateRowsRead.lean) — Observations above an off-diagonal product of the quotient
- [RateRowsRegular](RateRowsRegular.lean) — Realizing every admissible ordinary count
- [RateRowsRoots](RateRowsRoots.lean) — Choosing an arbitrary collection of full rotation orbits
- [RateRowsSkew](RateRowsSkew.lean) — A half polygon with a single omitted diagonal
- [RateRowsSpectrum](RateRowsSpectrum.lean) — Arithmetic spectrum of exact record counts on the constant interval
- [RateRowsSquare](RateRowsSquare.lean) — A missing product confines each rotation to a square coset
- [RateRowsTest](RateRowsTest.lean) — The exact record count from the size of the rotation group
- [RateRowsThird](RateRowsThird.lean) — Equilateral rows give exactly three copies of a restricted product
- [RateRowsTwelve](RateRowsTwelve.lean) — The deficit twelve really occurs for a saturated shape
- [RateRowsUnique](RateRowsUnique.lean) — A missed lift over a square in a fourfold quotient has a unique preimage pair
- [RateRowsWang](RateRowsWang.lean) — One-sided removal in Wang's unique diagonal bound
- [RecoverAngle](RecoverAngle.lean) — Restoring the contact angle with one spare direction
- [RestoreFull](RestoreFull.lean) — One restored vertex is enough in the presence of opposite poles
- [RichLimit](RichLimit.lean) — Passing from discrete exponents to any rational above 31/46
- [RichOrdinary](RichOrdinary.lean) — Distinct conic and line traces satisfy the four-intersection condition
- [RichPaper](RichPaper.lean) — A real incidence bound as the only analytic hypothesis
- [RichProfile](RichProfile.lean) — The family of exponents approaching 31/46
- [RidgeRowsCircle](RidgeRowsCircle.lean) — Excluding the open real conics and recovering the polygon
- [RidgeRowsCover](RidgeRowsCover.lean) — Recovering a product set from the valid entries
- [RidgeRowsCyclic](RidgeRowsCyclic.lean) — From group symmetries to Euclidean rotations
- [RidgeRowsDefect](RidgeRowsDefect.lean) — At most one class can lose records
- [RidgeRowsOne](RidgeRowsOne.lean) — One row below n the conic conclusion fails at budget two
- [RidgeRowsPeriods](RidgeRowsPeriods.lean) — Constant translates and the symmetry group of the point parameters
- [RidgeRowsPolygon](RidgeRowsPolygon.lean) — The normalized set and its row descriptions
- [RidgeRowsReal](RidgeRowsReal.lean) — Real additive and multiplicative parameters have at most two periods
- [RidgeRowsRealize](RidgeRowsRealize.lean) — The first-coordinate product set for a single row class
- [RidgeRowsRecover](RidgeRowsRecover.lean) — A two-way count fills every missing product
- [RidgeRowsRepresent](RidgeRowsRepresent.lean) — Representatives and common rotations of all three vertices
- [RidgeRowsSurplus](RidgeRowsSurplus.lean) — Nineteen extra rows recover the palette of every class
- [RidgeRowsSymmetric](RidgeRowsSymmetric.lean) — A geometric description of all near-capacity rows
- [RidgeRowsWide](RidgeRowsWide.lean) — Many exact periods force one orbit
- [RidgeRowsWindow](RidgeRowsWindow.lean) — Three forbidden entries in each row and each column
- [RimAngle](RimAngle.lean) — Which winding sequences contain the centre?
- [RimCore](RimCore.lean) — The distinguished coset
- [RimDivisors](RimDivisors.lean) — A divisor sum for the centred classes
- [RimFamily](RimFamily.lean) — Counting the family for a fixed oriented ratio
- [RimInterior](RimInterior.lean) — The centre and the exceptional winding
- [RimMirror](RimMirror.lean) — The remaining reflection
- [RimNormalize](RimNormalize.lean) — Orienting the two missing products
- [RimParameters](RimParameters.lean) — Independent sign choices
- [RimRigid](RimRigid.lean) — Rigidity of the oriented ratio
- [RimSigns](RimSigns.lean) — Solving the two sign constraints
- [RootKneser](RootKneser.lean) — Kneser periods for a large subset of a circle

### S

- [SecantClasses](SecantClasses.lean) — Two numbers determine an endpoint choice up to reflection
- [SecantCount](SecantCount.lean) — Counting all secant pairs of a two-tangent pole
- [SecantDirections](SecantDirections.lean) — Attaining the equality bound for all balanced deletions
- [SecantEnds](SecantEnds.lean) — Orienting the secants of a regular polygon from an external point
- [SecantIndex](SecantIndex.lean) — A table of at most 24 arithmetic tests for the single-pole classes
- [SecantIso](SecantIso.lean) — Rigidity of the balanced single-pole model
- [SecantModel](SecantModel.lean) — Complete single-pole models
- [SecantPick](SecantPick.lean) — Choosing the missing endpoint of every secant
- [SecantTypes](SecantTypes.lean) — Diameters and non-diametral secants
- [SharpRowsCircle](SharpRowsCircle.lean) — Normalizing the entire extremal set
- [SharpRowsCoset](SharpRowsCoset.lean) — Recovering the ambient subgroup of an extremal configuration
- [SharpRowsCross](SharpRowsCross.lean) — An obstruction from three distinct omitted hole images
- [SharpRowsForced](SharpRowsForced.lean) — Every maximizing set has the same number of missing vertices
- [SharpRowsModel](SharpRowsModel.lean) — A single affine type at each of the last three budgets
- [SharpRowsOne](SharpRowsOne.lean) — A single puncture and the period of the small class
- [SharpRowsTwo](SharpRowsTwo.lean) — Products of the five missing elements
- [ShortRowsBoundary](ShortRowsBoundary.lean) — Exterior points at the boundary require both counts to be even
- [ShortRowsCharge](ShortRowsCharge.lean) — An exterior observer leaves at most two rows uncharged
- [ShortRowsComplete](ShortRowsComplete.lean) — Classification with an additive allowance in the record count
- [ShortRowsCounter](ShortRowsCounter.lean) — A general-position obstruction with four rows at budget n
- [ShortRowsExact](ShortRowsExact.lean) — If the exterior point bound is attained the rows come in pairs
- [ShortRowsHost](ShortRowsHost.lean) — One common conic covers the vertices of every row
- [ShortRowsInvolute](ShortRowsInvolute.lean) — Equal row palettes force a fixed-point-free central symmetry of the point set
- [ShortRowsKneser](ShortRowsKneser.lean) — Covering by whole orbits when the product set is nearly minimal
- [ShortRowsLift](ShortRowsLift.lean) — The exact size of a union of complete rotation orbits
- [ShortRowsLine](ShortRowsLine.lean) — Families of ordered triangles without fixed row indices
- [ShortRowsOrbit](ShortRowsOrbit.lean) — Recovering the missing vertices of the circular model
- [ShortRowsPair](ShortRowsPair.lean) — Pairwise matching when observation loss is bounded
- [ShortRowsParity](ShortRowsParity.lean) — Parity of a family of reflected partners
- [ShortRowsRestricted](ShortRowsRestricted.lean) — A large row class with a small record set has a single orbit of first vertices
- [ShortRowsScale](ShortRowsScale.lean) — A side-parallel partner must have reversed scale
- [ShortRowsStencil](ShortRowsStencil.lean) — Products forbidden in every row of a rotation family
- [ShortRowsThirds](ShortRowsThirds.lean) — Equilateral rows with three common forbidden products
- [ShortRowsTwins](ShortRowsTwins.lean) — There are at most two rows of any side pattern
- [Solo](Solo.lean) — One intersection of two tangents and the full polygon
- [SoloRigid](SoloRigid.lean) — Affine normal forms for one pole
- [SpareFull](SpareFull.lean) — Recovering full fans and the parity obstruction
- [SpareSecant](SpareSecant.lean) — Counting non-diametral secants after one restoration
- [Spread](Spread.lean) — Direction diversity and sharp conic stability via observed triangles
- [SpreadBound](SpreadBound.lean) — A density-sensitive bound before optimizing the incidence exponents
- [SpreadCapture](SpreadCapture.lean) — A conic containing many actual observations when only the recorded directions are few
- [SpreadCharge](SpreadCharge.lean) — Bounding discarded incidences by the density of observations on a conic
- [SpreadChart](SpreadChart.lean) — Encoding the exact ordered triples and pulling lines back to conics
- [SpreadCopies](SpreadCopies.lean) — Counting equal traces by ordered pairs of triangle rows
- [SpreadCut](SpreadCut.lean) — Lines through an observer and the rank variation inside a triangle
- [SpreadDense](SpreadDense.lean) — The dense observation dichotomy and its balanced exponent
- [SpreadDensity](SpreadDensity.lean) — Arbitrary dense relations and the cost of missing observations
- [SpreadDiagram](SpreadDiagram.lean) — Ordered triangles and arbitrary observers in general position
- [SpreadEnergy](SpreadEnergy.lean) — From many observations to a lower bound on the number of different slope triples
- [SpreadExpansion](SpreadExpansion.lean) — Concentration of genuine observation pairs or expansion of ordered triples
- [SpreadFamily](SpreadFamily.lean) — Coordinate-free input data for the observation problem
- [SpreadFrame](SpreadFrame.lean) — Separating arbitrary triangle shapes while preserving the planar incidence relation
- [SpreadInverse](SpreadInverse.lean) — A cubic stabbing criterion for sharp conic stability
- [SpreadLayers](SpreadLayers.lean) — Summation of repeated records over all incidence scales
- [SpreadLength](SpreadLength.lean) — Choosing an integer block length and the crossing-number threshold
- [SpreadLoss](SpreadLoss.lean) — Keeping observations with at least one anchor outside an extracted conic
- [SpreadMass](SpreadMass.lean) — A fifth-moment estimate for distinct conics on the observer set
- [SpreadObservation](SpreadObservation.lean) — Coordinate-free expansion for a relation between triangles and observers
- [SpreadPeel](SpreadPeel.lean) — Peeling uses whole triangles, arbitrary observation sets, and no ordering
- [SpreadPool](SpreadPool.lean) — Budgeting the pairs of triangles spent by each extracted conic
- [SpreadPrincipal](SpreadPrincipal.lean) — From a dense conic subrelation to the sharp inverse conclusion
- [SpreadRays](SpreadRays.lean) — Ordered triples of real one-dimensional subspaces
- [SpreadReadings](SpreadReadings.lean) — Rows of actual observations, with exact preservation of multiplicities
- [SpreadScale](SpreadScale.lean) — Calibrating the scales from the observer count and the number of triangles
- [SpreadSeparate](SpreadSeparate.lean) — Simultaneous choice of finite coordinate charts
- [SpreadSlope](SpreadSlope.lean) — Sparse conic bounds in the original plane
- [SpreadSmall](SpreadSmall.lean) — A direction bound involving the maximum number of points on a conic
- [SpreadSparse](SpreadSparse.lean) — A sharper quadratic estimate when all conics are sparse
- [SpreadTable](SpreadTable.lean) — Dual point-line representations for arbitrarily placed ordered triangles
- [SpreadTrace](SpreadTrace.lean) — Recovering the full quadratic trace of a row event
- [SpreadTransport](SpreadTransport.lean) — Transporting conic counts and line stabbing through an arbitrary affine map
- [SpreadWindow](SpreadWindow.lean) — Many observations in a common block of directions
- [SupportDelete](SupportDelete.lean) — Deleting a point without exposing a given interior point
- [SweepOrdinary](SweepOrdinary.lean) — Finite conic families with at most four shared sample points
- [SweepScale](SweepScale.lean) — Integer optimization of the point–conic incidence bound
- [SwitchedRim](SwitchedRim.lean) — Counting the directions after arbitrary antipodal switches

### T

- [ThreeDense](ThreeDense.lean) — Exact representability of 2n−3 directions for a positive hull fraction
- [TraceFamily](TraceFamily.lean) — Conic traces on arbitrary samples
- [TraceFive](TraceFive.lean) — Each general five-set specifies one full trace
- [TriangleCapacity](TriangleCapacity.lean) — Complete coverage by a conic and the exact capacity of the record budget
- [TriangleFloor](TriangleFloor.lean) — Exact record budgets from zero up to a fixed multiple of the point count
- [TriangleGap](TriangleGap.lean) — An interval of budgets with constant capacity
- [TriangleMaximizers](TriangleMaximizers.lean) — Classifying the point sets that attain the exact capacity
- [TriangleRigidity](TriangleRigidity.lean) — A two-sided classification of dense complete triangle observations
- [TriangleSpectrum](TriangleSpectrum.lean) — Exact spectrum of observed triple counts with a full number of rows
- [TriangleStaircase](TriangleStaircase.lean) — The exact capacity for every record budget between successive multiples
- [TrimmedMotion](TrimmedMotion.lean) — Interior counts persist after deleting vertices away from contacts
- [TwinAngle](TwinAngle.lean) — A tangent pair separated by r steps
- [TwinArc](TwinArc.lean) — Interior points of a regular polygon enlarged by opposite poles
- [TwinClass](TwinClass.lean) — Complete classification through 2n-5 with multiple interior points
- [TwinIndex](TwinIndex.lean) — The punctured two-pole list at arbitrary interior count
- [TwinIso](TwinIso.lean) — An affine map after deleting a vertex remembers both poles
- [TwinList](TwinList.lean) — A finite list of classes of punctured two-pole models
- [TwinMotion](TwinMotion.lean) — Continuous families with two opposite points
- [TwinNormal](TwinNormal.lean) — Normal form of the two-pole configuration
- [TwinOrbit](TwinOrbit.lean) — Counting the fibres of the vertex-deletion map
- [TwinPerp](TwinPerp.lean) — The perpendicular pair and the two deletion counts
- [TwinSecant](TwinSecant.lean) — The exceptional right angle
- [TwinTest](TwinTest.lean) — The exact admissibility test for the two tangent intersections
- [TwoMissing](TwoMissing.lean) — Two missing directions on a signed regular polygon

### V

- [ViewTwo](ViewTwo.lean) — At most two points off a conic for a sublinear convex subset

### W

- [Widest](Widest.lean) — Choosing and normalizing a longest chord
- [WireCover](WireCover.lean) — Covering almost all ordered pairs by rich conics
- [WireCut](WireCut.lean) — Ordering parallel classes and taking a cut between consecutive slopes
- [WireEdge](WireEdge.lean) — A partial matching at each direction
- [WireExplicit](WireExplicit.lean) — An explicit four-sevenths range using the internal incidence theorem
- [WireFlight](WireFlight.lean) — Consecutive exchanges have the same sign
- [WireGrid](WireGrid.lean) — Nine consecutive directions give a complete four by six array of crossings
- [WireHeavy](WireHeavy.lean) — A second-moment bound beyond the square-root range
- [WireHoles](WireHoles.lean) — Counting the unoccupied directions at a point
- [WireJoin](WireJoin.lean) — Consecutive good positions determine the same conic
- [WireLimit](WireLimit.lean) — Conditional extension with any exponent below eleven seventeenths
- [WireLocal](WireLocal.lean) — Six points at a good start are on one conic
- [WireLoss](WireLoss.lean) — Charging failed local tests to missing incidences
- [WireMedium](WireMedium.lean) — Integer incidence estimates in the middle range
- [WireOrder](WireOrder.lean) — Projection orders at all cuts
- [WirePolygon](WirePolygon.lean) — From two thirds on a conic to a subset of an affinely regular polygon
- [WireScale](WireScale.lean) — Choosing the minimum run length in terms of the direction surplus
- [WireSwap](WireSwap.lean) — Ranks change by one at a crossing and the two ranks are exchanged
- [WireTail](WireTail.lean) — Summing large conic contributions over all scales

<!-- Generated by scripts/proof_index.py -->
