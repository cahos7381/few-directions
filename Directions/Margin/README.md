# Classification up to 751n/500

[Proof guide](../README.md) · [Paper guide](../../paper/README.md) · [All modules](../../MODULES.md)

Study the two exceptional families and the gap in the number of distinct distances.

**Entry point** · [JamisonExplicitMargin.lean](../JamisonExplicitMargin.lean)

## Supporting modules (290)

Descriptions use the source headings where available. Otherwise the list shows the first few declaration names.

[B](#b) · [C](#c) · [H](#h) · [J](#j) · [M](#m) · [O](#o) · [R](#r) · [S](#s) · [T](#t)

### B

- [Breeze28Axis](Breeze28Axis.lean) — Uniform horizontal bounds and the family of vertical shifts
- [Breeze28Chief](Breeze28Chief.lean) — A bound on the mass of moving cuts suffices at 751/500
- [Breeze28Forms](Breeze28Forms.lean) — From a prescribed margin for the principal conic to the full classification
- [Breeze28Frequency](Breeze28Frequency.lean) — The distance gap and quadratic count throughout the explicit interval
- [Breeze28Margin](Breeze28Margin.lean) — An explicit gain of 1/500 over three halves
- [Breeze28Pencils](Breeze28Pencils.lean) — Signed pencils and ordinary slope cuts after sifting
- [Breeze28Setting](Breeze28Setting.lean) — The moving-intercept hypotheses for an oriented residual

### C

- [ChordBoundFrequency](ChordBoundFrequency.lean) — Universal upper bounds on distance frequencies in terms of the point and direction counts
- [ChordBoundLaw](ChordBoundLaw.lean) — Distance dichotomy and a quadratic lower bound with explicit denominator
- [ChordBoundLayer](ChordBoundLayer.lean) — One or two arbitrary rotations, by residue class of the order
- [ChordBoundLayers](ChordBoundLayers.lean) — Counting ordered pairs across any number of layers
- [ChordBoundModels](ChordBoundModels.lean) — The bounds for contained polygons and two rotations
- [ChordBoundSigns](ChordBoundSigns.lean) — Split a pair of twice-odd layers by the two antipodal signs
- [ChordBoundTorsion](ChordBoundTorsion.lean) — The cost of an arbitrary family of torsion rotations is that of just one polygon
- [ChordFourCoordinates](ChordFourCoordinates.lean) — A joint bound for quotient and product coordinates
- [ChordFourEdges](ChordFourEdges.lean) — Equal distances in arbitrary subsets of two rotated polygons
- [ChordFourLaw](ChordFourLaw.lean) — Uniform ordered multiplicity below 265 with refinements by direction parity
- [ChordFourPairs](ChordFourPairs.lean) — Individual frequencies as cardinalities of sets of unordered pairs
- [ChordFourPartition](ChordFourPartition.lean) — Four phase classes compete for a single distance level
- [ChordFourUnordered](ChordFourUnordered.lean) — Counting unordered pairs in the symmetric square
- [ChordMapAlternatives](ChordMapAlternatives.lean) — A dichotomy for the Euclidean distance set of a low-direction configuration
- [ChordMapCircleTest](ChordMapCircleTest.lean) — Distinguishing the two circular possibilities from the distance count
- [ChordMapCount](ChordMapCount.lean) — From a uniform pair bound to quadratically many distinct distances
- [ChordMapDeletion](ChordMapDeletion.lean) — When the minimum leaves room for at most a single deleted vertex
- [ChordMapDichotomy](ChordMapDichotomy.lean) — Biconditionals for the two linear distance counts
- [ChordMapFibres](ChordMapFibres.lean) — Quadratic fibres and the double cover by ordered pairs
- [ChordMapFrame](ChordMapFrame.lean) — Common data in circular normal coordinates
- [ChordMapLayer](ChordMapLayer.lean) — A fixed positive distance between two prescribed layers
- [ChordMapLinear](ChordMapLinear.lean) — Conformal and anticonformal parts of an affine change of coordinates
- [ChordMapMinimum](ChordMapMinimum.lean) — Minimum distance count, including all equality cases near the direction threshold
- [ChordMapMultiset](ChordMapMultiset.lean) — Ordered pairs at a given length in several regular layers
- [ChordMapOrigin](ChordMapOrigin.lean) — Allowing a common centre in addition to any number of layers
- [ChordMapPatterns](ChordMapPatterns.lean) — The three Euclidean alternatives and their separation by circle intersections
- [ChordMapPolygon](ChordMapPolygon.lean) — Regular polygons in ordinary Euclidean coordinates
- [ChordMapQuadratic](ChordMapQuadratic.lean) — A separated formula in the quotient and product of two unit points
- [ChordMapQuartic](ChordMapQuartic.lean) — An arbitrary circle meets a noncircular affine circle in at most four points
- [ChordMapRadius](ChordMapRadius.lean) — A noncircular ellipse has at most four points at a given radius
- [ChordMapReduction](ChordMapReduction.lean) — Reduction of all configurations in the uniform band to a circular form
- [ChordMapSeparated](ChordMapSeparated.lean) — The biquadratic satisfied by a pair of points in two circular layers
- [ChordUniformAntipodal](ChordUniformAntipodal.lean) — Sharper bounds when the rim has no pair of opposite vertices
- [ChordUniformCentred](ChordUniformCentred.lean) — The centred equality example and its deletions have multiplicity at most seventy-six
- [ChordUniformCoords](ChordUniformCoords.lean) — Uniform distance bound on a product of two prescribed layers
- [ChordUniformEven](ChordUniformEven.lean) — Coordinate counts at even orders in one or two separated layers
- [ChordUniformExact](ChordUniformExact.lean) — Explicit distance classification and the extremal equality problem on a large conic
- [ChordUniformFrequency](ChordUniformFrequency.lean) — A distance multiplicity bound determined by n and the residue class of m
- [ChordUniformFrequencyLaw](ChordUniformFrequencyLaw.lean) — The distance classification with the residue-dependent multiplicity bound
- [ChordUniformOdd](ChordUniformOdd.lean) — A fixed distance occurs in at most twelve same-layer or sixteen cross-layer ordered pairs
- [ChordUniformOddFrequency](ChordUniformOddFrequency.lean) — Odd direction counts and the first and second obstructions
- [ChordUniformOddLaw](ChordUniformOddLaw.lean) — Explicit distance multiplicity bounds in all three odd-order cases
- [ChordUniformOddLayers](ChordUniformOddLayers.lean) — Odd-order unions of any number of regular polygons
- [ChordUniformParity](ChordUniformParity.lean) — When the quotient and product determine the ordered pair uniquely
- [ChordUniformRestriction](ChordUniformRestriction.lean) — Explicit finite estimates when a large fraction lies on a conic
- [ChordUniformRimLimit](ChordUniformRimLimit.lean) — The non-round centred model has at most thirty-two ordered pairs at each distance
- [ChordUniformRimPhase](ChordUniformRimPhase.lean) — Power restrictions for the quotient and product on the centred rim
- [ChordUniformSeparated](ChordUniformSeparated.lean) — Uniform bounds for separated layers
- [ChordUniformSeveral](ChordUniformSeveral.lean) — Linear multiplicity constants for any number of rotated layers
- [ChordUniformThreeModels](ChordUniformThreeModels.lean) — Explicit distance bounds for the three outcomes of the classification

### H

- [HingeCoefficients](HingeCoefficients.lean) — A nine-term relation for the distance on an affine circle
- [HingeCover](HingeCover.lean) — Uniform covering of torsion pairs by monomial level sets
- [HingeTorsion](HingeTorsion.lean) — Uniform bound for torsion points on a product of quadratics

### J

- [JamisonAffineChords](JamisonAffineChords.lean) — Distance multiplicities on affine images of regular layers
- [JamisonBiquad](JamisonBiquad.lean) — The eight-point bound on a monomial fibre
- [JamisonChord](JamisonChord.lean) — Exact Euclidean distance counts in the three circular cases
- [JamisonDistanceBound](JamisonDistanceBound.lean) — A uniform bound of 576 ordered pairs per length off the circular alternatives
- [JamisonDistanceDichotomy](JamisonDistanceDichotomy.lean) — Linear or quadratic distance growth near the sharp direction threshold
- [JamisonDistanceFrequency](JamisonDistanceFrequency.lean) — Three residue classes of distance multiplicity in the sharp range
- [JamisonDistanceMinimum](JamisonDistanceMinimum.lean) — The optimal lower bound and equality cases for distinct distances in the few-direction band
- [JamisonFourFrequency](JamisonFourFrequency.lean) — A symmetric-square bound for distances in two rotated polygons and in the uniform band
- [JamisonFourTorus](JamisonFourTorus.lean) — The four source cosets share one quadratic factor
- [JamisonLiftTorus](JamisonLiftTorus.lean) — The double-root torsion bound at arbitrary order and two refinements
- [JamisonMarkedResidual](JamisonMarkedResidual.lean) — The marked-density inequality and a power-controlled residual at 1.502
- [JamisonMarkedTests](JamisonMarkedTests.lean) — Exact tests of the defect in a thinning procedure
- [JamisonMovingBudget](JamisonMovingBudget.lean) — A single moving half-plane estimate suffices for an explicit 1.502 classification
- [JamisonNarrowTorus](JamisonNarrowTorus.lean) — A bound of eighty in general and seventy-two for a repeated quadratic root
- [JamisonOddDistance](JamisonOddDistance.lean) — Distance bounds in the odd direction regime
- [JamisonOddTorus](JamisonOddTorus.lean) — Odd-order product coordinates for one, two and quarter-turned layers
- [JamisonOpenAngle](JamisonOpenAngle.lean) — Slope absolute continuity under arbitrary finite direction caps
- [JamisonRelations](JamisonRelations.lean) — Cyclotomic relations over rational and arbitrary complex coefficients
- [JamisonTorsionPairs](JamisonTorsionPairs.lean) — An absolute bound on simultaneous torsion solutions
- [JamisonTurnLimit](JamisonTurnLimit.lean) — Orienting a retained sequence by one fixed rotation
- [JamisonUniversalFrequency](JamisonUniversalFrequency.lean) — Arbitrary rotations, all subsets of affine regular polygons, and the bound in the sharp range
- [JamisonUniversalTorus](JamisonUniversalTorus.lean) — Two arbitrary rotated layers have at most thirty-six distinct product coordinates

### M

- [MannCover](MannCover.lean) — Uniform quotient bounds for torsion points in complex hyperplanes
- [MannDescent](MannDescent.lean) — The primorial filter for arbitrary rational relations
- [MannExpansion](MannExpansion.lean) — The cofactor expansion inherits every relation between the columns
- [MannFilter](MannFilter.lean) — An elementary Fourier filter for one prime component
- [MannMatch](MannMatch.lean) — A nonzero part of a vanishing sum must meet another term
- [MannMinor](MannMinor.lean) — A maximal minor away from one distinguished column
- [MannPowers](MannPowers.lean) — Changing just one prime component of a cyclotomic relation
- [MannPrime](MannPrime.lean) — Prime descent for a short relation among roots of unity
- [MannRatios](MannRatios.lean) — Finitely many quotients for a short dependence
- [MannSigns](MannSigns.lean) — Determinant terms and the nonzero subsum at the distinguished column
- [MannSlice](MannSlice.lean) — Recovering the exceptional exponent using a missing root
- [Mantle27BiquadX](Mantle27BiquadX.lean) — A product of quadratics on a low-degree monomial fibre
- [Mantle27TorusAnchor](Mantle27TorusAnchor.lean) — Descent preserving the first coordinate scale
- [Mantle27TorusAnchor32](Mantle27TorusAnchor32.lean) — A thirty-two point bound after removing sign coincidences
- [Mantle27TorusAnchoredRow](Mantle27TorusAnchoredRow.lean) — Two consequences for rows with unrotated first coordinates
- [Mantle27TorusAnchorLift](Mantle27TorusAnchorLift.lean) — Constructing the quartic lift by additive transport
- [Mantle27TorusAux](Mantle27TorusAux.lean) — Positive first-sign comparisons share a single transported quadratic
- [Mantle27TorusAxes](Mantle27TorusAxes.lean) — At most four points for a single sign flip
- [Mantle27TorusBound](Mantle27TorusBound.lean) — Counting the three sign exceptions and four power tests
- [Mantle27TorusCard](Mantle27TorusCard.lean) — Counting double fibres by resultant multiplicities
- [Mantle27TorusClean](Mantle27TorusClean.lean) — Removing the fixed intersection at the double root
- [Mantle27TorusCoincidences](Mantle27TorusCoincidences.lean) — Prices for the exceptional signs in a row
- [Mantle27TorusCommon](Mantle27TorusCommon.lean) — The common coefficient controls simultaneous sign changes
- [Mantle27TorusConjugate](Mantle27TorusConjugate.lean) — A unit-circle element of a cyclotomic field has all conjugates of modulus one
- [Mantle27TorusCross](Mantle27TorusCross.lean) — Paired sign exceptions in a single imaginary coset
- [Mantle27TorusCut](Mantle27TorusCut.lean) — The two kinds of deleted coincidences are incompatible in a large sample
- [Mantle27TorusDiamond](Mantle27TorusDiamond.lean) — Torsion points on an additive diamond
- [Mantle27TorusDominant](Mantle27TorusDominant.lean) — A positive first sign is forced beyond twenty-four points
- [Mantle27TorusDyadic](Mantle27TorusDyadic.lean) — Interpolation at odd-spaced roots after inverting odd denominators
- [Mantle27TorusEighty](Mantle27TorusEighty.lean) — At most eighty ordered torsion pairs
- [Mantle27TorusEightyEight](Mantle27TorusEightyEight.lean) — At most 88 torsion pairs on products of quadratics
- [Mantle27TorusEvenTest](Mantle27TorusEvenTest.lean) — An even linear coefficient shortens the quartic test to three nodes
- [Mantle27TorusExchange](Mantle27TorusExchange.lean) — A simultaneous sign in a mixed row reduces one of the unmixed rows
- [Mantle27TorusFixed](Mantle27TorusFixed.lean) — Transport with a fixed double root
- [Mantle27TorusFortyEight](Mantle27TorusFortyEight.lean) — Forty-eight pairs at arbitrary order with an unrotated first coordinate
- [Mantle27TorusFour](Mantle27TorusFour.lean) — Common-frequency estimate for the four ordered pairs of layers
- [Mantle27TorusFourRows](Mantle27TorusFourRows.lean) — Four cosets cost at most 132 product coordinates
- [Mantle27TorusFree32](Mantle27TorusFree32.lean) — Sharp linear threshold for the dyadic descent with both scales
- [Mantle27TorusFrobenius](Mantle27TorusFrobenius.lean) — Frobenius lifts on the ring generated by twice-odd roots
- [Mantle27TorusFrobeniusPower](Mantle27TorusFrobeniusPower.lean) — An iterate of squaring is the identity modulo two
- [Mantle27TorusGraph](Mantle27TorusGraph.lean) — Two fractional linear branches contain at most 36 torsion points
- [Mantle27TorusHalves](Mantle27TorusHalves.lean) — A simultaneous minus sign can occur at most eight times
- [Mantle27TorusIntegral](Mantle27TorusIntegral.lean) — Transferring integrality to every possible ordinate
- [Mantle27TorusIntegralPhase](Mantle27TorusIntegralPhase.lean) — Two different sign coincidences give a monic relation on the phase
- [Mantle27TorusInverse](Mantle27TorusInverse.lean) — Reciprocal values at two distinct noninverse points remain separated
- [Mantle27TorusIrreducible](Mantle27TorusIrreducible.lean) — Excluding rational branches and degenerate square probes at the double root
- [Mantle27TorusKronecker](Mantle27TorusKronecker.lean) — Kronecker's criterion from bounded coefficients
- [Mantle27TorusLargeSide](Mantle27TorusLargeSide.lean) — Large slices with even linear coefficient force a negative first sign
- [Mantle27TorusLift](Mantle27TorusLift.lean) — A fixed sign in the second coordinate and a quartic lift
- [Mantle27TorusLinear](Mantle27TorusLinear.lean) — The linear intersection test for the rectangle and diamond
- [Mantle27TorusLocal](Mantle27TorusLocal.lean) — Concrete localization and the tests for being a unit
- [Mantle27TorusLoose](Mantle27TorusLoose.lean) — At most seventy points if the first coset is not torsion
- [Mantle27TorusLoose38](Mantle27TorusLoose38.lean) — Thirty-eight points when the first coset is disjoint from its inverse
- [Mantle27TorusMainPart](Mantle27TorusMainPart.lean) — Conclusions of the descent for an undeleted sample
- [Mantle27TorusMidpoint](Mantle27TorusMidpoint.lean) — Integral coefficients on the intermediate product coset
- [Mantle27TorusMirror](Mantle27TorusMirror.lean) — An unanchored first coordinate has no reflected pairs
- [Mantle27TorusMultiplicity](Mantle27TorusMultiplicity.lean) — Signed coincidences over one or two first-coordinate squares
- [Mantle27TorusNormalize](Mantle27TorusNormalize.lean) — Projective normalization without invoking a cyclotomic integer basis
- [Mantle27TorusOdd](Mantle27TorusOdd.lean) — Direct squaring transport for an odd order
- [Mantle27TorusOddTests](Mantle27TorusOddTests.lean) — Squaring without sign exclusions
- [Mantle27TorusOffAxis](Mantle27TorusOffAxis.lean) — A rotated row over a non-torsion first phase
- [Mantle27TorusOrder](Mantle27TorusOrder.lean) — A scaled double root at twice an odd order
- [Mantle27TorusParity](Mantle27TorusParity.lean) — A vanishing square comparison forces a sign collision
- [Mantle27TorusPlace](Mantle27TorusPlace.lean) — A prime above two in the ring of algebraic integers with odd denominators
- [Mantle27TorusProjection](Mantle27TorusProjection.lean) — Many solutions force the phase into the cyclotomic field
- [Mantle27TorusQuad](Mantle27TorusQuad.lean) — A normalized equation for the unrotated first coordinate
- [Mantle27TorusQuartic](Mantle27TorusQuartic.lean) — Sign-indexed quartic tests with common coefficients
- [Mantle27TorusRecovery](Mantle27TorusRecovery.lean) — Simultaneous sign types turn the scaled abscissae into roots of unity
- [Mantle27TorusRectangle](Mantle27TorusRectangle.lean) — The full rectangle case
- [Mantle27TorusRefine](Mantle27TorusRefine.lean) — Separate bounds for the three families of sign collisions
- [Mantle27TorusRegular](Mantle27TorusRegular.lean) — Dyadic units and signs for the anchored polynomial
- [Mantle27TorusRim](Mantle27TorusRim.lean) — The union of two quarter-turned odd polygons contributes at most 28
- [Mantle27TorusRotatedLift](Mantle27TorusRotatedLift.lean) — The quartic lift for a rotated first coordinate
- [Mantle27TorusRotatedSlice](Mantle27TorusRotatedSlice.lean) — The sixteen-point per-sign bound for every cyclotomic phase
- [Mantle27TorusRotatedTwice](Mantle27TorusRotatedTwice.lean) — Thirty-two points at twice-odd order for every pair of scales
- [Mantle27TorusRow](Mantle27TorusRow.lean) — Solutions in a pair of specified cosets
- [Mantle27TorusSeparate](Mantle27TorusSeparate.lean) — Quartic interpolation forces a large slice into a single sign
- [Mantle27TorusSeparated](Mantle27TorusSeparated.lean) — A second sign coincidence is necessary to exceed thirty-six
- [Mantle27TorusSeventyTwo](Mantle27TorusSeventyTwo.lean) — A double root improves the count to seventy-two
- [Mantle27TorusSharp](Mantle27TorusSharp.lean) — The two positive first-sign tests cost only four each
- [Mantle27TorusSign](Mantle27TorusSign.lean) — Detecting sign symmetries by evaluation
- [Mantle27TorusSlice](Mantle27TorusSlice.lean) — At most sixteen pairs in each second-coordinate sign
- [Mantle27TorusSplit](Mantle27TorusSplit.lean) — Rational roots have degree one and do not parameterize monomials
- [Mantle27TorusSquare](Mantle27TorusSquare.lean) — The quadratic power test with exact elimination degree
- [Mantle27TorusTerminal](Mantle27TorusTerminal.lean) — Retaining the quarter turns until the last halving
- [Mantle27TorusTerminalBound](Mantle27TorusTerminalBound.lean) — An even middle coefficient improves the terminal count to twenty-eight
- [Mantle27TorusThirtyEight](Mantle27TorusThirtyEight.lean) — Uniform thirty-eight for two independent phases
- [Mantle27TorusThirtySix](Mantle27TorusThirtySix.lean) — Thirty-six torsion pairs without rotation of the first coordinate
- [Mantle27TorusTight](Mantle27TorusTight.lean) — Sharper sign bounds on the rectangle and diamond
- [Mantle27TorusTransport](Mantle27TorusTransport.lean) — Scaling and power transport of the three coefficient polynomials
- [Mantle27TorusTwice](Mantle27TorusTwice.lean) — Orders twice an odd number with arbitrary second scale
- [Mantle27TorusTwin](Mantle27TorusTwin.lean) — An integral quadratic fixed under cyclotomic transport
- [Mantle27TorusTwoTests](Mantle27TorusTwoTests.lean) — Opposite second signs cannot both contain a large negative first side
- [Mantle27TorusUniform](Mantle27TorusUniform.lean) — Uniform forty-eight and separated thirty-eight for the product with a double root
- [Mantle27TorusUniversal36](Mantle27TorusUniversal36.lean) — At most thirty-six ordered pairs for arbitrary rotations
- [Mantle27TorusWeight](Mantle27TorusWeight.lean) — The square comparison modulo four for projective coordinates

### O

- [OpenAngle28Chart](OpenAngle28Chart.lean) — Absolute continuity and domination of all live slopes
- [OpenAngle28Compact](OpenAngle28Compact.lean) — Compactness of the direction measure for an arbitrary asymptotic ratio
- [OpenAngle28Extract](OpenAngle28Extract.lean) — Arbitrary finite caps for the direction and active slope laws
- [OpenAngle28Planar](OpenAngle28Planar.lean) — The planar label for a bounded empirical limit of general-position samples
- [OpenAngle28View](OpenAngle28View.lean) — Comparing all limiting observer fans without a small-ball estimate

### R

- [Rank28Average](Rank28Average.lean) — Evaluation of the nonnegative shifted cosine over all slices
- [Rank28Balance](Rank28Balance.lean) — A pointwise balance against the signed rank distribution
- [Rank28Curve](Rank28Curve.lean) — An explicit unit vector and its antiderivative on the unit interval
- [Rank28Derivative](Rank28Derivative.lean) — The rank primitive has unit velocity and the prescribed cut product
- [Rank28Exceptional](Rank28Exceptional.lean) — A zero price for target atoms leaves only singleton and diffuse slices
- [Rank28Finite](Rank28Finite.lean) — Normalization of a finite atomless slice
- [Rank28Flux](Rank28Flux.lean) — Decomposition of the weighted kernel into balanced terms
- [Rank28Identity](Rank28Identity.lean) — A universal continuous unit-vector coloring with exact factor one third
- [Rank28Key](Rank28Key.lean) — Reading a common slice from either endpoint of a chord
- [Rank28Law](Rank28Law.lean) — The rank of an atomless real probability measure is uniform
- [Rank28Mark](Rank28Mark.lean) — The slice rank is measurable from each point and the common direction
- [Rank28NoJump](Rank28NoJump.lean) — A jump at the target gives a measurable reconstruction graph
- [Rank28Planar](Rank28Planar.lean) — Universal minus one-third correlation of endpoint and direction labels
- [Rank28Read](Rank28Read.lean) — Measurable rank values and countable tests for a jump
- [Rank28Restricted](Rank28Restricted.lean) — Ranks below a fixed cut have the restricted uniform law
- [Rank28Score](Rank28Score.lean) — A real symmetric kernel with balanced half-line integrals
- [Rank28Sheet](Rank28Sheet.lean) — The slope chart gives a complete disintegration of the pair law
- [Rank28Weighted](Rank28Weighted.lean) — The rank identity with a nonnegative weight

### S

- [Sift27Absent](Sift27Absent.lean) — Counting the missing codes of all marked neighbors in a row
- [Sift27Aligned](Sift27Aligned.lean) — A common row of the parallel-pair relation determines distinct original anchors
- [Sift27AlignExtract](Sift27AlignExtract.lean) — A dense parallel family contains a dense subset following a single homothety
- [Sift27Anchor](Sift27Anchor.lean) — Picking a common incident row while retaining a dense edge set
- [Sift27Balls](Sift27Balls.lean) — Inner balls, expanded code balls and total boundary loss
- [Sift27Basic](Sift27Basic.lean) — A direction-group estimate on a marked subset and the residual power condition
- [Sift27Book](Sift27Book.lean) — One codebook for every small direction group
- [Sift27Budget](Sift27Budget.lean) — The simultaneous direction budget for all marked rows
- [Sift27Cap](Sift27Cap.lean) — A row with a close retained companion never exhausts a small group
- [Sift27Cases](Sift27Cases.lean) — Dichotomy for every repeated row label
- [Sift27Cells](Sift27Cells.lean) — Extending the disjoint balls to a partition of all codes
- [Sift27Columns](Sift27Columns.lean) — Extracting a common image homothety from a dense parallel family
- [Sift27Compare](Sift27Compare.lean) — Comparison of a repeated direction with local and remote candidate points
- [Sift27Cover](Sift27Cover.lean) — Coverage of the ordered edges incident to the marked set
- [Sift27Cross](Sift27Cross.lean) — Four cross directions determine all normalized edges under a common homothety
- [Sift27CrossCount](Sift27CrossCount.lean) — Summing all parallel configurations in a fixed direction codebook
- [Sift27Debit](Sift27Debit.lean) — An ordered-edge quadratic estimate with a marked-neighbor surcharge
- [Sift27Delete](Sift27Delete.lean) — Deleting a subset with a retained close companion for each marked vertex
- [Sift27Energy](Sift27Energy.lean) — Strip bounds for all cells and the isotropic energy input
- [Sift27Exceptions](Sift27Exceptions.lean) — The quadratic estimates after deleting repeated-label exceptions
- [Sift27Finite](Sift27Finite.lean) — Finite deletion and simultaneous control of the marked direction groups
- [Sift27Frame](Sift27Frame.lean) — Five recorded directions determine a normalized displacement
- [Sift27Greedy](Sift27Greedy.lean) — Greedy separation with priority on a finite set
- [Sift27Labels](Sift27Labels.lean) — Selecting disjoint variable-radius balls which see all regular rows
- [Sift27Links](Sift27Links.lean) — Edges admitted simultaneously by the marked rows at both endpoints
- [Sift27LocalList](Sift27LocalList.lean) — Finite lists of nearest neighbors with bounded multiplicity including all ties
- [Sift27Nearby](Sift27Nearby.lean) — Parallel quadruples with a close neighbor on the second side
- [Sift27Neighbors](Sift27Neighbors.lean) — Neighbor rows and the two scale regimes
- [Sift27Pins](Sift27Pins.lean) — Recovering two directed segments from three codes and a common scale
- [Sift27Power](Sift27Power.lean) — Power control for the retained points at all scales
- [Sift27Price](Sift27Price.lean) — Charging marked rows to expanded labels with a uniform slack
- [Sift27Profile](Sift27Profile.lean) — A quadratic constraint on the original endpoints of three parallel pairs
- [Sift27Reduction](Sift27Reduction.lean) — Complete reduction of the grouping estimate to a bound on repeated labels
- [Sift27Reject](Sift27Reject.lean) — A uniform bound for the excluded ordered pairs in a row
- [Sift27Rigid](Sift27Rigid.lean) — The zero quadratic profile forces the same homothety at all common endpoints
- [Sift27Rows](Sift27Rows.lean) — From a deleted vertex to its regular visible row
- [Sift27Scene](Sift27Scene.lean) — Local geometry for a pair of marked endpoints in one small group
- [Sift27Select](Sift27Select.lean) — A common regular scale on most labels of a single row
- [Sift27Shift](Sift27Shift.lean) — Moving a direction between the inner and outer code balls
- [Sift27Sparse](Sift27Sparse.lean) — A simultaneous density bound on all repeated-label exceptions
- [Sift27Tripod](Sift27Tripod.lean) — Three distinct common anchors for a dense subfamily
- [Sift27Views](Sift27Views.lean) — Signed scales and a general finite-record estimate for normalized displacements
- [Sift28Ambient](Sift28Ambient.lean) — Compact ambient limit and the fixed-ratio normalization
- [Sift28Atoms](Sift28Atoms.lean) — Atom exclusion at the fixed eight-fifths bound
- [Sift28Basic](Sift28Basic.lean) — Two alternatives after deleting the exceptional rows
- [Sift28Converge](Sift28Converge.lean) — Passing from comparable residual samples to a dominated limiting cloud
- [Sift28Dichotomy](Sift28Dichotomy.lean) — Sharp-ratio counterexamples split into marked or retained sequences
- [Sift28Dominance](Sift28Dominance.lean) — Domination of subset limits and inherited exceptional sets
- [Sift28Marked](Sift28Marked.lean) — Diagonal selection of a macroscopic exceptional set
- [Sift28Normalize](Sift28Normalize.lean) — A normalized counterexample sequence with no atoms and no observable graph
- [Sift28Proportion](Sift28Proportion.lean) — Density of marks controlled solely by the surplus over three halves
- [Sift28Residual](Sift28Residual.lean) — Good finite residues occur throughout a tail at one fixed precision
- [Sift28Retain](Sift28Retain.lean) — Changing the denominator and retaining the conic obstruction
- [Sift28Scale](Sift28Scale.lean) — A uniform admissible radius for every fixed deletion precision
- [Sift28Screen](Sift28Screen.lean) — Planar screens and observation bounds after deletion
- [Sift28ScreenDensity](Sift28ScreenDensity.lean) — Vanishing linear density and an absolutely continuous submeasure of the same chart law
- [Sift28ScreenUpper](Sift28ScreenUpper.lean) — Upper bounds on arc counts from a general finite direction limit
- [Sift28Third](Sift28Third.lean) — One third of the marked fraction must fit inside the direction surplus

### T

- [Tint28Asymptotic](Tint28Asymptotic.lean) — A weak direction inequality on marked samples of positive relative size
- [Tint28Circle](Tint28Circle.lean) — Almost everywhere approximation by continuous unit colours
- [Tint28Cost](Tint28Cost.lean) — Upper bounds for the part charged to each direction
- [Tint28Extend](Tint28Extend.lean) — Testing any Borel choice of unit colours by continuous colours
- [Tint28Group](Tint28Group.lean) — An explicit correlation bound for arbitrary unit-colour tests
- [Tint28Inner](Tint28Inner.lean) — Continuity of unit-colour correlations including coincident points
- [Tint28Joint](Tint28Joint.lean) — Approximate both ends of a chord in the same direction
- [Tint28Mean](Tint28Mean.lean) — A finite mean-correlation bound with no fitted direction distribution
- [Tint28Move](Tint28Move.lean) — Approximating the angle of every incidence uniformly over all marked subsets
- [Tint28Product](Tint28Product.lean) — Passing the average colour correlation to the product measure
- [Tint28Real](Tint28Real.lean) — The exact real correlation identity on all incidences
- [Tint28Unit](Tint28Unit.lean) — Unit colours on the marked set and their real and imaginary energy
- [Tint28Weak](Tint28Weak.lean) — Uniform tests on bounded empirical samples without small-ball assumptions
- [TorsionCompare](TorsionCompare.lean) — Linear and quadratic substitutions on a fractional linear graph
- [TorsionDescent](TorsionDescent.lean) — A sign descent on pairs of roots of unity
- [TorsionGraph](TorsionGraph.lean) — Fractional linear graphs and two elementary elimination tests
- [TorsionMobius](TorsionMobius.lean) — At most eighteen root pairs on a non-monomial fractional linear graph
- [TorsionRational](TorsionRational.lean) — Rational components of a double fan have degree one
- [TorsionSample](TorsionSample.lean) — Covering a reducible double fan by two fractional linear graphs
- [TorsionTransport](TorsionTransport.lean) — Cyclotomic transport for equations with arbitrary complex coefficients
- [Trace27ChordBasic](Trace27ChordBasic.lean) — Distinct distances between different points
- [Trace27ChordRadius](Trace27ChordRadius.lean) — The extra radius in the two rotated odd polygons
- [Trace27ChordRatio](Trace27ChordRatio.lean) — Counting lengths by quotients on the unit circle
- [Trace27ChordSpectrum](Trace27ChordSpectrum.lean) — Distance counts in circular normal form
- [Trace27ChordThick](Trace27ChordThick.lean) — Quotients from dense subsets of rotated polygons
- [Turn28Extract](Turn28Extract.lean) — A single coordinate choice for the retained sequence
- [Turn28Finite](Turn28Finite.lean) — Rotation of a finite sample and the associated directions
- [Turn28Limits](Turn28Limits.lean) — Covariance of weak limits and disk estimates
- [Turn28Measure](Turn28Measure.lean) — Covariance of line-nullity and the non-reconstruction condition
- [Turn28Retained](Turn28Retained.lean) — Retained samples and the rotation of the limiting measure
- [Turn28Unit](Turn28Unit.lean) — One rotation avoiding all sample directions and all limiting atoms

<!-- Generated by scripts/proof_index.py -->
