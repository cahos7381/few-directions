# The principal conic and the first failure

[Proof guide](../README.md) · [Paper guide](../../paper/README.md) · [All modules](../../MODULES.md)

Assume a principal conic exists. Identify the exceptional configurations and the least direction count of a failure in each residue class.

**Entry point** · [JamisonFirstFailure.lean](../JamisonFirstFailure.lean)

## Supporting modules (359)

Descriptions use the source headings where available. Otherwise the list shows the first few declaration names.

[A](#a) · [C](#c) · [D](#d) · [E](#e) · [F](#f) · [G](#g) · [J](#j) · [L](#l) · [P](#p) · [R](#r) · [S](#s) · [T](#t) · [W](#w)

### A

- [Arbitrary](Arbitrary.lean) — Sharp linear rigidity in the presence of collinear triples

### C

- [CompassAngle](CompassAngle.lean) — Comparing real parts with multiples of the unsigned argument
- [CompassAxis](CompassAxis.lean) — Stereographic order on either side of a symmetric chord
- [CompassBand](CompassBand.lean) — Symmetric bands of consecutive powers on the unit circle
- [CompassBoth](CompassBoth.lean) — A necessary condition from the symmetric core without any endpoint assumption
- [CompassBound](CompassBound.lean) — Necessary angular window for the paired run
- [CompassCenter](CompassCenter.lean) — The two symmetric cores of a paired run
- [CompassChoose](CompassChoose.lean) — Every possible double-arc pair uses one of the two band centers
- [CompassClasses](CompassClasses.lean) — The intrinsic class of all strict exceptions
- [CompassCos](CompassCos.lean) — One turn of the cosine comparison, including both endpoints
- [CompassDistinct](CompassDistinct.lean) — Power comparisons away from order collisions
- [CompassEven](CompassEven.lean) — The second-largest step index in an even-size single run
- [CompassFar](CompassFar.lean) — Symmetric chord endpoints must be on the far supporting line
- [CompassFold](CompassFold.lean) — The folded angle is intrinsic to the paired affine class
- [CompassHeight](CompassHeight.lean) — Distance from the pole and absolute stereographic height
- [CompassLow](CompassLow.lean) — Local maxima and minima really do expose the proposed chords
- [CompassMirror](CompassMirror.lean) — Mirrored competitors constrain the selected neighbour
- [CompassNarrow](CompassNarrow.lean) — An upper bound from competitors of both signs
- [CompassOdd](CompassOdd.lean) — The opposite extreme in an odd-size single run
- [CompassOuter](CompassOuter.lean) — The extra endpoint in the odd case cannot intrude
- [CompassParity](CompassParity.lean) — A two-step induction across the opposite parity
- [CompassReal](CompassReal.lean) — Nearest labels and the pole
- [CompassReturn](CompassReturn.lean) — A first-pair coordinate system for every allowed class
- [CompassShort](CompassShort.lean) — The small-step window and a preliminary bound at the other end
- [CompassSingle](CompassSingle.lean) — Exactly two extrema tests for single runs
- [CompassStrip](CompassStrip.lean) — The label interval of a single run is symmetric about its middle
- [CompassSuffice](CompassSuffice.lean) — A specific adjacent pair throughout the allowed paired window
- [CompassWindow](CompassWindow.lean) — Both exact angular windows of a single run
- [CompassWing](CompassWing.lean) — Reading a short list in a symmetric band

### D

- [DuoBudget](DuoBudget.lean) — Estimating cross directions supplied by each exception
- [DuoCommon](DuoCommon.lean) — A common conic by reading in both directions
- [DuoPalette](DuoPalette.lean) — All directions between two disjoint deformed polygons
- [DuoScale](DuoScale.lean) — An exact one-sided perturbation of an odd polygon
- [DuoSharp](DuoSharp.lean) — Balanced examples with disjoint colour classes
- [DuoVertex](DuoVertex.lean) — Preserving all exposed vertices under a radial perturbation

### E

- [EndpointCount](EndpointCount.lean) — Counting all affine classes at the endpoint

### F

- [FormBands](FormBands.lean) — Three intervals of labels contributed by the two runs
- [FormBarrier](FormBarrier.lean) — An orbit avoiding the two neighbouring labels cannot close up
- [FormCases](FormCases.lean) — Only gluing, interleaving and antipodal pairs remain
- [FormColors](FormColors.lean) — The product labels must alternate
- [FormDisjoint](FormDisjoint.lean) — The two geometric alternatives are mutually exclusive
- [FormDistinct](FormDistinct.lean) — Short periods and power intervals
- [FormEnds](FormEnds.lean) — At most the two endpoints of a single run can be antipodal
- [FormEven](FormEven.lean) — Polygon orders and direction counts for antipodal pairs
- [FormFlip](FormFlip.lean) — Reflecting shifted antipodal arcs
- [FormForce](FormForce.lean) — Exclude small orders in either normal form
- [FormGap](FormGap.lean) — The cross interval has full length, leaving at most one spare label
- [FormMerge](FormMerge.lean) — When a cross label is also internal, the two runs concatenate
- [FormModel](FormModel.lean) — Algebraic data retained from a failure of polygon recognition
- [FormNormal](FormNormal.lean) — Two normal forms up to an invertible real affine map
- [FormOffset](FormOffset.lean) — One or two unused powers bound the possible offsets
- [FormOne](FormOne.lean) — The exact products and polygon orders for a single run
- [FormOverlap](FormOverlap.lean) — An overlap forces two adjacent runs with no gap
- [FormPair](FormPair.lean) — The two disjoint product intervals for antipodal runs
- [FormRail](FormRail.lean) — Starting the alternating path at the complex unit
- [FormRound](FormRound.lean) — A disjoint cross interval prevents a complete internal orbit
- [FormSeparate](FormSeparate.lean) — The two power runs are internally simple and disjoint
- [FormSign](FormSign.lean) — Squaring separates all relevant powers up to sign
- [FormSlot](FormSlot.lean) — Numbering the vertices along a two-direction path
- [FormSplit](FormSplit.lean) — An explicit parametrization by two disjoint runs
- [FormThree](FormThree.lean) — A common budget for the three label intervals
- [FormWalk](FormWalk.lean) — Even and reversed odd positions are runs of the same rotation
- [FourEquiv](FourEquiv.lean) — Exactly two affine classes of the full four-polygon models

### G

- [GateChart](GateChart.lean) — A stereographic test for adjacency of chord labels
- [GateCounts](GateCounts.lean) — Explicit multiplicities in both affine models
- [GateExtract](GateExtract.lean) — Adjacent slopes become exposed extreme labels
- [GateIndices](GateIndices.lean) — Counting endpoints in a fixed sum of two truncated intervals
- [GateInside](GateInside.lean) — Recovering same-run partners from a direction label
- [GateLocus](GateLocus.lean) — Exact index tests for a prescribed loss
- [GateMatch](GateMatch.lean) — Endpoint multiplicities are intrinsic to the normalized labels
- [GateMiddle](GateMiddle.lean) — Tight endpoint counts of the paired runs
- [GateOpposite](GateOpposite.lean) — Excluding all antipodal label pairs for the double arc
- [GateOrder](GateOrder.lean) — The selected product labels give exactly the first two slopes
- [GateParts](GateParts.lean) — Internal and cross partners have opposite signs
- [GatePeaks](GatePeaks.lean) — The endpoints of every tight pair lie in a constant list
- [GateRealize](GateRealize.lean) — Every exposed pair can be realized by the first two slopes
- [GateReverse](GateReverse.lean) — Exchanging the extremal labels reverses the orientation
- [GateSetup](GateSetup.lean) — Putting the chosen first label at the pole of a slope chart
- [GateShortlist](GateShortlist.lean) — Constant-size candidate lists for the tight local condition
- [GateSide](GateSide.lean) — Adjacency is symmetric and antipodal endpoints are obstructed
- [GateSingle](GateSingle.lean) — At most four possible neighbours for a full single run
- [GateSlope](GateSlope.lean) — A separating affine chart ranking the pole first
- [GateSwap](GateSwap.lean) — Splitting a tally into contributions from the two signs
- [GateTwin](GateTwin.lean) — At most six labels before enforcing adjacency

### J

- [JamisonAngles](JamisonAngles.lean) — Exact angular parameters of all exceptional affine classes
- [JamisonBlocks](JamisonBlocks.lean) — Two window lengths and a local hypothesis on selected directions
- [JamisonBoundary](JamisonBoundary.lean) — Boundary obstructions for two adjacent directions
- [JamisonClasses](JamisonClasses.lean) — Complete affine invariants and automorphisms of the exceptional runs
- [JamisonCompletion](JamisonCompletion.lean) — Canonical completion and the sharp three-halves problem
- [JamisonLayers](JamisonLayers.lean) — The exact spectrum of enclosing orders on an ellipse and local stability
- [JamisonLinear](JamisonLinear.lean) — A linear range for Jamison's few-directions conjecture
- [JamisonNeighbors](JamisonNeighbors.lean) — Recognizing affine regular polygons from adjacent direction counts
- [JamisonPaths](JamisonPaths.lean) — A two-thirds range for the few-directions problem
- [JamisonShapes](JamisonShapes.lean) — Shape classification under the strict two-slope inequality
- [JamisonSpectrum](JamisonSpectrum.lean) — Two neighbouring slopes and the minimum enclosing polygon order
- [JamisonTests](JamisonTests.lean) — An intrinsic test for two neighbouring directions on an ellipse
- [JamisonTurnDensity](JamisonTurnDensity.lean) — Low turn density imply conic concentration and rigidity
- [JetAdmission](JetAdmission.lean) — Testing whether an external point reuses the directions
- [JetBoundary](JetBoundary.lean) — A point with only one missing direction is extreme
- [JetBridge](JetBridge.lean) — A missing direction between opposite sides of a fan
- [JetColumns](JetColumns.lean) — Every realized direction misses at most twice the deficit
- [JetConsequences](JetConsequences.lean) — Sharp examples, and geometric forms of the remaining obstruction
- [JetCouple](JetCouple.lean) — Every two individually admissible extensions coexist at small deficit
- [JetFill](JetFill.lean) — All or few clean incidences from an external point
- [JetInsert](JetInsert.lean) — A coordinate-free extension criterion
- [JetJoint](JetJoint.lean) — Simultaneous extension and uniqueness of the largest completion
- [JetMaximum](JetMaximum.lean) — The largest completion and a bound on its size
- [JetNodes](JetNodes.lean) — Crossings of dual lines and a vanishing criterion
- [JetOdd](JetOdd.lean) — Odd powers cancel at every direction
- [JetOverlap](JetOverlap.lean) — Gluing two realizations with many common labels
- [JetPair](JetPair.lean) — Opposite values at a crossing
- [JetProbe](JetProbe.lean) — Interpolation on every auxiliary line by divided differences
- [JetProjection](JetProjection.lean) — Projection moments below the strict three-halves threshold
- [JetQuotient](JetQuotient.lean) — Affine factors and bounded divided differences
- [JetRays](JetRays.lean) — The missing directions at a point
- [JetRigid](JetRigid.lean) — The rigidity problem is equivalent to finding one more point
- [JetStep](JetStep.lean) — Dividing out an anchor in a compatible family
- [JetWeights](JetWeights.lean) — A real-rooted polynomial at every label
- [Joint](Joint.lean) — Sharp concentration for the union using only cross directions

### L

- [LinearCentre](LinearCentre.lean) — Adding the centre to an even polygon or to a one-point deletion
- [LoomArc](LoomArc.lean) — `faced_ray`, `watching`, `watching_density`
- [LoomArms](LoomArms.lean) — `localBefore`, `arm`, `arm_attaining`
- [LoomBends](LoomBends.lean) — `comp_mono`, `crossing_cut`, `guard_at`
- [LoomBroad](LoomBroad.lean) — `blockRate`, `pen`, `Broad`
- [LoomChains](LoomChains.lean) — `meeting_compose`, `faced_compose`, `faced_ne`
- [LoomColors](LoomColors.lean) — `coloredBefore`, `cArm`, `cArm_attaining`
- [LoomDensity](LoomDensity.lean) — `event_sum`, `charged`, `turnCost`
- [LoomGates](LoomGates.lean) — `clip`, `in_clip`, `lineGraph`
- [LoomInside](LoomInside.lean) — `inside`, `inside_span`, `inside_hull`
- [LoomOne](LoomOne.lean) — `OneScreen`, `one_screen_count`, `one_screen_sum`
- [LoomOpen](LoomOpen.lean) — `OpenBlock`, `make_open_block`, `seed`
- [LoomPartners](LoomPartners.lean) — `lonely`, `lonely_enclosed`, `partners`
- [LoomPay](LoomPay.lean) — `width`, `Sized`, `Sized.pos`
- [LoomReverse](LoomReverse.lean) — `reverse_team`, `reverse_ray`, `contact`
- [LoomRibbon](LoomRibbon.lean) — `view`, `Ribbon`, `weaker`
- [LoomScreen](LoomScreen.lean) — `guardCost`, `Screen`, `scene`
- [LoomSlabs](LoomSlabs.lean) — `Span`, `span_clip`, `split_span`
- [LoomSparse](LoomSparse.lean) — `make_broad`, `Chief`, `Enclosed`
- [LoomSpeed](LoomSpeed.lean) — `move_step`, `displacement`, `speed`
- [LoomSurvey](LoomSurvey.lean) — `bars`, `Survey`, `part_bar`
- [LoomTint](LoomTint.lean) — `stroke`, `in_stroke`, `marks`
- [LoomTotals](LoomTotals.lean) — `bright`, `picked_le`, `in_bright`
- [LoomTraffic](LoomTraffic.lean) — `cost`, `keep`, `good`
- [LoomWhole](LoomWhole.lean) — `still.mono`, `faced`, `gain_full`
- [LoomWindow](LoomWindow.lean) — `safe`, `safe_sub`, `safe_still`

### P

- [PencilAll](PencilAll.lean) — A positive fifth power of shared motions at almost every ordered pair
- [PencilBudget](PencilBudget.lean) — Aggregated normalized supports for all slopes and large blocks
- [PencilEnergy](PencilEnergy.lean) — An upper bound for rows with few large images
- [PencilFiber](PencilFiber.lean) — Controlling label multiplicity by the two fixed directions
- [PencilGrid](PencilGrid.lean) — A uniform incidence count for ordered graphs determined by three points
- [PencilImages](PencilImages.lean) — Counting distinct first-point images by matching a row
- [PencilLabels](PencilLabels.lean) — Real slopes and the graph associated to a triangle with one observation direction
- [PencilMatch](PencilMatch.lean) — From repeated canonical observation points to a single real homothety
- [PencilPanel](PencilPanel.lean) — Canonical observation points and their line occupancy
- [PencilRank](PencilRank.lean) — Small and large consecutive blocks of actual directions
- [PencilRecord](PencilRecord.lean) — A common normalization of observation sets from parallel initial sides
- [PencilRows](PencilRows.lean) — Using both ends of a small block to record all observers
- [PencilShape](PencilShape.lean) — A fractional graph determined by three samples
- [PencilSharp](PencilSharp.lean) — A necessary motion condition for counterexamples below the sharp threshold
- [PencilSwap](PencilSwap.lean) — Symmetry and affine invariance of the motion image count
- [PencilThreshold](PencilThreshold.lean) — A fifth-root threshold from the normalized grid bound
- [PencilTotal](PencilTotal.lean) — An elementary fourteenth-power upper bound for the number of extendible slope triples
- [PetalArithmetic](PetalArithmetic.lean) — Removing the auxiliary deletion parameter
- [PetalBuild](PetalBuild.lean) — Every admissible finite order and arbitrary vertex deletions
- [PetalCut](PetalCut.lean) — An adjacent pair meets every complete orbit of labels
- [PetalDensity](PetalDensity.lean) — Deleting fewer than half a layer preserves every direction
- [PetalDepth](PetalDepth.lean) — No backward string can visit a completed layer twice
- [PetalDivides](PetalDivides.lean) — Arithmetic restrictions on the containing order
- [PetalFront](PetalFront.lean) — Each missing predecessor of a full orbit costs a whole layer
- [PetalGeometry](PetalGeometry.lean) — Passing from the coset run to a set of regular polygons
- [PetalOrders](PetalOrders.lean) — The least containing polygon order survives arbitrary deletions
- [PetalParameters](PetalParameters.lean) — The odd divisor and the depth of the completed set
- [PetalPeriod](PetalPeriod.lean) — The number of missing vertices after completing the periods
- [PetalRun](PetalRun.lean) — One starting layer gives a single complete run, with no cyclic remainder
- [PetalSample](PetalSample.lean) — Fixed direction counts for every pattern of deletions
- [PetalScene](PetalScene.lean) — Applying the run and depth arguments to an adjacent pair on an ellipse
- [PetalSize](PetalSize.lean) — Product coordinates of layers and their exact cardinalities
- [PetalStability](PetalStability.lean) — A quantitative stability statement with an exact deletion count
- [PetalWidth](PetalWidth.lean) — Sizes of runs of full regular polygons

### R

- [RimSpectrumCases](RimSpectrumCases.lean) — The two exceptional families and a converse to the principal conic criterion
- [RimSpectrumEllipse](RimSpectrumEllipse.lean) — Two circular layers above the sharp threshold
- [RimSpectrumEndpoint](RimSpectrumEndpoint.lean) — Equality forces two complete perpendicular polygons and the centre
- [RimSpectrumLimit](RimSpectrumLimit.lean) — The precise sequential obstruction to a uniform classification
- [RimSpectrumThreshold](RimSpectrumThreshold.lean) — The exact first obstruction and every direction count in the critical band
- [RimSpectrumUniform](RimSpectrumUniform.lean) — Equivalence between the nonexistence of escaping samples and the full uniform classification

### S

- [SectorConic](SectorConic.lean) — A rigidity threshold from one rectangle
- [SectorDensity](SectorDensity.lean) — Coverage of point pairs by full conic intersections
- [SectorGain](SectorGain.lean) — Conic concentration in a rectangular array
- [SectorHeavy](SectorHeavy.lean) — `hit`, `load`, `loaded`
- [SectorInterval](SectorInterval.lean) — `row_rectangle`
- [SectorMass](SectorMass.lean) — The eleven-sevenths threshold using many conics
- [SectorRecord](SectorRecord.lean) — `enumerate_team`, `ray_tick`, `short_count`
- [SectorRectangle](SectorRectangle.lean) — Counting clean crossings and extracting a complete rectangle
- [SectorRows](SectorRows.lean) — Ordered teams and monotone crossing times
- [SectorShifts](SectorShifts.lean) — Changes of side across successive crossing intervals
- [SectorTeams](SectorTeams.lean) — The two classes without changes of side
- [SpinApart](SpinApart.lean) — Completeness when the two holes are not antipodes
- [SpinBalance](SpinBalance.lean) — Recognizing the sole possible symmetry in the original affine plane
- [SpinBare](SpinBare.lean) — The two directions with at most one unmatched point each
- [SpinBoundary](SpinBoundary.lean) — Pulling the chords of a circle back to the original slope order
- [SpinCatalogue](SpinCatalogue.lean) — Exact spectrum of four parameters in the strict range
- [SpinCenter](SpinCenter.lean) — A possible center is excluded by two consecutive large matchings
- [SpinChain](SpinChain.lean) — Pairs across a gap in the projection order
- [SpinChoose](SpinChoose.lean) — Prescribing the two-direction deficit in a dense polygon
- [SpinClose](SpinClose.lean) — Antipodal completion covers the entire difference group
- [SpinComplete](SpinComplete.lean) — Every gap occurs when both columns together miss only two endpoints
- [SpinContinue](SpinContinue.lean) — Geometric motion from two alternative chord positions
- [SpinCount](SpinCount.lean) — The order of the orbit in the presence of two reflections
- [SpinCrossing](SpinCrossing.lean) — A two-element fiber still permits the next difference
- [SpinCutCount](SpinCutCount.lean) — The number of runs cannot exceed one plus the number of deletions
- [SpinDiagonal](SpinDiagonal.lean) — Savings when one square already occurs as a chord
- [SpinDisk](SpinDisk.lean) — Completing the circular part to a single regular polygon
- [SpinDivisor](SpinDivisor.lean) — The admissible polygon orders are the multiples of the smallest one
- [SpinDrift](SpinDrift.lean) — A finite invariant orbit cannot support a strict change at every step
- [SpinEllipse](SpinEllipse.lean) — Two adjacent directions test an arbitrary subset of an ellipse
- [SpinEmbed](SpinEmbed.lean) — Restricting to a rotated subset preserves the first slopes
- [SpinEnds](SpinEnds.lean) — An extreme in the intermediate order is unmatched at one of the two slopes
- [SpinExact](SpinExact.lean) — With at most one hole in each direction all diagonals occur
- [SpinExtend](SpinExtend.lean) — Bounds with no loss when every squared point occurs as a chord
- [SpinExtension](SpinExtension.lean) — Recovering the enclosing polygon and its full direction order
- [SpinFill](SpinFill.lean) — Consecutive reflections and the lower bound for an absent diagonal
- [SpinForward](SpinForward.lean) — Orient each adjacent pair in the intermediate order
- [SpinFour](SpinFour.lean) — The four ends are forced if any square is missing
- [SpinFrame](SpinFrame.lean) — The direction coordinate induced by the normalization to a circle
- [SpinFull](SpinFull.lean) — Equality at each adjacent pair for a set with as many directions as points
- [SpinGenerator](SpinGenerator.lean) — The quotient of consecutive root labels generates the polygon
- [SpinHeight](SpinHeight.lean) — A strict change of cotangent away from an empty interval of directions
- [SpinIsland](SpinIsland.lean) — A singleton orbit cannot coexist with any antipodal pair
- [SpinIsolate](SpinIsolate.lean) — At the even boundary only a centrally symmetric set can escape
- [SpinLimit](SpinLimit.lean) — Adjacent chosen vertices force at least the ambient polygon order
- [SpinMany](SpinMany.lean) — A criterion using the actual difference multiplicities
- [SpinMiss](SpinMiss.lean) — The unbalanced case with one complete reflection
- [SpinOpposite](SpinOpposite.lean) — Two short arcs related by central symmetry
- [SpinOrbit](SpinOrbit.lean) — An adjacent pair of nearly full directions forces a finite subgroup
- [SpinOrder](SpinOrder.lean) — First directions in any coordinate system without vertical pairs
- [SpinOrders](SpinOrders.lean) — All finite minimum orders at more covered endpoints than directions
- [SpinOrient](SpinOrient.lean) — Aligning a prescribed pair of successive chord labels
- [SpinPaired](SpinPaired.lean) — An absent square on the boundary has both antipodal owners
- [SpinParity](SpinParity.lean) — Unmatched points have the parity of the whole set
- [SpinPenalty](SpinPenalty.lean) — Counting losses of a reflection on the circular part
- [SpinPeriod](SpinPeriod.lean) — A complete translate of the difference set appears among the chord directions
- [SpinRegion](SpinRegion.lean) — A neighbouring pair drawn from dense regions of the sweep
- [SpinRetain](SpinRetain.lean) — Retaining vertices of the full projection path
- [SpinReverse](SpinReverse.lean) — Reversing the orientation and bounding a hole in a complete pair
- [SpinRim](SpinRim.lean) — Missing squares lie among the four possible ends
- [SpinScale](SpinScale.lean) — A coordinate system for all subsets of a doubled polygon
- [SpinSelect](SpinSelect.lean) — Realizing every possible number of runs in a line of seats
- [SpinShift](SpinShift.lean) — Large reflection matchings force periods of the difference set
- [SpinShort](SpinShort.lean) — Adjacent matchings in an arc of consecutive powers
- [SpinSingle](SpinSingle.lean) — One missing partner on either side does not block the sweep
- [SpinSymmetric](SpinSymmetric.lean) — A symmetric set needs an even polygon in every affine position
- [SpinThird](SpinThird.lean) — The three representations case with one exception
- [SpinTrack](SpinTrack.lean) — Which difference classes can pass the two successive reflections
- [SpinTrial](SpinTrial.lean) — A common test for boundary examples on a regular polygon
- [SpinTwinCodes](SpinTwinCodes.lean) — The within-arc and cross-arc directions are disjoint
- [SpinTwinRows](SpinTwinRows.lean) — An antipodal endpoint pair accounts for both unmatched points
- [SpinTwins](SpinTwins.lean) — Attaining the second boundary for every large enough even order
- [SpinWide](SpinWide.lean) — Using all products leaves no loss for fixed points
- [SpinWrap](SpinWrap.lean) — At least two unmatched endpoints across the cut in the slope order

### T

- [TenthLinear](TenthLinear.lean) — The sharp number of exceptions with a convex subset of order n^(7/10)
- [TenthTransfer](TenthTransfer.lean) — Reusing the structural results after extracting a convex third
- [Third](Third.lean) — Conic extraction and the six-point problem at the two-thirds scale
- [ThirdBipartite](ThirdBipartite.lean) — Directions from a convex set to an arbitrary second set
- [ThirdBound](ThirdBound.lean) — An explicit energy inequality with an arbitrary set of observers
- [ThirdCover](ThirdCover.lean) — Disjoint conic subsets covering all but a prescribed number of points
- [TypeConjugate](TypeConjugate.lean) — Affine symmetries are preserved under a change of coordinates
- [TypeCount](TypeCount.lean) — Affine symmetry counts of the two exceptional types
- [TypeFixed](TypeFixed.lean) — Only the origin of the run and its reversal may be fixed as sets
- [TypeFour](TypeFour.lean) — The stabilizer of the two equal runs has order four
- [TypeInverse](TypeInverse.lean) — Inverse steps are related by reflection
- [TypeMotion](TypeMotion.lean) — The reflection of a single run and the four motions of equal arcs
- [TypeOdd](TypeOdd.lean) — The unmatched endpoint kills every nonidentity symmetry
- [TypePower](TypePower.lean) — Recovering the step from an affine equivalence after taking powers
- [TypeReal](TypeReal.lean) — One real number distinguishes affine classes within each family
- [TypeRotate](TypeRotate.lean) — Recovering the step of a rotated run
- [TypeSign](TypeSign.lean) — Changing the sign of the paired step preserves the affine class
- [TypeSquare](TypeSquare.lean) — The square of the paired run remembers the full unsigned arc
- [TypeSteps](TypeSteps.lean) — A progression of distinct indices in a short interval has step one
- [TypeUnique](TypeUnique.lean) — Affine classification by the step, up to the unavoidable signs

### W

- [WireAdjacent](WireAdjacent.lean) — Adjacent directions yield consecutive vertices on one fixed branch
- [WireAfter](WireAfter.lean) — Preserving all earlier direction ranks
- [WireAperture](WireAperture.lean) — Short intervals certify individual points on a long path
- [WireArms](WireArms.lean) — The two paths through one crossing have the same conic
- [WireBarrier](WireBarrier.lean) — A comparison principle for positive second-order differences
- [WireBlend](WireBlend.lean) — Exchanging the two projections in the fast growth case
- [WireBlockModel](WireBlockModel.lean) — Sharpness for a single long block of the smallest directions
- [WireBoard](WireBoard.lean) — Endpoint columns in a horizontal sweep
- [WireBranch](WireBranch.lean) — A single sweep branch containing a monotone path segment
- [WireBudget](WireBudget.lean) — Applying the local theorem to a bound on the total number of slopes
- [WireCert](WireCert.lean) — Compatibility of certificates obtained from the two observers
- [WireCheap](WireCheap.lean) — Discarding bars whose rank variation or initial multiplicity is large
- [WireClip](WireClip.lean) — Deleting one polygon vertex keeps the direction set unchanged
- [WireCollide](WireCollide.lean) — Two paths through an edge and a filled strip
- [WireCompare](WireCompare.lean) — One of two interval tests succeeds for each pair of compatible edges
- [WireCorridor](WireCorridor.lean) — Edges passing near a target rank at an intermediate column
- [WireCube](WireCube.lean) — Choosing the path length at the cube-root scale
- [WireDepart](WireDepart.lean) — Counting windows crossing one of the protected angles
- [WireEnlarge](WireEnlarge.lean) — A large complete trace absorbs every point except a bounded number
- [WireExchange](WireExchange.lean) — Reversing a certified pair while keeping its time in the prescribed set
- [WireExtend](WireExtend.lean) — A prefix of rich directions followed by all directions to exceptional pairs
- [WireExtract](WireExtract.lean) — Selecting one long segment suitable for the sweep
- [WireFacing](WireFacing.lean) — Orienting a window by the change in projected gaps
- [WireFar](WireFar.lean) — Adjoining antipodal pairs with slopes beyond a prescribed cutoff
- [WireFlood](WireFlood.lean) — Positive gaps and a filled strip on every internal window
- [WireFraction](WireFraction.lean) — A conic forced by any large collection of locally well-covered directions
- [WireGuard](WireGuard.lean) — Protecting the branch along the whole intervening angular interval
- [WireLanes](WireLanes.lean) — Ranks of sixteen consecutive partners at the last crossing
- [WireLayers](WireLayers.lean) — Summing the marked incidences and the heavy conic tail
- [WireLengths](WireLengths.lean) — Counting edges by the number of nearby columns they visit
- [WireLevel](WireLevel.lean) — Projection at the exact slope of a swap
- [WireLighted](WireLighted.lean) — Every long secure run lights almost all of its partner vertices
- [WireLinear](WireLinear.lean) — A positive fraction of missing directions
- [WireLitCover](WireLitCover.lean) — Covering a positive fraction of all pairs by marked vertices
- [WireLoad](WireLoad.lean) — Total certified pairs and the two types of loss
- [WireLong](WireLong.lean) — A single projection for an entire run of partners
- [WireMarked](WireMarked.lean) — An incidence bound for conics with many marked points
- [WireMotion](WireMotion.lean) — Motion of a branch between the two endpoint columns
- [WireNarrow](WireNarrow.lean) — Scanning a moving interval of ranks along each retained edge
- [WireNearby](WireNearby.lean) — The short bars have few possible right endpoints
- [WireOutline](WireOutline.lean) — The original polygon gives the unique largest conic trace
- [WirePack](WirePack.lean) — A packing in which each point-time pair occurs at most once
- [WirePaint](WirePaint.lean) — A directed edge of a given color determines its conic
- [WireParam](WireParam.lean) — Reconstructing the second point of a pencil throughout an interval
- [WireParity](WireParity.lean) — The construction for both parities of the total number of points
- [WirePaths](WirePaths.lean) — Long paths with recurrence, a single branch, and filled local strips
- [WirePencil](WirePencil.lean) — Rational parametrization by the slope through a path origin
- [WirePiece](WirePiece.lean) — Long intervals on which four quadratic signs are fixed
- [WirePool](WirePool.lean) — Enough starts remain after removing large conics
- [WireProtected](WireProtected.lean) — Counting entire runs with one common final projection
- [WireQuiet](WireQuiet.lean) — Bounding defects on translations of an arbitrary set of starting times
- [WireRail](WireRail.lean) — Two fixed branches per conic and edges between consecutive vertices
- [WireRegions](WireRegions.lean) — A local condition implying an absolute bound on deletions
- [WireRepeat](WireRepeat.lean) — Charging repeated edges to the exceptional positions of fixed projections
- [WireRetain](WireRetain.lean) — Keeping many edges with bounded variation, depth and multiplicity
- [WireRoutes](WireRoutes.lean) — Consecutive partners form a path on the conic with a fixed parallel shift
- [WireRuler](WireRuler.lean) — Arranging normalized projections along one real parameter
- [WireSafe](WireSafe.lean) — A linear loss bound for the strengthened local tests
- [WireSamples](WireSamples.lean) — Summing losses without requiring simultaneous success
- [WireScaled](WireScaled.lean) — An adjustable upper bound in terms of the largest trace
- [WireSeed](WireSeed.lean) — An even regular polygon with pairwise distinct abscissas
- [WireSelect](WireSelect.lean) — Selecting many disjoint edges on a single branch of each conic
- [WireSlide](WireSlide.lean) — Transfer parallel chords on a conic through two fixed points
- [WireSpan](WireSpan.lean) — The selected intervals of a branch have disjoint interiors
- [WireSpare](WireSpare.lean) — The original direction prefix remains almost completely occupied
- [WireSplit](WireSplit.lean) — Balancing long and short retained edges
- [WireSquare](WireSquare.lean) — The packing bound forces a large conic
- [WireSteady](WireSteady.lean) — Few windows with a reversal of the first or second differences
- [WireStencil](WireStencil.lean) — Reading the two wings of a 194-point window
- [WireStrip](WireStrip.lean) — No outside point in the projected interval
- [WireSurvey](WireSurvey.lean) — A sweep of distinct conics with selected consecutive edges
- [WireTieCost](WireTieCost.lean) — Number of paths at the height of an endpoint
- [WireTrace](WireTrace.lean) — A single scalar recurrence for all projections of a path
- [WireTraffic](WireTraffic.lean) — A uniform bound for all bars visiting one column
- [WireTransfer](WireTransfer.lean) — Transferring marks between overlapping windows
- [WireUnits](WireUnits.lean) — Normalizing the heights without changing the filled interval
- [WireWeight](WireWeight.lean) — Counting ties at starts of selected edges
- [WireWindow](WireWindow.lean) — A filled window with monotone gaps supplies a mark
- [WireWing](WireWing.lean) — Positive one-sided gaps in a normalized projection
- [WireWronskian](WireWronskian.lean) — At most one sign change in a scalar solution relative to a positive solution

<!-- Generated by scripts/proof_index.py -->
