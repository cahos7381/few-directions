# Lean proof index

Start with the [Cartesian definitions](Directions/Mantle27LiteralStatement.lean) and [strict theorem](Directions/JamisonLiteral.lean). The [classification guide](CLASSIFICATION.md) explains the wider interval.

[Directions.lean](Directions.lean) imports 2,438 local modules transitively. The table counts each entry point itself and its local imports once. It excludes Mathlib and the root file.

| Entry point | Modules |
| --- | ---: |
| [Strict rigidity and sharpness](Directions/JamisonLiteral.lean) | 2,036 |
| [Classification up to a fixed ratio](Directions/JamisonEscapeClassification.lean) | 2,431 |
| Shared by both | 2,029 |
| Needed in addition to the strict proof | 402 |

## All modules

The links omit the common prefix `Directions.`. The [source notes](THIRD_PARTY.md) describe the vendored proofs. Run `python scripts/proof_index.py` to check this list.

[A](#a) · [B](#b) · [C](#c) · [D](#d) · [E](#e) · [F](#f) · [G](#g) · [H](#h) · [I](#i) · [J](#j) · [K](#k) · [L](#l) · [M](#m) · [N](#n) · [O](#o) · [P](#p) · [Q](#q) · [R](#r) · [S](#s) · [T](#t) · [U](#u) · [V](#v) · [W](#w) · [Vendor](#vendor)

### A

[ActualFold](Directions/ActualFold.lean) · [Affine](Directions/Affine.lean) · [AllModels](Directions/AllModels.lean) · [Alternating](Directions/Alternating.lean) · [Alternatives](Directions/Alternatives.lean) · [Amplify](Directions/Amplify.lean)

[Apex](Directions/Apex.lean) · [ApexAxis](Directions/ApexAxis.lean) · [ApexCount](Directions/ApexCount.lean) · [ApexRigid](Directions/ApexRigid.lean) · [Approximation](Directions/Approximation.lean) · [Arbitrary](Directions/Arbitrary.lean)

[ArcSwitch](Directions/ArcSwitch.lean) · [Atom](Directions/Atom.lean) · [AxialHole](Directions/AxialHole.lean) · [AxisNormal](Directions/AxisNormal.lean)

### B

[BandGapAbsoluteArc](Directions/BandGapAbsoluteArc.lean) · [BandGapAbsoluteCompact](Directions/BandGapAbsoluteCompact.lean) · [BandGapAbsoluteControl](Directions/BandGapAbsoluteControl.lean) · [BandGapAbsoluteCover](Directions/BandGapAbsoluteCover.lean) · [BandGapAbsoluteExtract](Directions/BandGapAbsoluteExtract.lean) · [BandGapAbsoluteFlat](Directions/BandGapAbsoluteFlat.lean)

[BandGapAbsoluteMass](Directions/BandGapAbsoluteMass.lean) · [BandGapAbsolutePair](Directions/BandGapAbsolutePair.lean) · [BandGapAbsoluteRational](Directions/BandGapAbsoluteRational.lean) · [BandGapAbsoluteReduction](Directions/BandGapAbsoluteReduction.lean) · [BandGapAbsoluteTurn](Directions/BandGapAbsoluteTurn.lean) · [BandGapAngularActive](Directions/BandGapAngularActive.lean)

[BandGapAngularAffine](Directions/BandGapAngularAffine.lean) · [BandGapAngularBase](Directions/BandGapAngularBase.lean) · [BandGapAngularCluster](Directions/BandGapAngularCluster.lean) · [BandGapAngularCompact](Directions/BandGapAngularCompact.lean) · [BandGapAngularCompare](Directions/BandGapAngularCompare.lean) · [BandGapAngularControl](Directions/BandGapAngularControl.lean)

[BandGapAngularCut](Directions/BandGapAngularCut.lean) · [BandGapAngularExtension](Directions/BandGapAngularExtension.lean) · [BandGapAngularExtract](Directions/BandGapAngularExtract.lean) · [BandGapAngularFan](Directions/BandGapAngularFan.lean) · [BandGapAngularLimit](Directions/BandGapAngularLimit.lean) · [BandGapAngularPair](Directions/BandGapAngularPair.lean)

[BandGapAngularPart](Directions/BandGapAngularPart.lean) · [BandGapAngularRatio](Directions/BandGapAngularRatio.lean) · [BandGapAngularScale](Directions/BandGapAngularScale.lean) · [BandGapAngularTest](Directions/BandGapAngularTest.lean) · [BandGapAngularView](Directions/BandGapAngularView.lean) · [BandGapArcLimit](Directions/BandGapArcLimit.lean)

[BandGapAtomAligned](Directions/BandGapAtomAligned.lean) · [BandGapAtomCapacity](Directions/BandGapAtomCapacity.lean) · [BandGapAtomColors](Directions/BandGapAtomColors.lean) · [BandGapAtomDecoder](Directions/BandGapAtomDecoder.lean) · [BandGapAtomFinite](Directions/BandGapAtomFinite.lean) · [BandGapAtomGraph](Directions/BandGapAtomGraph.lean)

[BandGapAtomLine](Directions/BandGapAtomLine.lean) · [BandGapAtomLocal](Directions/BandGapAtomLocal.lean) · [BandGapAtomMass](Directions/BandGapAtomMass.lean) · [BandGapAtomMoments](Directions/BandGapAtomMoments.lean) · [BandGapAtomNear](Directions/BandGapAtomNear.lean) · [BandGapAtomPoint](Directions/BandGapAtomPoint.lean)

[BandGapAtomPower](Directions/BandGapAtomPower.lean) · [BandGapAtomPure](Directions/BandGapAtomPure.lean) · [BandGapAtomRays](Directions/BandGapAtomRays.lean) · [BandGapAtomScale](Directions/BandGapAtomScale.lean) · [BandGapAtomSeparate](Directions/BandGapAtomSeparate.lean) · [BandGapAtomSites](Directions/BandGapAtomSites.lean)

[BandGapAtomSparse](Directions/BandGapAtomSparse.lean) · [BandGapAtomWeighted](Directions/BandGapAtomWeighted.lean) · [BandGapBalanceControlled](Directions/BandGapBalanceControlled.lean) · [BandGapBalanceCount](Directions/BandGapBalanceCount.lean) · [BandGapBalanceDense](Directions/BandGapBalanceDense.lean) · [BandGapBalanceFlat](Directions/BandGapBalanceFlat.lean)

[BandGapBalanceGroup](Directions/BandGapBalanceGroup.lean) · [BandGapBalanceInterpolate](Directions/BandGapBalanceInterpolate.lean) · [BandGapBalanceLinear](Directions/BandGapBalanceLinear.lean) · [BandGapBalancePower](Directions/BandGapBalancePower.lean) · [BandGapBalanceShare](Directions/BandGapBalanceShare.lean) · [BandGapBalanceSigned](Directions/BandGapBalanceSigned.lean)

[BandGapBalanceStep](Directions/BandGapBalanceStep.lean) · [BandGapBalanceSwap](Directions/BandGapBalanceSwap.lean) · [BandGapBalanceWindows](Directions/BandGapBalanceWindows.lean) · [BandGapBuckets](Directions/BandGapBuckets.lean) · [BandGapCauchyIncrement](Directions/BandGapCauchyIncrement.lean) · [BandGapCauchyIterate](Directions/BandGapCauchyIterate.lean)

[BandGapCauchyKernel](Directions/BandGapCauchyKernel.lean) · [BandGapCauchyLimit](Directions/BandGapCauchyLimit.lean) · [BandGapCauchyLog](Directions/BandGapCauchyLog.lean) · [BandGapCauchyMinimum](Directions/BandGapCauchyMinimum.lean) · [BandGapCauchyNear](Directions/BandGapCauchyNear.lean) · [BandGapCauchyScale](Directions/BandGapCauchyScale.lean)

[BandGapCauchyShell](Directions/BandGapCauchyShell.lean) · [BandGapCauchyTail](Directions/BandGapCauchyTail.lean) · [BandGapCharge](Directions/BandGapCharge.lean) · [BandGapChartActive](Directions/BandGapChartActive.lean) · [BandGapChartBound](Directions/BandGapChartBound.lean) · [BandGapChartControl](Directions/BandGapChartControl.lean)

[BandGapChartExtract](Directions/BandGapChartExtract.lean) · [BandGapCloudAxes](Directions/BandGapCloudAxes.lean) · [BandGapCloudCenter](Directions/BandGapCloudCenter.lean) · [BandGapCloudCompact](Directions/BandGapCloudCompact.lean) · [BandGapCloudCounter](Directions/BandGapCloudCounter.lean) · [BandGapCloudExtract](Directions/BandGapCloudExtract.lean)

[BandGapCloudLimit](Directions/BandGapCloudLimit.lean) · [BandGapCloudNormal](Directions/BandGapCloudNormal.lean) · [BandGapCloudProjection](Directions/BandGapCloudProjection.lean) · [BandGapCloudReduction](Directions/BandGapCloudReduction.lean) · [BandGapCloudResidual](Directions/BandGapCloudResidual.lean) · [BandGapCloudSample](Directions/BandGapCloudSample.lean)

[BandGapCloudSharp](Directions/BandGapCloudSharp.lean) · [BandGapCloudTail](Directions/BandGapCloudTail.lean) · [BandGapCloudWitness](Directions/BandGapCloudWitness.lean) · [BandGapCluster](Directions/BandGapCluster.lean) · [BandGapCompareBounds](Directions/BandGapCompareBounds.lean) · [BandGapCompareContinuity](Directions/BandGapCompareContinuity.lean)

[BandGapCompareDouble](Directions/BandGapCompareDouble.lean) · [BandGapCompareEnvelope](Directions/BandGapCompareEnvelope.lean) · [BandGapCompareError](Directions/BandGapCompareError.lean) · [BandGapCompareFlat](Directions/BandGapCompareFlat.lean) · [BandGapCompareFloor](Directions/BandGapCompareFloor.lean) · [BandGapCompareLower](Directions/BandGapCompareLower.lean)

[BandGapCompareOscillation](Directions/BandGapCompareOscillation.lean) · [BandGapComparePositive](Directions/BandGapComparePositive.lean) · [BandGapCompareReflect](Directions/BandGapCompareReflect.lean) · [BandGapCompareSigned](Directions/BandGapCompareSigned.lean) · [BandGapCompareSqueeze](Directions/BandGapCompareSqueeze.lean) · [BandGapCompareStable](Directions/BandGapCompareStable.lean)

[BandGapCompareTest](Directions/BandGapCompareTest.lean) · [BandGapCover](Directions/BandGapCover.lean) · [BandGapDifferentiateJoint](Directions/BandGapDifferentiateJoint.lean) · [BandGapDifferentiateObserver](Directions/BandGapDifferentiateObserver.lean) · [BandGapDifferentiateProduct](Directions/BandGapDifferentiateProduct.lean) · [BandGapDifferentiateRational](Directions/BandGapDifferentiateRational.lean)

[BandGapDifferentiateReady](Directions/BandGapDifferentiateReady.lean) · [BandGapDifferentiateRight](Directions/BandGapDifferentiateRight.lean) · [BandGapDifferentiateSide](Directions/BandGapDifferentiateSide.lean) · [BandGapDifferentiateTest](Directions/BandGapDifferentiateTest.lean) · [BandGapDifferentiateWeight](Directions/BandGapDifferentiateWeight.lean) · [BandGapEnergy](Directions/BandGapEnergy.lean)

[BandGapEstimate](Directions/BandGapEstimate.lean) · [BandGapExponent](Directions/BandGapExponent.lean) · [BandGapForm](Directions/BandGapForm.lean) · [BandGapGap](Directions/BandGapGap.lean) · [BandGapGeometric](Directions/BandGapGeometric.lean) · [BandGapGroup](Directions/BandGapGroup.lean)

[BandGapGrowth](Directions/BandGapGrowth.lean) · [BandGapJensenBound](Directions/BandGapJensenBound.lean) · [BandGapJensenCompare](Directions/BandGapJensenCompare.lean) · [BandGapJensenContact](Directions/BandGapJensenContact.lean) · [BandGapJensenControl](Directions/BandGapJensenControl.lean) · [BandGapJensenDerivative](Directions/BandGapJensenDerivative.lean)

[BandGapJensenDomination](Directions/BandGapJensenDomination.lean) · [BandGapJensenExcess](Directions/BandGapJensenExcess.lean) · [BandGapJensenFubini](Directions/BandGapJensenFubini.lean) · [BandGapJensenGain](Directions/BandGapJensenGain.lean) · [BandGapJensenLayer](Directions/BandGapJensenLayer.lean) · [BandGapJensenPoint](Directions/BandGapJensenPoint.lean)

[BandGapJensenRatio](Directions/BandGapJensenRatio.lean) · [BandGapKernelBall](Directions/BandGapKernelBall.lean) · [BandGapKernelBasic](Directions/BandGapKernelBasic.lean) · [BandGapKernelBudget](Directions/BandGapKernelBudget.lean) · [BandGapKernelCircle](Directions/BandGapKernelCircle.lean) · [BandGapKernelCoarse](Directions/BandGapKernelCoarse.lean)

[BandGapKernelCompact](Directions/BandGapKernelCompact.lean) · [BandGapKernelCone](Directions/BandGapKernelCone.lean) · [BandGapKernelEdges](Directions/BandGapKernelEdges.lean) · [BandGapKernelFit](Directions/BandGapKernelFit.lean) · [BandGapKernelIsotropic](Directions/BandGapKernelIsotropic.lean) · [BandGapKernelLimit](Directions/BandGapKernelLimit.lean)

[BandGapKernelLinear](Directions/BandGapKernelLinear.lean) · [BandGapKernelLipschitz](Directions/BandGapKernelLipschitz.lean) · [BandGapKernelMargin](Directions/BandGapKernelMargin.lean) · [BandGapKernelMirror](Directions/BandGapKernelMirror.lean) · [BandGapKernelMoment](Directions/BandGapKernelMoment.lean) · [BandGapKernelObstruction](Directions/BandGapKernelObstruction.lean)

[BandGapKernelPair](Directions/BandGapKernelPair.lean) · [BandGapKernelPower](Directions/BandGapKernelPower.lean) · [BandGapKernelProject](Directions/BandGapKernelProject.lean) · [BandGapKernelResidual](Directions/BandGapKernelResidual.lean) · [BandGapKernelScale](Directions/BandGapKernelScale.lean) · [BandGapKernelSlack](Directions/BandGapKernelSlack.lean)

[BandGapKernelSum](Directions/BandGapKernelSum.lean) · [BandGapKernelSupport](Directions/BandGapKernelSupport.lean) · [BandGapKernelTangent](Directions/BandGapKernelTangent.lean) · [BandGapKernelTent](Directions/BandGapKernelTent.lean) · [BandGapKernelTest](Directions/BandGapKernelTest.lean) · [BandGapLaplaceHat](Directions/BandGapLaplaceHat.lean)

[BandGapLaplaceLayer](Directions/BandGapLaplaceLayer.lean) · [BandGapLaplaceLocal](Directions/BandGapLaplaceLocal.lean) · [BandGapLaplaceMass](Directions/BandGapLaplaceMass.lean) · [BandGapLaplaceProduct](Directions/BandGapLaplaceProduct.lean) · [BandGapLaplaceWindow](Directions/BandGapLaplaceWindow.lean) · [BandGapLengthCarried](Directions/BandGapLengthCarried.lean)

[BandGapLengthCloud](Directions/BandGapLengthCloud.lean) · [BandGapLengthCover](Directions/BandGapLengthCover.lean) · [BandGapLengthDiameter](Directions/BandGapLengthDiameter.lean) · [BandGapLengthDiffuse](Directions/BandGapLengthDiffuse.lean) · [BandGapLengthHausdorff](Directions/BandGapLengthHausdorff.lean) · [BandGapLengthInfinite](Directions/BandGapLengthInfinite.lean)

[BandGapLengthProject](Directions/BandGapLengthProject.lean) · [BandGapLengthReduction](Directions/BandGapLengthReduction.lean) · [BandGapLengthSigma](Directions/BandGapLengthSigma.lean) · [BandGapLocal](Directions/BandGapLocal.lean) · [BandGapLoss](Directions/BandGapLoss.lean) · [BandGapMargin](Directions/BandGapMargin.lean)

[BandGapMassGlobal](Directions/BandGapMassGlobal.lean) · [BandGapMassLocal](Directions/BandGapMassLocal.lean) · [BandGapMassRegion](Directions/BandGapMassRegion.lean) · [BandGapMetric](Directions/BandGapMetric.lean) · [BandGapOuterBox](Directions/BandGapOuterBox.lean) · [BandGapOuterIntegral](Directions/BandGapOuterIntegral.lean)

[BandGapOuterIntegrated](Directions/BandGapOuterIntegrated.lean) · [BandGapOuterLimit](Directions/BandGapOuterLimit.lean) · [BandGapOuterLocal](Directions/BandGapOuterLocal.lean) · [BandGapOuterMajor](Directions/BandGapOuterMajor.lean) · [BandGapOuterShell](Directions/BandGapOuterShell.lean) · [BandGapPower](Directions/BandGapPower.lean)

[BandGapProduce](Directions/BandGapProduce.lean) · [BandGapProjectionClosed](Directions/BandGapProjectionClosed.lean) · [BandGapProjectionCover](Directions/BandGapProjectionCover.lean) · [BandGapProjectionEstimate](Directions/BandGapProjectionEstimate.lean) · [BandGapProjectionExtra](Directions/BandGapProjectionExtra.lean) · [BandGapProjectionGood](Directions/BandGapProjectionGood.lean)

[BandGapProjectionLong](Directions/BandGapProjectionLong.lean) · [BandGapProjectionMate](Directions/BandGapProjectionMate.lean) · [BandGapProjectionNull](Directions/BandGapProjectionNull.lean) · [BandGapProjectionRows](Directions/BandGapProjectionRows.lean) · [BandGapProjectionShort](Directions/BandGapProjectionShort.lean) · [BandGapProjectionSplit](Directions/BandGapProjectionSplit.lean)

[BandGapProjectionTail](Directions/BandGapProjectionTail.lean) · [BandGapQuantileClean](Directions/BandGapQuantileClean.lean) · [BandGapQuantileCut](Directions/BandGapQuantileCut.lean) · [BandGapQuantileExistence](Directions/BandGapQuantileExistence.lean) · [BandGapQuantileGraph](Directions/BandGapQuantileGraph.lean) · [BandGapQuantileKernel](Directions/BandGapQuantileKernel.lean)

[BandGapQuantileMeasurable](Directions/BandGapQuantileMeasurable.lean) · [BandGapQuantileOrder](Directions/BandGapQuantileOrder.lean) · [BandGapQuantileRectangle](Directions/BandGapQuantileRectangle.lean) · [BandGapQuantileSample](Directions/BandGapQuantileSample.lean) · [BandGapQuantileSlopes](Directions/BandGapQuantileSlopes.lean) · [BandGapQuantileUnique](Directions/BandGapQuantileUnique.lean)

[BandGapQuantileValue](Directions/BandGapQuantileValue.lean) · [BandGapRadiusBound](Directions/BandGapRadiusBound.lean) · [BandGapRadiusFan](Directions/BandGapRadiusFan.lean) · [BandGapRadiusMass](Directions/BandGapRadiusMass.lean) · [BandGapRadiusNarrow](Directions/BandGapRadiusNarrow.lean) · [BandGapRadiusSequence](Directions/BandGapRadiusSequence.lean)

[BandGapRadiusSupport](Directions/BandGapRadiusSupport.lean) · [BandGapRadiusVariance](Directions/BandGapRadiusVariance.lean) · [BandGapRadiusWide](Directions/BandGapRadiusWide.lean) · [BandGapSelect](Directions/BandGapSelect.lean) · [BandGapSightAbsolute](Directions/BandGapSightAbsolute.lean) · [BandGapSightBall](Directions/BandGapSightBall.lean)

[BandGapSightBand](Directions/BandGapSightBand.lean) · [BandGapSightDiffuse](Directions/BandGapSightDiffuse.lean) · [BandGapSightFactor](Directions/BandGapSightFactor.lean) · [BandGapSightFlatWindow](Directions/BandGapSightFlatWindow.lean) · [BandGapSightLine](Directions/BandGapSightLine.lean) · [BandGapSightNear](Directions/BandGapSightNear.lean)

[BandGapSightPick](Directions/BandGapSightPick.lean) · [BandGapSightSecond](Directions/BandGapSightSecond.lean) · [BandGapSightSide](Directions/BandGapSightSide.lean) · [BandGapSightStrip](Directions/BandGapSightStrip.lean) · [BandGapSightStripBound](Directions/BandGapSightStripBound.lean) · [BandGapSightWindow](Directions/BandGapSightWindow.lean)

[BandGapSingle](Directions/BandGapSingle.lean) · [BandGapSlide](Directions/BandGapSlide.lean) · [BandGapSlopesAtoms](Directions/BandGapSlopesAtoms.lean) · [BandGapSlopesExchange](Directions/BandGapSlopesExchange.lean) · [BandGapSlopesLaw](Directions/BandGapSlopesLaw.lean) · [BandGapSlopesLine](Directions/BandGapSlopesLine.lean)

[BandGapSlopesMarginal](Directions/BandGapSlopesMarginal.lean) · [BandGapSlopesNear](Directions/BandGapSlopesNear.lean) · [BandGapSlopesNormal](Directions/BandGapSlopesNormal.lean) · [BandGapSlopesRational](Directions/BandGapSlopesRational.lean) · [BandGapSlopesRectangle](Directions/BandGapSlopesRectangle.lean) · [BandGapSlopesTarget](Directions/BandGapSlopesTarget.lean)

[BandGapSlopesTransfer](Directions/BandGapSlopesTransfer.lean) · [BandGapSmoothPartial](Directions/BandGapSmoothPartial.lean) · [BandGapSmoothPositive](Directions/BandGapSmoothPositive.lean) · [BandGapSmoothSquare](Directions/BandGapSmoothSquare.lean) · [BandGapStrip](Directions/BandGapStrip.lean) · [BandGapSurfaceContinuity](Directions/BandGapSurfaceContinuity.lean)

[BandGapSurfaceData](Directions/BandGapSurfaceData.lean) · [BandGapSurfaceLevel](Directions/BandGapSurfaceLevel.lean) · [BandGapSurfaceLift](Directions/BandGapSurfaceLift.lean) · [BandGapSurfacePower](Directions/BandGapSurfacePower.lean) · [BandGapSurfaceProject](Directions/BandGapSurfaceProject.lean) · [BandGapSurfaceRegular](Directions/BandGapSurfaceRegular.lean)

[BandGapSystem](Directions/BandGapSystem.lean) · [BandGapTangentApprox](Directions/BandGapTangentApprox.lean) · [BandGapTangentAtomless](Directions/BandGapTangentAtomless.lean) · [BandGapTangentAtoms](Directions/BandGapTangentAtoms.lean) · [BandGapTangentAverage](Directions/BandGapTangentAverage.lean) · [BandGapTangentCarrier](Directions/BandGapTangentCarrier.lean)

[BandGapTangentChart](Directions/BandGapTangentChart.lean) · [BandGapTangentCount](Directions/BandGapTangentCount.lean) · [BandGapTangentCuts](Directions/BandGapTangentCuts.lean) · [BandGapTangentDistance](Directions/BandGapTangentDistance.lean) · [BandGapTangentIsolated](Directions/BandGapTangentIsolated.lean) · [BandGapTangentLaw](Directions/BandGapTangentLaw.lean)

[BandGapTangentLawReverse](Directions/BandGapTangentLawReverse.lean) · [BandGapTangentLines](Directions/BandGapTangentLines.lean) · [BandGapTangentMates](Directions/BandGapTangentMates.lean) · [BandGapTangentMesh](Directions/BandGapTangentMesh.lean) · [BandGapTangentNonline](Directions/BandGapTangentNonline.lean) · [BandGapTangentObservable](Directions/BandGapTangentObservable.lean)

[BandGapTangentPower](Directions/BandGapTangentPower.lean) · [BandGapTangentPredict](Directions/BandGapTangentPredict.lean) · [BandGapTangentProduct](Directions/BandGapTangentProduct.lean) · [BandGapTangentReturn](Directions/BandGapTangentReturn.lean) · [BandGapTangentSmall](Directions/BandGapTangentSmall.lean) · [BandGapTangentStable](Directions/BandGapTangentStable.lean)

[BandGapTangentTiles](Directions/BandGapTangentTiles.lean) · [BandGapTangentTransfer](Directions/BandGapTangentTransfer.lean) · [BandGapUpperContent](Directions/BandGapUpperContent.lean) · [BandGapUpperCover](Directions/BandGapUpperCover.lean) · [BandGapUpperLength](Directions/BandGapUpperLength.lean) · [BandGapUpperTransfer](Directions/BandGapUpperTransfer.lean)

[BandGapVariableBound](Directions/BandGapVariableBound.lean) · [BandGapVariableCompare](Directions/BandGapVariableCompare.lean) · [BandGapVariableData](Directions/BandGapVariableData.lean) · [BandGapVariableDistance](Directions/BandGapVariableDistance.lean) · [BandGapVariableFar](Directions/BandGapVariableFar.lean) · [BandGapVariableIntegral](Directions/BandGapVariableIntegral.lean)

[BandGapVariableKernel](Directions/BandGapVariableKernel.lean) · [BandGapVariableLocal](Directions/BandGapVariableLocal.lean) · [BandGapVariableSize](Directions/BandGapVariableSize.lean) · [BandGapVariableSmall](Directions/BandGapVariableSmall.lean) · [BandGapVariation](Directions/BandGapVariation.lean) · [BandGapWindows](Directions/BandGapWindows.lean)

[BaryBase](Directions/BaryBase.lean) · [BaryBudget](Directions/BaryBudget.lean) · [BaryCommon](Directions/BaryCommon.lean) · [BaryCover](Directions/BaryCover.lean) · [BaryFirst](Directions/BaryFirst.lean) · [BaryMean](Directions/BaryMean.lean)

[BaryProducts](Directions/BaryProducts.lean) · [BarySingle](Directions/BarySingle.lean) · [BarySurvival](Directions/BarySurvival.lean) · [BaryTriple](Directions/BaryTriple.lean) · [Basic](Directions/Basic.lean) · [BearingCharge](Directions/BearingCharge.lean)

[BearingChargeLimit](Directions/BearingChargeLimit.lean) · [BearingCubic](Directions/BearingCubic.lean) · [BearingExternal](Directions/BearingExternal.lean) · [BearingForm](Directions/BearingForm.lean) · [BearingKernel](Directions/BearingKernel.lean) · [BearingLimit](Directions/BearingLimit.lean)

[BearingMoving](Directions/BearingMoving.lean) · [BearingPairs](Directions/BearingPairs.lean) · [BearingSigned](Directions/BearingSigned.lean) · [BladeChange](Directions/BladeChange.lean) · [BladeExact](Directions/BladeExact.lean) · [BladeKernel](Directions/BladeKernel.lean)

[BladeQuadratic](Directions/BladeQuadratic.lean) · [BladeResidue](Directions/BladeResidue.lean) · [BladeRows](Directions/BladeRows.lean) · [Boundary](Directions/Boundary.lean) · [BoundaryClosed](Directions/BoundaryClosed.lean) · [BoundaryFormula](Directions/BoundaryFormula.lean)

[BoundaryList](Directions/BoundaryList.lean) · [BranchDiscount](Directions/BranchDiscount.lean) · [BranchEllipse](Directions/BranchEllipse.lean) · [Branches](Directions/Branches.lean) · [BranchInvolution](Directions/BranchInvolution.lean) · [BranchPivot](Directions/BranchPivot.lean)

[BranchQuotient](Directions/BranchQuotient.lean) · [Breeze28Axis](Directions/Breeze28Axis.lean) · [Breeze28Chief](Directions/Breeze28Chief.lean) · [Breeze28Forms](Directions/Breeze28Forms.lean) · [Breeze28Frequency](Directions/Breeze28Frequency.lean) · [Breeze28Margin](Directions/Breeze28Margin.lean)

[Breeze28Pencils](Directions/Breeze28Pencils.lean) · [Breeze28Setting](Directions/Breeze28Setting.lean) · [Buckets](Directions/Buckets.lean) · [Burnside](Directions/Burnside.lean)

### C

[CanopyCenter](Directions/CanopyCenter.lean) · [CanopyDecisions](Directions/CanopyDecisions.lean) · [CanopyDegree](Directions/CanopyDegree.lean) · [CanopyExtract](Directions/CanopyExtract.lean) · [CanopyLevels](Directions/CanopyLevels.lean) · [CanopyMargin](Directions/CanopyMargin.lean)

[CanopyPeak](Directions/CanopyPeak.lean) · [CanopyPlateau](Directions/CanopyPlateau.lean) · [CanopyRigidity](Directions/CanopyRigidity.lean) · [CanopyRoof](Directions/CanopyRoof.lean) · [CanopyScale](Directions/CanopyScale.lean) · [CanopySmall](Directions/CanopySmall.lean)

[CanopyTrial](Directions/CanopyTrial.lean) · [CanopyUnit](Directions/CanopyUnit.lean) · [CanopyWeight](Directions/CanopyWeight.lean) · [CapHigh](Directions/CapHigh.lean) · [CapRank](Directions/CapRank.lean) · [Caps](Directions/Caps.lean)

[CapTangent](Directions/CapTangent.lean) · [CentralRowsAttain](Directions/CentralRowsAttain.lean) · [CentralRowsCapacity](Directions/CentralRowsCapacity.lean) · [CentralRowsClasses](Directions/CentralRowsClasses.lean) · [CentralRowsClosed](Directions/CentralRowsClosed.lean) · [CentralRowsCommon](Directions/CentralRowsCommon.lean)

[CentralRowsCost](Directions/CentralRowsCost.lean) · [CentralRowsMixed](Directions/CentralRowsMixed.lean) · [CentralRowsModel](Directions/CentralRowsModel.lean) · [CentralRowsPack](Directions/CentralRowsPack.lean) · [CentralRowsRadial](Directions/CentralRowsRadial.lean) · [CentralRowsRotate](Directions/CentralRowsRotate.lean)

[CentralRowsShape](Directions/CentralRowsShape.lean) · [CentralRowsShift](Directions/CentralRowsShift.lean) · [CentralRowsSize](Directions/CentralRowsSize.lean) · [CentralRowsSparse](Directions/CentralRowsSparse.lean) · [CentralRowsTwice](Directions/CentralRowsTwice.lean) · [Centre](Directions/Centre.lean)

[Chain](Directions/Chain.lean) · [ChargeArc](Directions/ChargeArc.lean) · [ChargeBlocks](Directions/ChargeBlocks.lean) · [ChargeChart](Directions/ChargeChart.lean) · [ChargeCross](Directions/ChargeCross.lean) · [ChargeFans](Directions/ChargeFans.lean)

[ChargeObstruction](Directions/ChargeObstruction.lean) · [ChargePartition](Directions/ChargePartition.lean) · [ChargeRays](Directions/ChargeRays.lean) · [ChargeReal](Directions/ChargeReal.lean) · [ChargeReduction](Directions/ChargeReduction.lean) · [ChargeSpokes](Directions/ChargeSpokes.lean)

[ChargeWeighted](Directions/ChargeWeighted.lean) · [Chart](Directions/Chart.lean) · [ChordBoundFrequency](Directions/ChordBoundFrequency.lean) · [ChordBoundLaw](Directions/ChordBoundLaw.lean) · [ChordBoundLayer](Directions/ChordBoundLayer.lean) · [ChordBoundLayers](Directions/ChordBoundLayers.lean)

[ChordBoundModels](Directions/ChordBoundModels.lean) · [ChordBoundSigns](Directions/ChordBoundSigns.lean) · [ChordBoundTorsion](Directions/ChordBoundTorsion.lean) · [ChordFourCoordinates](Directions/ChordFourCoordinates.lean) · [ChordFourEdges](Directions/ChordFourEdges.lean) · [ChordFourLaw](Directions/ChordFourLaw.lean)

[ChordFourPairs](Directions/ChordFourPairs.lean) · [ChordFourPartition](Directions/ChordFourPartition.lean) · [ChordFourUnordered](Directions/ChordFourUnordered.lean) · [ChordMapAlternatives](Directions/ChordMapAlternatives.lean) · [ChordMapCircleTest](Directions/ChordMapCircleTest.lean) · [ChordMapCount](Directions/ChordMapCount.lean)

[ChordMapDeletion](Directions/ChordMapDeletion.lean) · [ChordMapDichotomy](Directions/ChordMapDichotomy.lean) · [ChordMapFibres](Directions/ChordMapFibres.lean) · [ChordMapFrame](Directions/ChordMapFrame.lean) · [ChordMapLayer](Directions/ChordMapLayer.lean) · [ChordMapLinear](Directions/ChordMapLinear.lean)

[ChordMapMinimum](Directions/ChordMapMinimum.lean) · [ChordMapMultiset](Directions/ChordMapMultiset.lean) · [ChordMapOrigin](Directions/ChordMapOrigin.lean) · [ChordMapPatterns](Directions/ChordMapPatterns.lean) · [ChordMapPolygon](Directions/ChordMapPolygon.lean) · [ChordMapQuadratic](Directions/ChordMapQuadratic.lean)

[ChordMapQuartic](Directions/ChordMapQuartic.lean) · [ChordMapRadius](Directions/ChordMapRadius.lean) · [ChordMapReduction](Directions/ChordMapReduction.lean) · [ChordMapSeparated](Directions/ChordMapSeparated.lean) · [ChordUniformAntipodal](Directions/ChordUniformAntipodal.lean) · [ChordUniformCentred](Directions/ChordUniformCentred.lean)

[ChordUniformCoords](Directions/ChordUniformCoords.lean) · [ChordUniformEven](Directions/ChordUniformEven.lean) · [ChordUniformExact](Directions/ChordUniformExact.lean) · [ChordUniformFrequency](Directions/ChordUniformFrequency.lean) · [ChordUniformFrequencyLaw](Directions/ChordUniformFrequencyLaw.lean) · [ChordUniformOdd](Directions/ChordUniformOdd.lean)

[ChordUniformOddFrequency](Directions/ChordUniformOddFrequency.lean) · [ChordUniformOddLaw](Directions/ChordUniformOddLaw.lean) · [ChordUniformOddLayers](Directions/ChordUniformOddLayers.lean) · [ChordUniformParity](Directions/ChordUniformParity.lean) · [ChordUniformRestriction](Directions/ChordUniformRestriction.lean) · [ChordUniformRimLimit](Directions/ChordUniformRimLimit.lean)

[ChordUniformRimPhase](Directions/ChordUniformRimPhase.lean) · [ChordUniformSeparated](Directions/ChordUniformSeparated.lean) · [ChordUniformSeveral](Directions/ChordUniformSeveral.lean) · [ChordUniformThreeModels](Directions/ChordUniformThreeModels.lean) · [Circle](Directions/Circle.lean) · [CircleExceptions](Directions/CircleExceptions.lean)

[CircleGraph](Directions/CircleGraph.lean) · [CircleRange](Directions/CircleRange.lean) · [ClassSpectrum](Directions/ClassSpectrum.lean) · [Colours](Directions/Colours.lean) · [CompassAngle](Directions/CompassAngle.lean) · [CompassAxis](Directions/CompassAxis.lean)

[CompassBand](Directions/CompassBand.lean) · [CompassBoth](Directions/CompassBoth.lean) · [CompassBound](Directions/CompassBound.lean) · [CompassCenter](Directions/CompassCenter.lean) · [CompassChoose](Directions/CompassChoose.lean) · [CompassClasses](Directions/CompassClasses.lean)

[CompassCos](Directions/CompassCos.lean) · [CompassDistinct](Directions/CompassDistinct.lean) · [CompassEven](Directions/CompassEven.lean) · [CompassFar](Directions/CompassFar.lean) · [CompassFold](Directions/CompassFold.lean) · [CompassHeight](Directions/CompassHeight.lean)

[CompassLow](Directions/CompassLow.lean) · [CompassMirror](Directions/CompassMirror.lean) · [CompassNarrow](Directions/CompassNarrow.lean) · [CompassOdd](Directions/CompassOdd.lean) · [CompassOuter](Directions/CompassOuter.lean) · [CompassParity](Directions/CompassParity.lean)

[CompassReal](Directions/CompassReal.lean) · [CompassReturn](Directions/CompassReturn.lean) · [CompassShort](Directions/CompassShort.lean) · [CompassSingle](Directions/CompassSingle.lean) · [CompassStrip](Directions/CompassStrip.lean) · [CompassSuffice](Directions/CompassSuffice.lean)

[CompassWindow](Directions/CompassWindow.lean) · [CompassWing](Directions/CompassWing.lean) · [CompleteLifts](Directions/CompleteLifts.lean) · [CompleteObs](Directions/CompleteObs.lean) · [CompleteObsAdjoin](Directions/CompleteObsAdjoin.lean) · [CompleteObsAll](Directions/CompleteObsAll.lean)

[CompleteObsAnchor](Directions/CompleteObsAnchor.lean) · [CompleteObsCode](Directions/CompleteObsCode.lean) · [CompleteObsColumn](Directions/CompleteObsColumn.lean) · [CompleteObsDensity](Directions/CompleteObsDensity.lean) · [CompleteObsExceptions](Directions/CompleteObsExceptions.lean) · [CompleteObsIntersections](Directions/CompleteObsIntersections.lean)

[CompleteObsInverse](Directions/CompleteObsInverse.lean) · [CompleteObsLoss](Directions/CompleteObsLoss.lean) · [CompleteObsModel](Directions/CompleteObsModel.lean) · [CompleteObsOdd](Directions/CompleteObsOdd.lean) · [CompleteObsOrbit](Directions/CompleteObsOrbit.lean) · [CompleteObsOrbits](Directions/CompleteObsOrbits.lean)

[CompleteObsPalette](Directions/CompleteObsPalette.lean) · [CompleteObsPoint](Directions/CompleteObsPoint.lean) · [CompleteObsProducts](Directions/CompleteObsProducts.lean) · [CompleteObsSelect](Directions/CompleteObsSelect.lean) · [CompleteObsStage](Directions/CompleteObsStage.lean) · [CompleteObsTransport](Directions/CompleteObsTransport.lean)

[CompleteObsUnion](Directions/CompleteObsUnion.lean) · [Concentration](Directions/Concentration.lean) · [Concurrency](Directions/Concurrency.lean) · [Conic](Directions/Conic.lean) · [ConicPull](Directions/ConicPull.lean) · [ConvexSpectrum](Directions/ConvexSpectrum.lean)

[ConvexTriangle](Directions/ConvexTriangle.lean) · [Coordinates](Directions/Coordinates.lean) · [Core](Directions/Core.lean) · [Cosets](Directions/Cosets.lean) · [Count](Directions/Count.lean) · [CountAll](Directions/CountAll.lean)

[Counterexample](Directions/Counterexample.lean) · [Cycles](Directions/Cycles.lean) · [Cyclic](Directions/Cyclic.lean)

### D

[Deletions](Directions/Deletions.lean) · [DeltaLengthGreen](Directions/DeltaLengthGreen.lean) · [Dense](Directions/Dense.lean) · [DenseBoundary](Directions/DenseBoundary.lean) · [DenseRows](Directions/DenseRows.lean) · [DilationBalance](Directions/DilationBalance.lean)

[DilationCenter](Directions/DilationCenter.lean) · [DilationCodegree](Directions/DilationCodegree.lean) · [DilationCount](Directions/DilationCount.lean) · [DilationEnergy](Directions/DilationEnergy.lean) · [DilationGraph](Directions/DilationGraph.lean) · [DilationLayer](Directions/DilationLayer.lean)

[DilationLight](Directions/DilationLight.lean) · [DilationMap](Directions/DilationMap.lean) · [DilationMidpoint](Directions/DilationMidpoint.lean) · [DilationMoment](Directions/DilationMoment.lean) · [DilationRelative](Directions/DilationRelative.lean) · [DilationSidon](Directions/DilationSidon.lean)

[DilationSplit](Directions/DilationSplit.lean) · [DivisorFormula](Directions/DivisorFormula.lean) · [DoubleFan](Directions/DoubleFan.lean) · [DuoBudget](Directions/DuoBudget.lean) · [DuoCommon](Directions/DuoCommon.lean) · [DuoPalette](Directions/DuoPalette.lean)

[DuoProducts](Directions/DuoProducts.lean) · [DuoScale](Directions/DuoScale.lean) · [DuoSharp](Directions/DuoSharp.lean) · [DuoVertex](Directions/DuoVertex.lean)

### E

[EffectiveColours](Directions/EffectiveColours.lean) · [Ellipse](Directions/Ellipse.lean) · [EndpointCount](Directions/EndpointCount.lean) · [Energy](Directions/Energy.lean) · [Escape28](Directions/Escape28.lean) · [Escape28Add](Directions/Escape28Add.lean)

[Escape28Angles](Directions/Escape28Angles.lean) · [Escape28Arcs](Directions/Escape28Arcs.lean) · [Escape28Atom](Directions/Escape28Atom.lean) · [Escape28Chain](Directions/Escape28Chain.lean) · [Escape28ChainsCross](Directions/Escape28ChainsCross.lean) · [Escape28Close](Directions/Escape28Close.lean)

[Escape28Cloud](Directions/Escape28Cloud.lean) · [Escape28Compact](Directions/Escape28Compact.lean) · [Escape28Cone](Directions/Escape28Cone.lean) · [Escape28DensePack](Directions/Escape28DensePack.lean) · [Escape28Energy](Directions/Escape28Energy.lean) · [Escape28Entropy](Directions/Escape28Entropy.lean)

[Escape28Fixed](Directions/Escape28Fixed.lean) · [Escape28Incidence](Directions/Escape28Incidence.lean) · [Escape28Keep](Directions/Escape28Keep.lean) · [Escape28Layers](Directions/Escape28Layers.lean) · [Escape28Linear](Directions/Escape28Linear.lean) · [Escape28Log](Directions/Escape28Log.lean)

[Escape28Moves](Directions/Escape28Moves.lean) · [Escape28Observers](Directions/Escape28Observers.lean) · [Escape28One](Directions/Escape28One.lean) · [Escape28Pack](Directions/Escape28Pack.lean) · [Escape28Potential](Directions/Escape28Potential.lean) · [Escape28Radius](Directions/Escape28Radius.lean)

[Escape28Rare](Directions/Escape28Rare.lean) · [Escape28Rates](Directions/Escape28Rates.lean) · [Escape28Reps](Directions/Escape28Reps.lean) · [Escape28Rich](Directions/Escape28Rich.lean) · [Escape28Rotation](Directions/Escape28Rotation.lean) · [Escape28Rows](Directions/Escape28Rows.lean)

[Escape28Setting](Directions/Escape28Setting.lean) · [Escape28Slice](Directions/Escape28Slice.lean) · [Escape28Small](Directions/Escape28Small.lean) · [Escape28Sparse](Directions/Escape28Sparse.lean) · [Escape28Spread](Directions/Escape28Spread.lean) · [Escape28StripCount](Directions/Escape28StripCount.lean)

[Escape28Strips](Directions/Escape28Strips.lean) · [Escape28Strong](Directions/Escape28Strong.lean) · [Escape28Supply](Directions/Escape28Supply.lean) · [Escape28Tail](Directions/Escape28Tail.lean) · [Escape28Threshold](Directions/Escape28Threshold.lean) · [Escape28Tight](Directions/Escape28Tight.lean)

[Escape28Triangle](Directions/Escape28Triangle.lean) · [Escape28Trim](Directions/Escape28Trim.lean) · [Escape28Turn](Directions/Escape28Turn.lean) · [Escape28Weak](Directions/Escape28Weak.lean) · [Escape28Windows](Directions/Escape28Windows.lean) · [Escape28Witness](Directions/Escape28Witness.lean)

[EvenFour](Directions/EvenFour.lean) · [EvenFourCount](Directions/EvenFourCount.lean) · [EvenFourModel](Directions/EvenFourModel.lean) · [EvenOddClasses](Directions/EvenOddClasses.lean) · [Exceptions](Directions/Exceptions.lean) · [Explicit](Directions/Explicit.lean)

[Exterior](Directions/Exterior.lean) · [ExtraRowsArrange](Directions/ExtraRowsArrange.lean) · [ExtraRowsBasis](Directions/ExtraRowsBasis.lean) · [ExtraRowsBudget](Directions/ExtraRowsBudget.lean) · [ExtraRowsCap](Directions/ExtraRowsCap.lean) · [ExtraRowsCharge](Directions/ExtraRowsCharge.lean)

[ExtraRowsChoose](Directions/ExtraRowsChoose.lean) · [ExtraRowsDense](Directions/ExtraRowsDense.lean) · [ExtraRowsEmbed](Directions/ExtraRowsEmbed.lean) · [ExtraRowsMixed](Directions/ExtraRowsMixed.lean) · [ExtraRowsPaint](Directions/ExtraRowsPaint.lean) · [ExtraRowsParallel](Directions/ExtraRowsParallel.lean)

[ExtraRowsPile](Directions/ExtraRowsPile.lean) · [ExtraRowsPrice](Directions/ExtraRowsPrice.lean) · [ExtraRowsRound](Directions/ExtraRowsRound.lean) · [ExtraRowsSeed](Directions/ExtraRowsSeed.lean) · [ExtraRowsStack](Directions/ExtraRowsStack.lean) · [ExtremalCounts](Directions/ExtremalCounts.lean)

### F

[FamilyCard](Directions/FamilyCard.lean) · [Fan](Directions/Fan.lean) · [FanBound](Directions/FanBound.lean) · [FarTangent](Directions/FarTangent.lean) · [FeketeBlocks](Directions/FeketeBlocks.lean) · [FeketeColumns](Directions/FeketeColumns.lean)

[FeketeCost](Directions/FeketeCost.lean) · [FeketeCut](Directions/FeketeCut.lean) · [FeketeExchange](Directions/FeketeExchange.lean) · [FeketeFields](Directions/FeketeFields.lean) · [FeketeLift](Directions/FeketeLift.lean) · [FeketeMaximum](Directions/FeketeMaximum.lean)

[FeketeMotion](Directions/FeketeMotion.lean) · [FeketeOvershoot](Directions/FeketeOvershoot.lean) · [FeketeRates](Directions/FeketeRates.lean) · [FeketeRatio](Directions/FeketeRatio.lean) · [FeketeScales](Directions/FeketeScales.lean) · [FeketeScreen](Directions/FeketeScreen.lean)

[FeketeSupport](Directions/FeketeSupport.lean) · [FeketeWindow](Directions/FeketeWindow.lean) · [Fibres](Directions/Fibres.lean) · [Filling](Directions/Filling.lean) · [FiniteImage](Directions/FiniteImage.lean) · [FiniteOdd](Directions/FiniteOdd.lean)

[Five](Directions/Five.lean) · [FiveTriangles](Directions/FiveTriangles.lean) · [FixedClassCount](Directions/FixedClassCount.lean) · [FixedSpectrum](Directions/FixedSpectrum.lean) · [FormBands](Directions/FormBands.lean) · [FormBarrier](Directions/FormBarrier.lean)

[FormCases](Directions/FormCases.lean) · [FormColors](Directions/FormColors.lean) · [FormDisjoint](Directions/FormDisjoint.lean) · [FormDistinct](Directions/FormDistinct.lean) · [FormEnds](Directions/FormEnds.lean) · [FormEven](Directions/FormEven.lean)

[FormFlip](Directions/FormFlip.lean) · [FormForce](Directions/FormForce.lean) · [FormGap](Directions/FormGap.lean) · [FormMerge](Directions/FormMerge.lean) · [FormModel](Directions/FormModel.lean) · [FormNormal](Directions/FormNormal.lean)

[FormOffset](Directions/FormOffset.lean) · [FormOne](Directions/FormOne.lean) · [FormOverlap](Directions/FormOverlap.lean) · [FormPair](Directions/FormPair.lean) · [FormRail](Directions/FormRail.lean) · [FormRound](Directions/FormRound.lean)

[FormSeparate](Directions/FormSeparate.lean) · [FormSign](Directions/FormSign.lean) · [FormSlot](Directions/FormSlot.lean) · [FormSplit](Directions/FormSplit.lean) · [FormThree](Directions/FormThree.lean) · [FormWalk](Directions/FormWalk.lean)

[FourDensity](Directions/FourDensity.lean) · [FourEquiv](Directions/FourEquiv.lean) · [FourGeometry](Directions/FourGeometry.lean) · [FourNecessary](Directions/FourNecessary.lean) · [FourPhases](Directions/FourPhases.lean) · [Fragment](Directions/Fragment.lean)

[FreePoles](Directions/FreePoles.lean) · [Fresh](Directions/Fresh.lean) · [FrostCloud](Directions/FrostCloud.lean) · [FrostCounts](Directions/FrostCounts.lean) · [FrostEnergy](Directions/FrostEnergy.lean) · [FrostFinite](Directions/FrostFinite.lean)

[FrostJacobian](Directions/FrostJacobian.lean) · [FrostLayer](Directions/FrostLayer.lean) · [FrostPotential](Directions/FrostPotential.lean) · [FrostProjection](Directions/FrostProjection.lean) · [FrostSingle](Directions/FrostSingle.lean) · [FrostUniform](Directions/FrostUniform.lean)

[FullOverlap](Directions/FullOverlap.lean) · [FullSpectrum](Directions/FullSpectrum.lean)

### G

[GapFive](Directions/GapFive.lean) · [GapFour](Directions/GapFour.lean) · [GapRowsAdmissible](Directions/GapRowsAdmissible.lean) · [GapRowsAllowance](Directions/GapRowsAllowance.lean) · [GapRowsCommon](Directions/GapRowsCommon.lean) · [GapRowsExpand](Directions/GapRowsExpand.lean)

[GapRowsJoin](Directions/GapRowsJoin.lean) · [GapRowsLower](Directions/GapRowsLower.lean) · [GapRowsOrdinary](Directions/GapRowsOrdinary.lean) · [GapRowsPrime](Directions/GapRowsPrime.lean) · [GapRowsPuncture](Directions/GapRowsPuncture.lean) · [GapRowsRebase](Directions/GapRowsRebase.lean)

[GapRowsSingle](Directions/GapRowsSingle.lean) · [GapRowsSquares](Directions/GapRowsSquares.lean) · [GapRowsStencil](Directions/GapRowsStencil.lean) · [GapRowsThree](Directions/GapRowsThree.lean) · [GapRowsTotal](Directions/GapRowsTotal.lean) · [GapRowsTwo](Directions/GapRowsTwo.lean)

[GapRowsUpper](Directions/GapRowsUpper.lean) · [GapSeven](Directions/GapSeven.lean) · [GapSix](Directions/GapSix.lean) · [GateChart](Directions/GateChart.lean) · [GateCounts](Directions/GateCounts.lean) · [GateExtract](Directions/GateExtract.lean)

[GateIndices](Directions/GateIndices.lean) · [GateInside](Directions/GateInside.lean) · [GateLocus](Directions/GateLocus.lean) · [GateMatch](Directions/GateMatch.lean) · [GateMiddle](Directions/GateMiddle.lean) · [GateOpposite](Directions/GateOpposite.lean)

[GateOrder](Directions/GateOrder.lean) · [GateParts](Directions/GateParts.lean) · [GatePeaks](Directions/GatePeaks.lean) · [GateRealize](Directions/GateRealize.lean) · [GateReverse](Directions/GateReverse.lean) · [GateSetup](Directions/GateSetup.lean)

[GateShortlist](Directions/GateShortlist.lean) · [GateSide](Directions/GateSide.lean) · [GateSingle](Directions/GateSingle.lean) · [GateSlope](Directions/GateSlope.lean) · [GateSwap](Directions/GateSwap.lean) · [GateTwin](Directions/GateTwin.lean)

[GeometricIff](Directions/GeometricIff.lean) · [GraphFamily](Directions/GraphFamily.lean) · [Grid](Directions/Grid.lean) · [GridCircle](Directions/GridCircle.lean) · [GridCuts](Directions/GridCuts.lean) · [GridFans](Directions/GridFans.lean)

[GridHyper](Directions/GridHyper.lean) · [GridJoin](Directions/GridJoin.lean) · [GridOpen](Directions/GridOpen.lean) · [GridOpposite](Directions/GridOpposite.lean) · [GridPack](Directions/GridPack.lean) · [GridPara](Directions/GridPara.lean)

[GridSplit](Directions/GridSplit.lean) · [GridTwice](Directions/GridTwice.lean)

### H

[HalfExceptions](Directions/HalfExceptions.lean) · [HalfSpectrum](Directions/HalfSpectrum.lean) · [HarmonicViewAxes](Directions/HarmonicViewAxes.lean) · [HarmonicViewCayley](Directions/HarmonicViewCayley.lean) · [HarmonicViewCircle](Directions/HarmonicViewCircle.lean) · [HarmonicViewDensity](Directions/HarmonicViewDensity.lean)

[HarmonicViewDerivative](Directions/HarmonicViewDerivative.lean) · [HarmonicViewDisk](Directions/HarmonicViewDisk.lean) · [HarmonicViewEquilibrium](Directions/HarmonicViewEquilibrium.lean) · [HarmonicViewHollow](Directions/HarmonicViewHollow.lean) · [HarmonicViewIdentify](Directions/HarmonicViewIdentify.lean) · [HarmonicViewMinimum](Directions/HarmonicViewMinimum.lean)

[HarmonicViewMoments](Directions/HarmonicViewMoments.lean) · [HarmonicViewOuter](Directions/HarmonicViewOuter.lean) · [HarmonicViewVisibility](Directions/HarmonicViewVisibility.lean) · [HermiteAlong](Directions/HermiteAlong.lean) · [HermiteCharge](Directions/HermiteCharge.lean) · [HermiteFlow](Directions/HermiteFlow.lean)

[HermiteNode](Directions/HermiteNode.lean) · [HermiteSum](Directions/HermiteSum.lean) · [HermiteTransfer](Directions/HermiteTransfer.lean) · [HermiteTwin](Directions/HermiteTwin.lean) · [HermiteWidth](Directions/HermiteWidth.lean) · [HermiteWitness](Directions/HermiteWitness.lean)

[HiddenNormals](Directions/HiddenNormals.lean) · [HighEndpoint](Directions/HighEndpoint.lean) · [HingeCoefficients](Directions/HingeCoefficients.lean) · [HingeCover](Directions/HingeCover.lean) · [HingeTorsion](Directions/HingeTorsion.lean) · [Hull](Directions/Hull.lean)

[HullConcentrate](Directions/HullConcentrate.lean) · [HullCycle](Directions/HullCycle.lean) · [HullEdges](Directions/HullEdges.lean) · [HullEnergy](Directions/HullEnergy.lean) · [HullEstimate](Directions/HullEstimate.lean) · [HullExtract](Directions/HullExtract.lean)

[HullFive](Directions/HullFive.lean) · [HullFull](Directions/HullFull.lean) · [HullMatches](Directions/HullMatches.lean) · [HullOrder](Directions/HullOrder.lean) · [HullQuarter](Directions/HullQuarter.lean) · [HullRanks](Directions/HullRanks.lean)

[HullRigidity](Directions/HullRigidity.lean) · [HullSeven](Directions/HullSeven.lean) · [HullSpectrum](Directions/HullSpectrum.lean) · [HullWindows](Directions/HullWindows.lean) · [HyperAtom](Directions/HyperAtom.lean) · [Hyperbola](Directions/Hyperbola.lean)

[HyperSharp](Directions/HyperSharp.lean)

### I

[Interiors](Directions/Interiors.lean) · [Intersections](Directions/Intersections.lean)

### J

[Jamison](Directions/Jamison.lean) · [JamisonAffineChords](Directions/JamisonAffineChords.lean) · [JamisonAngles](Directions/JamisonAngles.lean) · [JamisonBandGapAngular](Directions/JamisonBandGapAngular.lean) · [JamisonBandGapCauchy](Directions/JamisonBandGapCauchy.lean) · [JamisonBandGapSmooth](Directions/JamisonBandGapSmooth.lean)

[JamisonBandGapSurface](Directions/JamisonBandGapSurface.lean) · [JamisonBandGapTangent](Directions/JamisonBandGapTangent.lean) · [JamisonBandGapUpper](Directions/JamisonBandGapUpper.lean) · [JamisonBandGapVariable](Directions/JamisonBandGapVariable.lean) · [JamisonBarycenter](Directions/JamisonBarycenter.lean) · [JamisonBiquad](Directions/JamisonBiquad.lean)

[JamisonBlocks](Directions/JamisonBlocks.lean) · [JamisonBoundary](Directions/JamisonBoundary.lean) · [JamisonCapacity](Directions/JamisonCapacity.lean) · [JamisonCentralTrace](Directions/JamisonCentralTrace.lean) · [JamisonChargedCut](Directions/JamisonChargedCut.lean) · [JamisonChord](Directions/JamisonChord.lean)

[JamisonClasses](Directions/JamisonClasses.lean) · [JamisonClusters](Directions/JamisonClusters.lean) · [JamisonCommonCenter](Directions/JamisonCommonCenter.lean) · [JamisonCompletion](Directions/JamisonCompletion.lean) · [JamisonComplexSections](Directions/JamisonComplexSections.lean) · [JamisonContinuousPencils](Directions/JamisonContinuousPencils.lean)

[JamisonCubicCenter](Directions/JamisonCubicCenter.lean) · [JamisonCubicGrowth](Directions/JamisonCubicGrowth.lean) · [JamisonDirectionFields](Directions/JamisonDirectionFields.lean) · [JamisonDiscGreen](Directions/JamisonDiscGreen.lean) · [JamisonDistanceBound](Directions/JamisonDistanceBound.lean) · [JamisonDistanceDichotomy](Directions/JamisonDistanceDichotomy.lean)

[JamisonDistanceFrequency](Directions/JamisonDistanceFrequency.lean) · [JamisonDistanceMinimum](Directions/JamisonDistanceMinimum.lean) · [JamisonEquilibrium](Directions/JamisonEquilibrium.lean) · [JamisonEscapeClassification](Directions/JamisonEscapeClassification.lean) · [JamisonExchangeLimit](Directions/JamisonExchangeLimit.lean) · [JamisonExplicitMargin](Directions/JamisonExplicitMargin.lean)

[JamisonFirstFailure](Directions/JamisonFirstFailure.lean) · [JamisonFourFrequency](Directions/JamisonFourFrequency.lean) · [JamisonFourTorus](Directions/JamisonFourTorus.lean) · [JamisonGridEuler](Directions/JamisonGridEuler.lean) · [JamisonGridIntegral](Directions/JamisonGridIntegral.lean) · [JamisonHankel](Directions/JamisonHankel.lean)

[JamisonHankelWindow](Directions/JamisonHankelWindow.lean) · [JamisonHermite](Directions/JamisonHermite.lean) · [JamisonLayers](Directions/JamisonLayers.lean) · [JamisonLayerWindow](Directions/JamisonLayerWindow.lean) · [JamisonLevelReduction](Directions/JamisonLevelReduction.lean) · [JamisonLiftTorus](Directions/JamisonLiftTorus.lean)

[JamisonLinear](Directions/JamisonLinear.lean) · [JamisonLiteral](Directions/JamisonLiteral.lean) · [JamisonLocalEquilibrium](Directions/JamisonLocalEquilibrium.lean) · [JamisonLogLimit](Directions/JamisonLogLimit.lean) · [JamisonMarkedResidual](Directions/JamisonMarkedResidual.lean) · [JamisonMarkedTests](Directions/JamisonMarkedTests.lean)

[JamisonMedian](Directions/JamisonMedian.lean) · [JamisonMixedGrid](Directions/JamisonMixedGrid.lean) · [JamisonMovingBudget](Directions/JamisonMovingBudget.lean) · [JamisonNarrowTorus](Directions/JamisonNarrowTorus.lean) · [JamisonNeighbors](Directions/JamisonNeighbors.lean) · [JamisonOccupancy](Directions/JamisonOccupancy.lean)

[JamisonOddDistance](Directions/JamisonOddDistance.lean) · [JamisonOddTorus](Directions/JamisonOddTorus.lean) · [JamisonOpenAngle](Directions/JamisonOpenAngle.lean) · [JamisonOrdinaryBridge](Directions/JamisonOrdinaryBridge.lean) · [JamisonPaths](Directions/JamisonPaths.lean) · [JamisonPerspective](Directions/JamisonPerspective.lean)

[JamisonProportion](Directions/JamisonProportion.lean) · [JamisonRayDerivative](Directions/JamisonRayDerivative.lean) · [JamisonRelations](Directions/JamisonRelations.lean) · [JamisonRotationBudget](Directions/JamisonRotationBudget.lean) · [JamisonShapes](Directions/JamisonShapes.lean) · [JamisonSharpBridge](Directions/JamisonSharpBridge.lean)

[JamisonSharpRigidity](Directions/JamisonSharpRigidity.lean) · [JamisonSigned](Directions/JamisonSigned.lean) · [JamisonSignedBounds](Directions/JamisonSignedBounds.lean) · [JamisonSignedLimit](Directions/JamisonSignedLimit.lean) · [JamisonSignedPoles](Directions/JamisonSignedPoles.lean) · [JamisonSlice](Directions/JamisonSlice.lean)

[JamisonSpectrum](Directions/JamisonSpectrum.lean) · [JamisonSquareFlux](Directions/JamisonSquareFlux.lean) · [JamisonStrictConic](Directions/JamisonStrictConic.lean) · [JamisonTests](Directions/JamisonTests.lean) · [JamisonTorsionPairs](Directions/JamisonTorsionPairs.lean) · [JamisonTurnDensity](Directions/JamisonTurnDensity.lean)

[JamisonTurnLimit](Directions/JamisonTurnLimit.lean) · [JamisonUngar](Directions/JamisonUngar.lean) · [JamisonUniversalFrequency](Directions/JamisonUniversalFrequency.lean) · [JamisonUniversalTorus](Directions/JamisonUniversalTorus.lean) · [JamisonWeighted](Directions/JamisonWeighted.lean) · [JamisonWolff](Directions/JamisonWolff.lean)

[JetAdmission](Directions/JetAdmission.lean) · [JetBoundary](Directions/JetBoundary.lean) · [JetBridge](Directions/JetBridge.lean) · [JetColumns](Directions/JetColumns.lean) · [JetConsequences](Directions/JetConsequences.lean) · [JetCouple](Directions/JetCouple.lean)

[JetFill](Directions/JetFill.lean) · [JetInsert](Directions/JetInsert.lean) · [JetJoint](Directions/JetJoint.lean) · [JetMaximum](Directions/JetMaximum.lean) · [JetNodes](Directions/JetNodes.lean) · [JetOdd](Directions/JetOdd.lean)

[JetOverlap](Directions/JetOverlap.lean) · [JetPair](Directions/JetPair.lean) · [JetProbe](Directions/JetProbe.lean) · [JetProjection](Directions/JetProjection.lean) · [JetQuotient](Directions/JetQuotient.lean) · [JetRays](Directions/JetRays.lean)

[JetRigid](Directions/JetRigid.lean) · [JetStep](Directions/JetStep.lean) · [JetWeights](Directions/JetWeights.lean) · [Joint](Directions/Joint.lean) · [JointChoice](Directions/JointChoice.lean) · [JointDichotomy](Directions/JointDichotomy.lean)

[JointLinear](Directions/JointLinear.lean) · [JointMoment](Directions/JointMoment.lean) · [JointOutside](Directions/JointOutside.lean) · [JointSharp](Directions/JointSharp.lean)

### K

[Kinetic27Anchor](Directions/Kinetic27Anchor.lean) · [Kinetic27Approx](Directions/Kinetic27Approx.lean) · [Kinetic27Budget](Directions/Kinetic27Budget.lean) · [Kinetic27Cell](Directions/Kinetic27Cell.lean) · [Kinetic27Clock](Directions/Kinetic27Clock.lean) · [Kinetic27Compact](Directions/Kinetic27Compact.lean)

[Kinetic27Conclusion](Directions/Kinetic27Conclusion.lean) · [Kinetic27Control](Directions/Kinetic27Control.lean) · [Kinetic27Dichotomy](Directions/Kinetic27Dichotomy.lean) · [Kinetic27Endpoint](Directions/Kinetic27Endpoint.lean) · [Kinetic27Envelope](Directions/Kinetic27Envelope.lean) · [Kinetic27Exchange](Directions/Kinetic27Exchange.lean)

[Kinetic27Greedy](Directions/Kinetic27Greedy.lean) · [Kinetic27Jump](Directions/Kinetic27Jump.lean) · [Kinetic27Local](Directions/Kinetic27Local.lean) · [Kinetic27Lower](Directions/Kinetic27Lower.lean) · [Kinetic27Motion](Directions/Kinetic27Motion.lean) · [Kinetic27Moving](Directions/Kinetic27Moving.lean)

[Kinetic27Nearby](Directions/Kinetic27Nearby.lean) · [Kinetic27Norming](Directions/Kinetic27Norming.lean) · [Kinetic27Paste](Directions/Kinetic27Paste.lean) · [Kinetic27Pivot](Directions/Kinetic27Pivot.lean) · [Kinetic27Plane](Directions/Kinetic27Plane.lean) · [Kinetic27Primitive](Directions/Kinetic27Primitive.lean)

[Kinetic27Rank](Directions/Kinetic27Rank.lean) · [Kinetic27Reach](Directions/Kinetic27Reach.lean) · [Kinetic27Regular](Directions/Kinetic27Regular.lean) · [Kinetic27Relative](Directions/Kinetic27Relative.lean) · [Kinetic27Short](Directions/Kinetic27Short.lean) · [Kinetic27Slice](Directions/Kinetic27Slice.lean)

[Kinetic27Speed](Directions/Kinetic27Speed.lean) · [Kinetic27Splice](Directions/Kinetic27Splice.lean) · [Kinetic27Subdivision](Directions/Kinetic27Subdivision.lean) · [Kinetic27Thin](Directions/Kinetic27Thin.lean) · [Kinetic27Transverse](Directions/Kinetic27Transverse.lean) · [Kinetic27Turn](Directions/Kinetic27Turn.lean)

[Kinetic27Wedge](Directions/Kinetic27Wedge.lean)

### L

[LancetDivision](Directions/LancetDivision.lean) · [LancetEnvelope](Directions/LancetEnvelope.lean) · [LancetExterior](Directions/LancetExterior.lean) · [LancetHankel](Directions/LancetHankel.lean) · [LancetPermutation](Directions/LancetPermutation.lean) · [LancetRates](Directions/LancetRates.lean)

[LancetSamples](Directions/LancetSamples.lean) · [LancetSpecialize](Directions/LancetSpecialize.lean) · [LevelRowsBuild](Directions/LevelRowsBuild.lean) · [LevelRowsClass](Directions/LevelRowsClass.lean) · [LevelRowsEquiv](Directions/LevelRowsEquiv.lean) · [LevelRowsFilled](Directions/LevelRowsFilled.lean)

[LevelRowsLabels](Directions/LevelRowsLabels.lean) · [LevelRowsWeights](Directions/LevelRowsWeights.lean) · [Lift](Directions/Lift.lean) · [Linear](Directions/Linear.lean) · [LinearAdjoin](Directions/LinearAdjoin.lean) · [LinearCentre](Directions/LinearCentre.lean)

[LinearChords](Directions/LinearChords.lean) · [LinearCircle](Directions/LinearCircle.lean) · [LinearGrid](Directions/LinearGrid.lean) · [LinearHyperEq](Directions/LinearHyperEq.lean) · [LinearLocus](Directions/LinearLocus.lean) · [LinearModel](Directions/LinearModel.lean)

[LinearOpen](Directions/LinearOpen.lean) · [LinearPairs](Directions/LinearPairs.lean) · [LinearParaEq](Directions/LinearParaEq.lean) · [LinearPrincipal](Directions/LinearPrincipal.lean) · [LinearSharp](Directions/LinearSharp.lean) · [LinearUnbounded](Directions/LinearUnbounded.lean)

[LinearUnion](Directions/LinearUnion.lean) · [LookBound](Directions/LookBound.lean) · [LookBridge](Directions/LookBridge.lean) · [LookConflict](Directions/LookConflict.lean) · [LookConic](Directions/LookConic.lean) · [LookFraction](Directions/LookFraction.lean)

[LookHalf](Directions/LookHalf.lean) · [LookLayers](Directions/LookLayers.lean) · [LookRow](Directions/LookRow.lean) · [LookScale](Directions/LookScale.lean) · [LookShape](Directions/LookShape.lean) · [LookTable](Directions/LookTable.lean)

[LookThreshold](Directions/LookThreshold.lean) · [LookTrim](Directions/LookTrim.lean) · [LoomArc](Directions/LoomArc.lean) · [LoomArms](Directions/LoomArms.lean) · [LoomBends](Directions/LoomBends.lean) · [LoomBroad](Directions/LoomBroad.lean)

[LoomChains](Directions/LoomChains.lean) · [LoomColors](Directions/LoomColors.lean) · [LoomDensity](Directions/LoomDensity.lean) · [LoomForecast](Directions/LoomForecast.lean) · [LoomGates](Directions/LoomGates.lean) · [LoomInside](Directions/LoomInside.lean)

[LoomLocalGlobal](Directions/LoomLocalGlobal.lean) · [LoomLocalRectangle](Directions/LoomLocalRectangle.lean) · [LoomOne](Directions/LoomOne.lean) · [LoomOpen](Directions/LoomOpen.lean) · [LoomPartners](Directions/LoomPartners.lean) · [LoomPay](Directions/LoomPay.lean)

[LoomReverse](Directions/LoomReverse.lean) · [LoomRibbon](Directions/LoomRibbon.lean) · [LoomScreen](Directions/LoomScreen.lean) · [LoomSlabs](Directions/LoomSlabs.lean) · [LoomSparse](Directions/LoomSparse.lean) · [LoomSpeed](Directions/LoomSpeed.lean)

[LoomSurvey](Directions/LoomSurvey.lean) · [LoomTint](Directions/LoomTint.lean) · [LoomTotals](Directions/LoomTotals.lean) · [LoomTraffic](Directions/LoomTraffic.lean) · [LoomWhole](Directions/LoomWhole.lean) · [LoomWindow](Directions/LoomWindow.lean)

[LooseClean](Directions/LooseClean.lean) · [LooseFactor](Directions/LooseFactor.lean) · [LoosePeel](Directions/LoosePeel.lean) · [LooseRows](Directions/LooseRows.lean) · [LowCounts](Directions/LowCounts.lean) · [LowRowsArc](Directions/LowRowsArc.lean)

[LowRowsAttain](Directions/LowRowsAttain.lean) · [LowRowsBuild](Directions/LowRowsBuild.lean) · [LowRowsCompare](Directions/LowRowsCompare.lean) · [LowRowsCube](Directions/LowRowsCube.lean) · [LowRowsEmbed](Directions/LowRowsEmbed.lean) · [LowRowsEnlarge](Directions/LowRowsEnlarge.lean)

[LowRowsExact](Directions/LowRowsExact.lean) · [LowRowsHalves](Directions/LowRowsHalves.lean) · [LowRowsImpossible](Directions/LowRowsImpossible.lean) · [LowRowsMissing](Directions/LowRowsMissing.lean) · [LowRowsModel](Directions/LowRowsModel.lean) · [LowRowsMoment](Directions/LowRowsMoment.lean)

[LowRowsNewton](Directions/LowRowsNewton.lean) · [LowRowsNonzero](Directions/LowRowsNonzero.lean) · [LowRowsOdd](Directions/LowRowsOdd.lean) · [LowRowsOutput](Directions/LowRowsOutput.lean) · [LowRowsParity](Directions/LowRowsParity.lean) · [LowRowsPartners](Directions/LowRowsPartners.lean)

[LowRowsPower](Directions/LowRowsPower.lean) · [LowRowsQuartic](Directions/LowRowsQuartic.lean) · [LowRowsRelations](Directions/LowRowsRelations.lean) · [LowRowsSix](Directions/LowRowsSix.lean) · [LowRowsSmall](Directions/LowRowsSmall.lean) · [LowRowsTrace](Directions/LowRowsTrace.lean)

[LowRowsUpper](Directions/LowRowsUpper.lean) · [LowRowsValues](Directions/LowRowsValues.lean)

### M

[Main](Directions/Main.lean) · [MannCover](Directions/MannCover.lean) · [MannDescent](Directions/MannDescent.lean) · [MannExpansion](Directions/MannExpansion.lean) · [MannFilter](Directions/MannFilter.lean) · [MannMatch](Directions/MannMatch.lean)

[MannMinor](Directions/MannMinor.lean) · [MannPowers](Directions/MannPowers.lean) · [MannPrime](Directions/MannPrime.lean) · [MannRatios](Directions/MannRatios.lean) · [MannSigns](Directions/MannSigns.lean) · [MannSlice](Directions/MannSlice.lean)

[Mantle27Adjust](Directions/Mantle27Adjust.lean) · [Mantle27Admissible](Directions/Mantle27Admissible.lean) · [Mantle27AllMasks](Directions/Mantle27AllMasks.lean) · [Mantle27AngleForm](Directions/Mantle27AngleForm.lean) · [Mantle27AngleLaw](Directions/Mantle27AngleLaw.lean) · [Mantle27AngleLimit](Directions/Mantle27AngleLimit.lean)

[Mantle27Angular](Directions/Mantle27Angular.lean) · [Mantle27Approx](Directions/Mantle27Approx.lean) · [Mantle27Arc](Directions/Mantle27Arc.lean) · [Mantle27Away](Directions/Mantle27Away.lean) · [Mantle27Balance](Directions/Mantle27Balance.lean) · [Mantle27Balls](Directions/Mantle27Balls.lean)

[Mantle27Best](Directions/Mantle27Best.lean) · [Mantle27BiquadX](Directions/Mantle27BiquadX.lean) · [Mantle27Blanket](Directions/Mantle27Blanket.lean) · [Mantle27Boundary](Directions/Mantle27Boundary.lean) · [Mantle27BoundaryRule](Directions/Mantle27BoundaryRule.lean) · [Mantle27BoxBridge](Directions/Mantle27BoxBridge.lean)

[Mantle27BoxEntropy](Directions/Mantle27BoxEntropy.lean) · [Mantle27BoxFlux](Directions/Mantle27BoxFlux.lean) · [Mantle27BoxWitness](Directions/Mantle27BoxWitness.lean) · [Mantle27BudgetMove](Directions/Mantle27BudgetMove.lean) · [Mantle27Cap](Directions/Mantle27Cap.lean) · [Mantle27CapLog](Directions/Mantle27CapLog.lean)

[Mantle27Chart](Directions/Mantle27Chart.lean) · [Mantle27ChordSeries](Directions/Mantle27ChordSeries.lean) · [Mantle27Clamp](Directions/Mantle27Clamp.lean) · [Mantle27Compare](Directions/Mantle27Compare.lean) · [Mantle27Comparison](Directions/Mantle27Comparison.lean) · [Mantle27Continuity](Directions/Mantle27Continuity.lean)

[Mantle27Coordinate](Directions/Mantle27Coordinate.lean) · [Mantle27Cost](Directions/Mantle27Cost.lean) · [Mantle27CostMotion](Directions/Mantle27CostMotion.lean) · [Mantle27Cross](Directions/Mantle27Cross.lean) · [Mantle27Decompose](Directions/Mantle27Decompose.lean) · [Mantle27Deleted](Directions/Mantle27Deleted.lean)

[Mantle27DenseDelete](Directions/Mantle27DenseDelete.lean) · [Mantle27DenseMask](Directions/Mantle27DenseMask.lean) · [Mantle27Difference](Directions/Mantle27Difference.lean) · [Mantle27DiscBarrier](Directions/Mantle27DiscBarrier.lean) · [Mantle27DiscBlend](Directions/Mantle27DiscBlend.lean) · [Mantle27DiscCapacity](Directions/Mantle27DiscCapacity.lean)

[Mantle27DiscChoice](Directions/Mantle27DiscChoice.lean) · [Mantle27DiscContact](Directions/Mantle27DiscContact.lean) · [Mantle27DiscEdge](Directions/Mantle27DiscEdge.lean) · [Mantle27DiscEnergy](Directions/Mantle27DiscEnergy.lean) · [Mantle27DiscEquilibrium](Directions/Mantle27DiscEquilibrium.lean) · [Mantle27DiscExcess](Directions/Mantle27DiscExcess.lean)

[Mantle27DiscFatou](Directions/Mantle27DiscFatou.lean) · [Mantle27DiscFloor](Directions/Mantle27DiscFloor.lean) · [Mantle27DiscGreen](Directions/Mantle27DiscGreen.lean) · [Mantle27DiscKernel](Directions/Mantle27DiscKernel.lean) · [Mantle27DiscMaximum](Directions/Mantle27DiscMaximum.lean) · [Mantle27DiscMean](Directions/Mantle27DiscMean.lean)

[Mantle27DiscMin](Directions/Mantle27DiscMin.lean) · [Mantle27DiscOutside](Directions/Mantle27DiscOutside.lean) · [Mantle27DiscPart](Directions/Mantle27DiscPart.lean) · [Mantle27DiscProbability](Directions/Mantle27DiscProbability.lean) · [Mantle27DiscRegular](Directions/Mantle27DiscRegular.lean) · [Mantle27DiscVary](Directions/Mantle27DiscVary.lean)

[Mantle27DiscWeighted](Directions/Mantle27DiscWeighted.lean) · [Mantle27Disk](Directions/Mantle27Disk.lean) · [Mantle27Displace](Directions/Mantle27Displace.lean) · [Mantle27Drop](Directions/Mantle27Drop.lean) · [Mantle27Dual](Directions/Mantle27Dual.lean) · [Mantle27Edges](Directions/Mantle27Edges.lean)

[Mantle27Energy](Directions/Mantle27Energy.lean) · [Mantle27Erase](Directions/Mantle27Erase.lean) · [Mantle27External](Directions/Mantle27External.lean) · [Mantle27Family](Directions/Mantle27Family.lean) · [Mantle27Feature](Directions/Mantle27Feature.lean) · [Mantle27Fibre](Directions/Mantle27Fibre.lean)

[Mantle27FibreGap](Directions/Mantle27FibreGap.lean) · [Mantle27FibreMove](Directions/Mantle27FibreMove.lean) · [Mantle27Field](Directions/Mantle27Field.lean) · [Mantle27FieldSlope](Directions/Mantle27FieldSlope.lean) · [Mantle27Filter](Directions/Mantle27Filter.lean) · [Mantle27FixedMask](Directions/Mantle27FixedMask.lean)

[Mantle27Flux](Directions/Mantle27Flux.lean) · [Mantle27Frost](Directions/Mantle27Frost.lean) · [Mantle27Gram](Directions/Mantle27Gram.lean) · [Mantle27GramZero](Directions/Mantle27GramZero.lean) · [Mantle27Growth](Directions/Mantle27Growth.lean) · [Mantle27HankelCharge](Directions/Mantle27HankelCharge.lean)

[Mantle27HankelCut](Directions/Mantle27HankelCut.lean) · [Mantle27Height](Directions/Mantle27Height.lean) · [Mantle27HeightTrace](Directions/Mantle27HeightTrace.lean) · [Mantle27Horizontal](Directions/Mantle27Horizontal.lean) · [Mantle27Jensen](Directions/Mantle27Jensen.lean) · [Mantle27Jump](Directions/Mantle27Jump.lean)

[Mantle27KernelTest](Directions/Mantle27KernelTest.lean) · [Mantle27KernelWeak](Directions/Mantle27KernelWeak.lean) · [Mantle27Landscape](Directions/Mantle27Landscape.lean) · [Mantle27LandscapeAway](Directions/Mantle27LandscapeAway.lean) · [Mantle27LandscapeBound](Directions/Mantle27LandscapeBound.lean) · [Mantle27LandscapeHeight](Directions/Mantle27LandscapeHeight.lean)

[Mantle27LandscapeShift](Directions/Mantle27LandscapeShift.lean) · [Mantle27Layer](Directions/Mantle27Layer.lean) · [Mantle27Level](Directions/Mantle27Level.lean) · [Mantle27LiteralBridge](Directions/Mantle27LiteralBridge.lean) · [Mantle27LiteralFrame](Directions/Mantle27LiteralFrame.lean) · [Mantle27LiteralSlopes](Directions/Mantle27LiteralSlopes.lean)

[Mantle27LiteralStatement](Directions/Mantle27LiteralStatement.lean) · [Mantle27LiteralThreshold](Directions/Mantle27LiteralThreshold.lean) · [Mantle27LiteralVertices](Directions/Mantle27LiteralVertices.lean) · [Mantle27Local](Directions/Mantle27Local.lean) · [Mantle27MarkedLimit](Directions/Mantle27MarkedLimit.lean) · [Mantle27Mask](Directions/Mantle27Mask.lean)

[Mantle27Mixture](Directions/Mantle27Mixture.lean) · [Mantle27Near](Directions/Mantle27Near.lean) · [Mantle27Negative](Directions/Mantle27Negative.lean) · [Mantle27Neighbor](Directions/Mantle27Neighbor.lean) · [Mantle27Normal](Directions/Mantle27Normal.lean) · [Mantle27Observer](Directions/Mantle27Observer.lean)

[Mantle27Pencil](Directions/Mantle27Pencil.lean) · [Mantle27Perturb](Directions/Mantle27Perturb.lean) · [Mantle27PerturbControl](Directions/Mantle27PerturbControl.lean) · [Mantle27Polynomial](Directions/Mantle27Polynomial.lean) · [Mantle27Potential](Directions/Mantle27Potential.lean) · [Mantle27Primitive](Directions/Mantle27Primitive.lean)

[Mantle27Profile](Directions/Mantle27Profile.lean) · [Mantle27Projection](Directions/Mantle27Projection.lean) · [Mantle27ProjectLog](Directions/Mantle27ProjectLog.lean) · [Mantle27Proportion](Directions/Mantle27Proportion.lean) · [Mantle27Proxy](Directions/Mantle27Proxy.lean) · [Mantle27Push](Directions/Mantle27Push.lean)

[Mantle27PushField](Directions/Mantle27PushField.lean) · [Mantle27PushMax](Directions/Mantle27PushMax.lean) · [Mantle27PushPair](Directions/Mantle27PushPair.lean) · [Mantle27Quiet](Directions/Mantle27Quiet.lean) · [Mantle27RatRadius](Directions/Mantle27RatRadius.lean) · [Mantle27Ray](Directions/Mantle27Ray.lean)

[Mantle27RayGrowth](Directions/Mantle27RayGrowth.lean) · [Mantle27RayTrace](Directions/Mantle27RayTrace.lean) · [Mantle27RealCut](Directions/Mantle27RealCut.lean) · [Mantle27Recovery](Directions/Mantle27Recovery.lean) · [Mantle27Residual](Directions/Mantle27Residual.lean) · [Mantle27Response](Directions/Mantle27Response.lean)

[Mantle27Restore](Directions/Mantle27Restore.lean) · [Mantle27RestoreCost](Directions/Mantle27RestoreCost.lean) · [Mantle27Retained](Directions/Mantle27Retained.lean) · [Mantle27Roof](Directions/Mantle27Roof.lean) · [Mantle27RowLimit](Directions/Mantle27RowLimit.lean) · [Mantle27RowLog](Directions/Mantle27RowLog.lean)

[Mantle27Rows](Directions/Mantle27Rows.lean) · [Mantle27Separation](Directions/Mantle27Separation.lean) · [Mantle27SetCompact](Directions/Mantle27SetCompact.lean) · [Mantle27SetLimit](Directions/Mantle27SetLimit.lean) · [Mantle27Shift](Directions/Mantle27Shift.lean) · [Mantle27Sight](Directions/Mantle27Sight.lean)

[Mantle27Sign](Directions/Mantle27Sign.lean) · [Mantle27SlopeCharge](Directions/Mantle27SlopeCharge.lean) · [Mantle27Smear](Directions/Mantle27Smear.lean) · [Mantle27Smooth](Directions/Mantle27Smooth.lean) · [Mantle27SoftAverage](Directions/Mantle27SoftAverage.lean) · [Mantle27SoftBasic](Directions/Mantle27SoftBasic.lean)

[Mantle27SoftFormula](Directions/Mantle27SoftFormula.lean) · [Mantle27SoftProfile](Directions/Mantle27SoftProfile.lean) · [Mantle27SoftRay](Directions/Mantle27SoftRay.lean) · [Mantle27SoftSmooth](Directions/Mantle27SoftSmooth.lean) · [Mantle27SoftTrace](Directions/Mantle27SoftTrace.lean) · [Mantle27Sphere](Directions/Mantle27Sphere.lean)

[Mantle27Spire](Directions/Mantle27Spire.lean) · [Mantle27Stable](Directions/Mantle27Stable.lean) · [Mantle27Strict](Directions/Mantle27Strict.lean) · [Mantle27Strong](Directions/Mantle27Strong.lean) · [Mantle27Support](Directions/Mantle27Support.lean) · [Mantle27Surface](Directions/Mantle27Surface.lean)

[Mantle27Sweep](Directions/Mantle27Sweep.lean) · [Mantle27SweepLimit](Directions/Mantle27SweepLimit.lean) · [Mantle27SweepRule](Directions/Mantle27SweepRule.lean) · [Mantle27Tangent](Directions/Mantle27Tangent.lean) · [Mantle27Target](Directions/Mantle27Target.lean) · [Mantle27Tested](Directions/Mantle27Tested.lean)

[Mantle27TorusAnchor](Directions/Mantle27TorusAnchor.lean) · [Mantle27TorusAnchor32](Directions/Mantle27TorusAnchor32.lean) · [Mantle27TorusAnchoredRow](Directions/Mantle27TorusAnchoredRow.lean) · [Mantle27TorusAnchorLift](Directions/Mantle27TorusAnchorLift.lean) · [Mantle27TorusAux](Directions/Mantle27TorusAux.lean) · [Mantle27TorusAxes](Directions/Mantle27TorusAxes.lean)

[Mantle27TorusBound](Directions/Mantle27TorusBound.lean) · [Mantle27TorusCard](Directions/Mantle27TorusCard.lean) · [Mantle27TorusClean](Directions/Mantle27TorusClean.lean) · [Mantle27TorusCoincidences](Directions/Mantle27TorusCoincidences.lean) · [Mantle27TorusCommon](Directions/Mantle27TorusCommon.lean) · [Mantle27TorusConjugate](Directions/Mantle27TorusConjugate.lean)

[Mantle27TorusCross](Directions/Mantle27TorusCross.lean) · [Mantle27TorusCut](Directions/Mantle27TorusCut.lean) · [Mantle27TorusDiamond](Directions/Mantle27TorusDiamond.lean) · [Mantle27TorusDominant](Directions/Mantle27TorusDominant.lean) · [Mantle27TorusDyadic](Directions/Mantle27TorusDyadic.lean) · [Mantle27TorusEighty](Directions/Mantle27TorusEighty.lean)

[Mantle27TorusEightyEight](Directions/Mantle27TorusEightyEight.lean) · [Mantle27TorusEvenTest](Directions/Mantle27TorusEvenTest.lean) · [Mantle27TorusExchange](Directions/Mantle27TorusExchange.lean) · [Mantle27TorusFixed](Directions/Mantle27TorusFixed.lean) · [Mantle27TorusFortyEight](Directions/Mantle27TorusFortyEight.lean) · [Mantle27TorusFour](Directions/Mantle27TorusFour.lean)

[Mantle27TorusFourRows](Directions/Mantle27TorusFourRows.lean) · [Mantle27TorusFree32](Directions/Mantle27TorusFree32.lean) · [Mantle27TorusFrobenius](Directions/Mantle27TorusFrobenius.lean) · [Mantle27TorusFrobeniusPower](Directions/Mantle27TorusFrobeniusPower.lean) · [Mantle27TorusGraph](Directions/Mantle27TorusGraph.lean) · [Mantle27TorusHalves](Directions/Mantle27TorusHalves.lean)

[Mantle27TorusIntegral](Directions/Mantle27TorusIntegral.lean) · [Mantle27TorusIntegralPhase](Directions/Mantle27TorusIntegralPhase.lean) · [Mantle27TorusInverse](Directions/Mantle27TorusInverse.lean) · [Mantle27TorusIrreducible](Directions/Mantle27TorusIrreducible.lean) · [Mantle27TorusKronecker](Directions/Mantle27TorusKronecker.lean) · [Mantle27TorusLargeSide](Directions/Mantle27TorusLargeSide.lean)

[Mantle27TorusLift](Directions/Mantle27TorusLift.lean) · [Mantle27TorusLinear](Directions/Mantle27TorusLinear.lean) · [Mantle27TorusLocal](Directions/Mantle27TorusLocal.lean) · [Mantle27TorusLoose](Directions/Mantle27TorusLoose.lean) · [Mantle27TorusLoose38](Directions/Mantle27TorusLoose38.lean) · [Mantle27TorusMainPart](Directions/Mantle27TorusMainPart.lean)

[Mantle27TorusMidpoint](Directions/Mantle27TorusMidpoint.lean) · [Mantle27TorusMirror](Directions/Mantle27TorusMirror.lean) · [Mantle27TorusMultiplicity](Directions/Mantle27TorusMultiplicity.lean) · [Mantle27TorusNormalize](Directions/Mantle27TorusNormalize.lean) · [Mantle27TorusOdd](Directions/Mantle27TorusOdd.lean) · [Mantle27TorusOddTests](Directions/Mantle27TorusOddTests.lean)

[Mantle27TorusOffAxis](Directions/Mantle27TorusOffAxis.lean) · [Mantle27TorusOrder](Directions/Mantle27TorusOrder.lean) · [Mantle27TorusParity](Directions/Mantle27TorusParity.lean) · [Mantle27TorusPlace](Directions/Mantle27TorusPlace.lean) · [Mantle27TorusProjection](Directions/Mantle27TorusProjection.lean) · [Mantle27TorusQuad](Directions/Mantle27TorusQuad.lean)

[Mantle27TorusQuartic](Directions/Mantle27TorusQuartic.lean) · [Mantle27TorusRecovery](Directions/Mantle27TorusRecovery.lean) · [Mantle27TorusRectangle](Directions/Mantle27TorusRectangle.lean) · [Mantle27TorusRefine](Directions/Mantle27TorusRefine.lean) · [Mantle27TorusRegular](Directions/Mantle27TorusRegular.lean) · [Mantle27TorusRim](Directions/Mantle27TorusRim.lean)

[Mantle27TorusRotatedLift](Directions/Mantle27TorusRotatedLift.lean) · [Mantle27TorusRotatedSlice](Directions/Mantle27TorusRotatedSlice.lean) · [Mantle27TorusRotatedTwice](Directions/Mantle27TorusRotatedTwice.lean) · [Mantle27TorusRow](Directions/Mantle27TorusRow.lean) · [Mantle27TorusSeparate](Directions/Mantle27TorusSeparate.lean) · [Mantle27TorusSeparated](Directions/Mantle27TorusSeparated.lean)

[Mantle27TorusSeventyTwo](Directions/Mantle27TorusSeventyTwo.lean) · [Mantle27TorusSharp](Directions/Mantle27TorusSharp.lean) · [Mantle27TorusSign](Directions/Mantle27TorusSign.lean) · [Mantle27TorusSlice](Directions/Mantle27TorusSlice.lean) · [Mantle27TorusSplit](Directions/Mantle27TorusSplit.lean) · [Mantle27TorusSquare](Directions/Mantle27TorusSquare.lean)

[Mantle27TorusTerminal](Directions/Mantle27TorusTerminal.lean) · [Mantle27TorusTerminalBound](Directions/Mantle27TorusTerminalBound.lean) · [Mantle27TorusThirtyEight](Directions/Mantle27TorusThirtyEight.lean) · [Mantle27TorusThirtySix](Directions/Mantle27TorusThirtySix.lean) · [Mantle27TorusTight](Directions/Mantle27TorusTight.lean) · [Mantle27TorusTransport](Directions/Mantle27TorusTransport.lean)

[Mantle27TorusTwice](Directions/Mantle27TorusTwice.lean) · [Mantle27TorusTwin](Directions/Mantle27TorusTwin.lean) · [Mantle27TorusTwoTests](Directions/Mantle27TorusTwoTests.lean) · [Mantle27TorusUniform](Directions/Mantle27TorusUniform.lean) · [Mantle27TorusUniversal36](Directions/Mantle27TorusUniversal36.lean) · [Mantle27TorusWeight](Directions/Mantle27TorusWeight.lean)

[Mantle27TraceMove](Directions/Mantle27TraceMove.lean) · [Mantle27Translation](Directions/Mantle27Translation.lean) · [Mantle27Travel](Directions/Mantle27Travel.lean) · [Mantle27Turn](Directions/Mantle27Turn.lean) · [Mantle27TurnCoords](Directions/Mantle27TurnCoords.lean) · [Mantle27Universal](Directions/Mantle27Universal.lean)

[Mantle27Upper](Directions/Mantle27Upper.lean) · [Mantle27Value](Directions/Mantle27Value.lean) · [Mantle27Variation](Directions/Mantle27Variation.lean) · [Mantle27Vertical](Directions/Mantle27Vertical.lean) · [Mantle27Weak](Directions/Mantle27Weak.lean) · [Mantle27WeakCross](Directions/Mantle27WeakCross.lean)

[Mantle27Window](Directions/Mantle27Window.lean) · [Mantle27Witness](Directions/Mantle27Witness.lean) · [ManyInterior](Directions/ManyInterior.lean) · [ManyQuarter](Directions/ManyQuarter.lean) · [MastBoundary](Directions/MastBoundary.lean) · [MastBridge](Directions/MastBridge.lean)

[MastData](Directions/MastData.lean) · [MastInterior](Directions/MastInterior.lean) · [MastPair](Directions/MastPair.lean) · [MastPencil](Directions/MastPencil.lean) · [MastSequence](Directions/MastSequence.lean) · [MastSpectrum](Directions/MastSpectrum.lean)

[Match](Directions/Match.lean) · [MaxVolBound](Directions/MaxVolBound.lean) · [MaxVolCutoff](Directions/MaxVolCutoff.lean) · [MaxVolHankel](Directions/MaxVolHankel.lean) · [MaxVolInverse](Directions/MaxVolInverse.lean) · [MaxVolMixed](Directions/MaxVolMixed.lean)

[MaxVolNorm](Directions/MaxVolNorm.lean) · [MaxVolPhase](Directions/MaxVolPhase.lean) · [MaxVolPole](Directions/MaxVolPole.lean) · [MaxVolRank](Directions/MaxVolRank.lean) · [MaxVolRestoration](Directions/MaxVolRestoration.lean) · [MaxVolStability](Directions/MaxVolStability.lean)

[MaxVolTransport](Directions/MaxVolTransport.lean) · [MaxVolTrim](Directions/MaxVolTrim.lean) · [MaxVolVander](Directions/MaxVolVander.lean) · [MiddleAffine](Directions/MiddleAffine.lean) · [MiddleBalance](Directions/MiddleBalance.lean) · [MiddleCenter](Directions/MiddleCenter.lean)

[MiddleCount](Directions/MiddleCount.lean) · [MiddleCritical](Directions/MiddleCritical.lean) · [MiddleDrop](Directions/MiddleDrop.lean) · [MiddleOwner](Directions/MiddleOwner.lean) · [MiddlePinned](Directions/MiddlePinned.lean) · [MiddleRadius](Directions/MiddleRadius.lean)

[MiddleRays](Directions/MiddleRays.lean) · [MiddleSame](Directions/MiddleSame.lean) · [MiddleSides](Directions/MiddleSides.lean) · [MiddleTiles](Directions/MiddleTiles.lean) · [MiddleUnique](Directions/MiddleUnique.lean) · [Mixed](Directions/Mixed.lean)

[MixedEquality](Directions/MixedEquality.lean) · [MomentBound](Directions/MomentBound.lean) · [Monotone](Directions/Monotone.lean) · [MovingFan](Directions/MovingFan.lean) · [MovingPoint](Directions/MovingPoint.lean) · [MovingTangent](Directions/MovingTangent.lean)

[MovingTriangle](Directions/MovingTriangle.lean) · [MultiFixed](Directions/MultiFixed.lean) · [MultiStatement](Directions/MultiStatement.lean) · [MultiUpper](Directions/MultiUpper.lean)

### N

[NearTwo](Directions/NearTwo.lean) · [NormalForm](Directions/NormalForm.lean)

### O

[OasisContact](Directions/OasisContact.lean) · [OasisLocal](Directions/OasisLocal.lean) · [ObservationBill](Directions/ObservationBill.lean) · [ObservationBlocks](Directions/ObservationBlocks.lean) · [ObservationChart](Directions/ObservationChart.lean) · [ObservationClass](Directions/ObservationClass.lean)

[ObservationExpansion](Directions/ObservationExpansion.lean) · [ObservationPair](Directions/ObservationPair.lean) · [ObservationRatio](Directions/ObservationRatio.lean) · [Observations](Directions/Observations.lean) · [ObservationSample](Directions/ObservationSample.lean) · [ObservationScale](Directions/ObservationScale.lean)

[ObservationSides](Directions/ObservationSides.lean) · [ObservationStabbing](Directions/ObservationStabbing.lean) · [ObservationSum](Directions/ObservationSum.lean) · [ObservationThreshold](Directions/ObservationThreshold.lean) · [ObservationWindow](Directions/ObservationWindow.lean) · [OccupancyAcross](Directions/OccupancyAcross.lean)

[OccupancyAngular](Directions/OccupancyAngular.lean) · [OccupancyBlocks](Directions/OccupancyBlocks.lean) · [OccupancyBlockSharp](Directions/OccupancyBlockSharp.lean) · [OccupancyBridge](Directions/OccupancyBridge.lean) · [OccupancyBundles](Directions/OccupancyBundles.lean) · [OccupancyCensus](Directions/OccupancyCensus.lean)

[OccupancyCharge](Directions/OccupancyCharge.lean) · [OccupancyChargeTriangle](Directions/OccupancyChargeTriangle.lean) · [OccupancyFaces](Directions/OccupancyFaces.lean) · [OccupancyFacet](Directions/OccupancyFacet.lean) · [OccupancyFront](Directions/OccupancyFront.lean) · [OccupancyFunctional](Directions/OccupancyFunctional.lean)

[OccupancyGap](Directions/OccupancyGap.lean) · [OccupancyGeneralWeight](Directions/OccupancyGeneralWeight.lean) · [OccupancyHeavyFan](Directions/OccupancyHeavyFan.lean) · [OccupancyHeavyLine](Directions/OccupancyHeavyLine.lean) · [OccupancyIdentity](Directions/OccupancyIdentity.lean) · [OccupancyInside](Directions/OccupancyInside.lean)

[OccupancyLevels](Directions/OccupancyLevels.lean) · [OccupancyLoss](Directions/OccupancyLoss.lean) · [OccupancyMedian](Directions/OccupancyMedian.lean) · [OccupancyParity](Directions/OccupancyParity.lean) · [OccupancyProjection](Directions/OccupancyProjection.lean) · [OccupancyResidue](Directions/OccupancyResidue.lean)

[OccupancySaturation](Directions/OccupancySaturation.lean) · [OccupancySeparation](Directions/OccupancySeparation.lean) · [OccupancyShadow](Directions/OccupancyShadow.lean) · [OccupancySides](Directions/OccupancySides.lean) · [OccupancySix](Directions/OccupancySix.lean) · [OccupancyStep](Directions/OccupancyStep.lean)

[OccupancyTriangleMass](Directions/OccupancyTriangleMass.lean) · [OccupancyWeight](Directions/OccupancyWeight.lean) · [OccupancyWeighted](Directions/OccupancyWeighted.lean) · [OddCosets](Directions/OddCosets.lean) · [OddFour](Directions/OddFour.lean) · [OddFourCount](Directions/OddFourCount.lean)

[OddInterior](Directions/OddInterior.lean) · [OddMultiCount](Directions/OddMultiCount.lean) · [OddMultiple](Directions/OddMultiple.lean) · [OddReduction](Directions/OddReduction.lean) · [OddRim](Directions/OddRim.lean) · [OffCentre](Directions/OffCentre.lean)

[OffFour](Directions/OffFour.lean) · [OpenAngle28Chart](Directions/OpenAngle28Chart.lean) · [OpenAngle28Compact](Directions/OpenAngle28Compact.lean) · [OpenAngle28Extract](Directions/OpenAngle28Extract.lean) · [OpenAngle28Planar](Directions/OpenAngle28Planar.lean) · [OpenAngle28View](Directions/OpenAngle28View.lean)

[OpenConics](Directions/OpenConics.lean) · [OrbitFormula](Directions/OrbitFormula.lean) · [OrchardBest](Directions/OrchardBest.lean) · [OrchardHarmonic](Directions/OrchardHarmonic.lean) · [OrchardLinear](Directions/OrchardLinear.lean) · [OrchardMass](Directions/OrchardMass.lean)

[OrchardPair](Directions/OrchardPair.lean) · [OrchardPatches](Directions/OrchardPatches.lean) · [OrchardRates](Directions/OrchardRates.lean) · [OrchardSupport](Directions/OrchardSupport.lean) · [OrchardSymbol](Directions/OrchardSymbol.lean) · [OrchardWitness](Directions/OrchardWitness.lean)

[OrderCore](Directions/OrderCore.lean) · [OrderedProducts](Directions/OrderedProducts.lean) · [Orthogonal](Directions/Orthogonal.lean) · [OuterHalf](Directions/OuterHalf.lean) · [OverChord](Directions/OverChord.lean) · [OwnerFibres](Directions/OwnerFibres.lean)

### P

[PaintActions](Directions/PaintActions.lean) · [PaintInverse](Directions/PaintInverse.lean) · [PaintParameters](Directions/PaintParameters.lean) · [PaintRigid](Directions/PaintRigid.lean) · [PairedCharges](Directions/PairedCharges.lean) · [PairedCut](Directions/PairedCut.lean)

[PairedFans](Directions/PairedFans.lean) · [PairedFull](Directions/PairedFull.lean) · [PairedRange](Directions/PairedRange.lean) · [PairGrid](Directions/PairGrid.lean) · [PairRigidity](Directions/PairRigidity.lean) · [Parabola](Directions/Parabola.lean)

[ParaSharp](Directions/ParaSharp.lean) · [Partners](Directions/Partners.lean) · [Patterns](Directions/Patterns.lean) · [PencilAll](Directions/PencilAll.lean) · [PencilBudget](Directions/PencilBudget.lean) · [PencilEnergy](Directions/PencilEnergy.lean)

[PencilFiber](Directions/PencilFiber.lean) · [PencilGrid](Directions/PencilGrid.lean) · [PencilImages](Directions/PencilImages.lean) · [PencilLabels](Directions/PencilLabels.lean) · [PencilMatch](Directions/PencilMatch.lean) · [PencilPanel](Directions/PencilPanel.lean)

[PencilRank](Directions/PencilRank.lean) · [PencilRecord](Directions/PencilRecord.lean) · [PencilRows](Directions/PencilRows.lean) · [PencilShape](Directions/PencilShape.lean) · [PencilSharp](Directions/PencilSharp.lean) · [PencilSwap](Directions/PencilSwap.lean)

[PencilThreshold](Directions/PencilThreshold.lean) · [PencilTotal](Directions/PencilTotal.lean) · [Pentagon](Directions/Pentagon.lean) · [PentagonModel](Directions/PentagonModel.lean) · [PetalArithmetic](Directions/PetalArithmetic.lean) · [PetalBuild](Directions/PetalBuild.lean)

[PetalCut](Directions/PetalCut.lean) · [PetalDensity](Directions/PetalDensity.lean) · [PetalDepth](Directions/PetalDepth.lean) · [PetalDivides](Directions/PetalDivides.lean) · [PetalFront](Directions/PetalFront.lean) · [PetalGeometry](Directions/PetalGeometry.lean)

[PetalOrders](Directions/PetalOrders.lean) · [PetalParameters](Directions/PetalParameters.lean) · [PetalPeriod](Directions/PetalPeriod.lean) · [PetalRun](Directions/PetalRun.lean) · [PetalSample](Directions/PetalSample.lean) · [PetalScene](Directions/PetalScene.lean)

[PetalSize](Directions/PetalSize.lean) · [PetalStability](Directions/PetalStability.lean) · [PetalWidth](Directions/PetalWidth.lean) · [PhaseBurnside](Directions/PhaseBurnside.lean) · [PhaseClasses](Directions/PhaseClasses.lean) · [PhaseCycles](Directions/PhaseCycles.lean)

[PhaseHoles](Directions/PhaseHoles.lean) · [PhaseMobius](Directions/PhaseMobius.lean) · [PhaseMotions](Directions/PhaseMotions.lean) · [PhaseOrders](Directions/PhaseOrders.lean) · [PhasePairs](Directions/PhasePairs.lean) · [PhaseQuotient](Directions/PhaseQuotient.lean)

[PhaseRecover](Directions/PhaseRecover.lean) · [PhaseRigid](Directions/PhaseRigid.lean) · [PhaseTemplates](Directions/PhaseTemplates.lean) · [PlexCluster](Directions/PlexCluster.lean) · [PlexComplex](Directions/PlexComplex.lean) · [PlexEstimate](Directions/PlexEstimate.lean)

[PlexInterpolation](Directions/PlexInterpolation.lean) · [PlexMoments](Directions/PlexMoments.lean) · [PlexRival](Directions/PlexRival.lean) · [PolarBound](Directions/PolarBound.lean) · [PolarConjugate](Directions/PolarConjugate.lean) · [PolarQuartic](Directions/PolarQuartic.lean)

[PolarReduction](Directions/PolarReduction.lean) · [PolarSigns](Directions/PolarSigns.lean) · [PoleDelete](Directions/PoleDelete.lean) · [PoleIso](Directions/PoleIso.lean) · [ProductTriples](Directions/ProductTriples.lean) · [Progression](Directions/Progression.lean)

[ProgressionCommon](Directions/ProgressionCommon.lean) · [ProgressionEnergy](Directions/ProgressionEnergy.lean) · [ProgressionGraph](Directions/ProgressionGraph.lean) · [ProgressionNeighborhood](Directions/ProgressionNeighborhood.lean) · [ProgressionPopular](Directions/ProgressionPopular.lean) · [ProgressionPrune](Directions/ProgressionPrune.lean)

[ProgressionRemoval](Directions/ProgressionRemoval.lean) · [Projection](Directions/Projection.lean) · [ProtectedArcs](Directions/ProtectedArcs.lean)

### Q

[QuarterArc](Directions/QuarterArc.lean) · [QuarterPairs](Directions/QuarterPairs.lean) · [Quartet](Directions/Quartet.lean)

### R

[Rank28Average](Directions/Rank28Average.lean) · [Rank28Balance](Directions/Rank28Balance.lean) · [Rank28Curve](Directions/Rank28Curve.lean) · [Rank28Derivative](Directions/Rank28Derivative.lean) · [Rank28Exceptional](Directions/Rank28Exceptional.lean) · [Rank28Finite](Directions/Rank28Finite.lean)

[Rank28Flux](Directions/Rank28Flux.lean) · [Rank28Identity](Directions/Rank28Identity.lean) · [Rank28Key](Directions/Rank28Key.lean) · [Rank28Law](Directions/Rank28Law.lean) · [Rank28Mark](Directions/Rank28Mark.lean) · [Rank28NoJump](Directions/Rank28NoJump.lean)

[Rank28Planar](Directions/Rank28Planar.lean) · [Rank28Read](Directions/Rank28Read.lean) · [Rank28Restricted](Directions/Rank28Restricted.lean) · [Rank28Score](Directions/Rank28Score.lean) · [Rank28Sheet](Directions/Rank28Sheet.lean) · [Rank28Weighted](Directions/Rank28Weighted.lean)

[RateRowsBasis](Directions/RateRowsBasis.lean) · [RateRowsEnds](Directions/RateRowsEnds.lean) · [RateRowsException](Directions/RateRowsException.lean) · [RateRowsFixed](Directions/RateRowsFixed.lean) · [RateRowsFourth](Directions/RateRowsFourth.lean) · [RateRowsGeometric](Directions/RateRowsGeometric.lean)

[RateRowsHole](Directions/RateRowsHole.lean) · [RateRowsPeriod](Directions/RateRowsPeriod.lean) · [RateRowsPool](Directions/RateRowsPool.lean) · [RateRowsPower](Directions/RateRowsPower.lean) · [RateRowsPrice](Directions/RateRowsPrice.lean) · [RateRowsRead](Directions/RateRowsRead.lean)

[RateRowsRegular](Directions/RateRowsRegular.lean) · [RateRowsRoots](Directions/RateRowsRoots.lean) · [RateRowsSkew](Directions/RateRowsSkew.lean) · [RateRowsSpectrum](Directions/RateRowsSpectrum.lean) · [RateRowsSquare](Directions/RateRowsSquare.lean) · [RateRowsTest](Directions/RateRowsTest.lean)

[RateRowsThird](Directions/RateRowsThird.lean) · [RateRowsTwelve](Directions/RateRowsTwelve.lean) · [RateRowsUnique](Directions/RateRowsUnique.lean) · [RateRowsWang](Directions/RateRowsWang.lean) · [RecoverAngle](Directions/RecoverAngle.lean) · [Reduction](Directions/Reduction.lean)

[ReflectedArc](Directions/ReflectedArc.lean) · [RestoreFull](Directions/RestoreFull.lean) · [Restricted](Directions/Restricted.lean) · [RichBundle](Directions/RichBundle.lean) · [RichEnergy](Directions/RichEnergy.lean) · [RichEstimate](Directions/RichEstimate.lean)

[RichFraction](Directions/RichFraction.lean) · [RichHolder](Directions/RichHolder.lean) · [RichLimit](Directions/RichLimit.lean) · [RichOrdinary](Directions/RichOrdinary.lean) · [RichPaper](Directions/RichPaper.lean) · [RichParams](Directions/RichParams.lean)

[RichPiece](Directions/RichPiece.lean) · [RichPower](Directions/RichPower.lean) · [RichProfile](Directions/RichProfile.lean) · [RichRange](Directions/RichRange.lean) · [RichRate](Directions/RichRate.lean) · [RichSummation](Directions/RichSummation.lean)

[RichUniform](Directions/RichUniform.lean) · [RidgeRowsCircle](Directions/RidgeRowsCircle.lean) · [RidgeRowsCover](Directions/RidgeRowsCover.lean) · [RidgeRowsCyclic](Directions/RidgeRowsCyclic.lean) · [RidgeRowsDefect](Directions/RidgeRowsDefect.lean) · [RidgeRowsOne](Directions/RidgeRowsOne.lean)

[RidgeRowsPeriods](Directions/RidgeRowsPeriods.lean) · [RidgeRowsPolygon](Directions/RidgeRowsPolygon.lean) · [RidgeRowsReal](Directions/RidgeRowsReal.lean) · [RidgeRowsRealize](Directions/RidgeRowsRealize.lean) · [RidgeRowsRecover](Directions/RidgeRowsRecover.lean) · [RidgeRowsRepresent](Directions/RidgeRowsRepresent.lean)

[RidgeRowsSurplus](Directions/RidgeRowsSurplus.lean) · [RidgeRowsSymmetric](Directions/RidgeRowsSymmetric.lean) · [RidgeRowsWide](Directions/RidgeRowsWide.lean) · [RidgeRowsWindow](Directions/RidgeRowsWindow.lean) · [Rigidity](Directions/Rigidity.lean) · [RimAngle](Directions/RimAngle.lean)

[RimCore](Directions/RimCore.lean) · [RimDivisors](Directions/RimDivisors.lean) · [RimFamily](Directions/RimFamily.lean) · [RimInterior](Directions/RimInterior.lean) · [RimMirror](Directions/RimMirror.lean) · [RimNormalize](Directions/RimNormalize.lean)

[RimParameters](Directions/RimParameters.lean) · [RimRigid](Directions/RimRigid.lean) · [RimSigns](Directions/RimSigns.lean) · [RimSpectrumCases](Directions/RimSpectrumCases.lean) · [RimSpectrumEllipse](Directions/RimSpectrumEllipse.lean) · [RimSpectrumEndpoint](Directions/RimSpectrumEndpoint.lean)

[RimSpectrumLimit](Directions/RimSpectrumLimit.lean) · [RimSpectrumThreshold](Directions/RimSpectrumThreshold.lean) · [RimSpectrumUniform](Directions/RimSpectrumUniform.lean) · [RobustHull](Directions/RobustHull.lean) · [RootBound](Directions/RootBound.lean) · [RootDivisibility](Directions/RootDivisibility.lean)

[RootFan](Directions/RootFan.lean) · [RootIncidence](Directions/RootIncidence.lean) · [RootKneser](Directions/RootKneser.lean) · [RootPencil](Directions/RootPencil.lean) · [Roots](Directions/Roots.lean) · [RootSigns](Directions/RootSigns.lean)

[RootTransfer](Directions/RootTransfer.lean)

### S

[SailDistort](Directions/SailDistort.lean) · [SailMajor](Directions/SailMajor.lean) · [SailMirror](Directions/SailMirror.lean) · [SailRays](Directions/SailRays.lean) · [SailRows](Directions/SailRows.lean) · [SailSides](Directions/SailSides.lean)

[SailUniform](Directions/SailUniform.lean) · [SailWeights](Directions/SailWeights.lean) · [Saturated](Directions/Saturated.lean) · [Scherk](Directions/Scherk.lean) · [SecantClasses](Directions/SecantClasses.lean) · [SecantCount](Directions/SecantCount.lean)

[SecantDirections](Directions/SecantDirections.lean) · [SecantEnds](Directions/SecantEnds.lean) · [SecantIndex](Directions/SecantIndex.lean) · [SecantIso](Directions/SecantIso.lean) · [SecantModel](Directions/SecantModel.lean) · [SecantPick](Directions/SecantPick.lean)

[SecantTypes](Directions/SecantTypes.lean) · [SecondGrid](Directions/SecondGrid.lean) · [SectorConic](Directions/SectorConic.lean) · [SectorDensity](Directions/SectorDensity.lean) · [SectorGain](Directions/SectorGain.lean) · [SectorHeavy](Directions/SectorHeavy.lean)

[SectorInterval](Directions/SectorInterval.lean) · [SectorMass](Directions/SectorMass.lean) · [SectorRecord](Directions/SectorRecord.lean) · [SectorRectangle](Directions/SectorRectangle.lean) · [SectorRows](Directions/SectorRows.lean) · [SectorShifts](Directions/SectorShifts.lean)

[SectorTeams](Directions/SectorTeams.lean) · [Sequence](Directions/Sequence.lean) · [SevenQuarters](Directions/SevenQuarters.lean) · [Shapes](Directions/Shapes.lean) · [SharpRowsCircle](Directions/SharpRowsCircle.lean) · [SharpRowsCoset](Directions/SharpRowsCoset.lean)

[SharpRowsCross](Directions/SharpRowsCross.lean) · [SharpRowsForced](Directions/SharpRowsForced.lean) · [SharpRowsModel](Directions/SharpRowsModel.lean) · [SharpRowsOne](Directions/SharpRowsOne.lean) · [SharpRowsTwo](Directions/SharpRowsTwo.lean) · [ShortRowsBoundary](Directions/ShortRowsBoundary.lean)

[ShortRowsCharge](Directions/ShortRowsCharge.lean) · [ShortRowsComplete](Directions/ShortRowsComplete.lean) · [ShortRowsCounter](Directions/ShortRowsCounter.lean) · [ShortRowsExact](Directions/ShortRowsExact.lean) · [ShortRowsHost](Directions/ShortRowsHost.lean) · [ShortRowsInvolute](Directions/ShortRowsInvolute.lean)

[ShortRowsKneser](Directions/ShortRowsKneser.lean) · [ShortRowsLift](Directions/ShortRowsLift.lean) · [ShortRowsLine](Directions/ShortRowsLine.lean) · [ShortRowsOrbit](Directions/ShortRowsOrbit.lean) · [ShortRowsPair](Directions/ShortRowsPair.lean) · [ShortRowsParity](Directions/ShortRowsParity.lean)

[ShortRowsRestricted](Directions/ShortRowsRestricted.lean) · [ShortRowsScale](Directions/ShortRowsScale.lean) · [ShortRowsStencil](Directions/ShortRowsStencil.lean) · [ShortRowsThirds](Directions/ShortRowsThirds.lean) · [ShortRowsTwins](Directions/ShortRowsTwins.lean) · [Sidon](Directions/Sidon.lean)

[Sift27Absent](Directions/Sift27Absent.lean) · [Sift27Aligned](Directions/Sift27Aligned.lean) · [Sift27AlignExtract](Directions/Sift27AlignExtract.lean) · [Sift27Anchor](Directions/Sift27Anchor.lean) · [Sift27Balls](Directions/Sift27Balls.lean) · [Sift27Basic](Directions/Sift27Basic.lean)

[Sift27Book](Directions/Sift27Book.lean) · [Sift27Budget](Directions/Sift27Budget.lean) · [Sift27Cap](Directions/Sift27Cap.lean) · [Sift27Cases](Directions/Sift27Cases.lean) · [Sift27Cells](Directions/Sift27Cells.lean) · [Sift27Columns](Directions/Sift27Columns.lean)

[Sift27Compare](Directions/Sift27Compare.lean) · [Sift27Cover](Directions/Sift27Cover.lean) · [Sift27Cross](Directions/Sift27Cross.lean) · [Sift27CrossCount](Directions/Sift27CrossCount.lean) · [Sift27Debit](Directions/Sift27Debit.lean) · [Sift27Delete](Directions/Sift27Delete.lean)

[Sift27Energy](Directions/Sift27Energy.lean) · [Sift27Exceptions](Directions/Sift27Exceptions.lean) · [Sift27Finite](Directions/Sift27Finite.lean) · [Sift27Frame](Directions/Sift27Frame.lean) · [Sift27Greedy](Directions/Sift27Greedy.lean) · [Sift27Labels](Directions/Sift27Labels.lean)

[Sift27Links](Directions/Sift27Links.lean) · [Sift27LocalList](Directions/Sift27LocalList.lean) · [Sift27Nearby](Directions/Sift27Nearby.lean) · [Sift27Neighbors](Directions/Sift27Neighbors.lean) · [Sift27Pins](Directions/Sift27Pins.lean) · [Sift27Power](Directions/Sift27Power.lean)

[Sift27Price](Directions/Sift27Price.lean) · [Sift27Profile](Directions/Sift27Profile.lean) · [Sift27Reduction](Directions/Sift27Reduction.lean) · [Sift27Reject](Directions/Sift27Reject.lean) · [Sift27Rigid](Directions/Sift27Rigid.lean) · [Sift27Rows](Directions/Sift27Rows.lean)

[Sift27Scene](Directions/Sift27Scene.lean) · [Sift27Select](Directions/Sift27Select.lean) · [Sift27Shift](Directions/Sift27Shift.lean) · [Sift27Sparse](Directions/Sift27Sparse.lean) · [Sift27Tripod](Directions/Sift27Tripod.lean) · [Sift27Views](Directions/Sift27Views.lean)

[Sift28Ambient](Directions/Sift28Ambient.lean) · [Sift28Atoms](Directions/Sift28Atoms.lean) · [Sift28Basic](Directions/Sift28Basic.lean) · [Sift28Converge](Directions/Sift28Converge.lean) · [Sift28Dichotomy](Directions/Sift28Dichotomy.lean) · [Sift28Dominance](Directions/Sift28Dominance.lean)

[Sift28Marked](Directions/Sift28Marked.lean) · [Sift28Normalize](Directions/Sift28Normalize.lean) · [Sift28Proportion](Directions/Sift28Proportion.lean) · [Sift28Residual](Directions/Sift28Residual.lean) · [Sift28Retain](Directions/Sift28Retain.lean) · [Sift28Scale](Directions/Sift28Scale.lean)

[Sift28Screen](Directions/Sift28Screen.lean) · [Sift28ScreenDensity](Directions/Sift28ScreenDensity.lean) · [Sift28ScreenUpper](Directions/Sift28ScreenUpper.lean) · [Sift28Third](Directions/Sift28Third.lean) · [Signed](Directions/Signed.lean) · [SignedInverse](Directions/SignedInverse.lean)

[SignTransfer](Directions/SignTransfer.lean) · [SlabCut](Directions/SlabCut.lean) · [SlabDiameter](Directions/SlabDiameter.lean) · [SlabDistance](Directions/SlabDistance.lean) · [SlabFailure](Directions/SlabFailure.lean) · [SlabGate](Directions/SlabGate.lean)

[SlabIntegral](Directions/SlabIntegral.lean) · [SlabLaw](Directions/SlabLaw.lean) · [SlabOptimal](Directions/SlabOptimal.lean) · [SlabPair](Directions/SlabPair.lean) · [SlabPrimitive](Directions/SlabPrimitive.lean) · [SlabProfile](Directions/SlabProfile.lean)

[SlabPush](Directions/SlabPush.lean) · [SlabRanks](Directions/SlabRanks.lean) · [SlabSelection](Directions/SlabSelection.lean) · [SlabSplit](Directions/SlabSplit.lean) · [SlabTail](Directions/SlabTail.lean) · [SmallAxis](Directions/SmallAxis.lean)

[SmallProduct](Directions/SmallProduct.lean) · [SmallShifts](Directions/SmallShifts.lean) · [Solo](Directions/Solo.lean) · [SoloRigid](Directions/SoloRigid.lean) · [SpareFull](Directions/SpareFull.lean) · [SpareSecant](Directions/SpareSecant.lean)

[Spectrum](Directions/Spectrum.lean) · [SpinApart](Directions/SpinApart.lean) · [SpinBalance](Directions/SpinBalance.lean) · [SpinBare](Directions/SpinBare.lean) · [SpinBoundary](Directions/SpinBoundary.lean) · [SpinCatalogue](Directions/SpinCatalogue.lean)

[SpinCenter](Directions/SpinCenter.lean) · [SpinChain](Directions/SpinChain.lean) · [SpinChoose](Directions/SpinChoose.lean) · [SpinClose](Directions/SpinClose.lean) · [SpinComplete](Directions/SpinComplete.lean) · [SpinContinue](Directions/SpinContinue.lean)

[SpinCount](Directions/SpinCount.lean) · [SpinCrossing](Directions/SpinCrossing.lean) · [SpinCutCount](Directions/SpinCutCount.lean) · [SpinDiagonal](Directions/SpinDiagonal.lean) · [SpinDisk](Directions/SpinDisk.lean) · [SpinDivisor](Directions/SpinDivisor.lean)

[SpinDrift](Directions/SpinDrift.lean) · [SpinEllipse](Directions/SpinEllipse.lean) · [SpinEmbed](Directions/SpinEmbed.lean) · [SpinEnds](Directions/SpinEnds.lean) · [SpinExact](Directions/SpinExact.lean) · [SpinExtend](Directions/SpinExtend.lean)

[SpinExtension](Directions/SpinExtension.lean) · [SpinFill](Directions/SpinFill.lean) · [SpinForward](Directions/SpinForward.lean) · [SpinFour](Directions/SpinFour.lean) · [SpinFrame](Directions/SpinFrame.lean) · [SpinFull](Directions/SpinFull.lean)

[SpinGenerator](Directions/SpinGenerator.lean) · [SpinHeight](Directions/SpinHeight.lean) · [SpinIsland](Directions/SpinIsland.lean) · [SpinIsolate](Directions/SpinIsolate.lean) · [SpinLimit](Directions/SpinLimit.lean) · [SpinMany](Directions/SpinMany.lean)

[SpinMiss](Directions/SpinMiss.lean) · [SpinOpposite](Directions/SpinOpposite.lean) · [SpinOrbit](Directions/SpinOrbit.lean) · [SpinOrder](Directions/SpinOrder.lean) · [SpinOrders](Directions/SpinOrders.lean) · [SpinOrient](Directions/SpinOrient.lean)

[SpinPaired](Directions/SpinPaired.lean) · [SpinParity](Directions/SpinParity.lean) · [SpinPenalty](Directions/SpinPenalty.lean) · [SpinPeriod](Directions/SpinPeriod.lean) · [SpinRegion](Directions/SpinRegion.lean) · [SpinRetain](Directions/SpinRetain.lean)

[SpinReverse](Directions/SpinReverse.lean) · [SpinRim](Directions/SpinRim.lean) · [SpinScale](Directions/SpinScale.lean) · [SpinSelect](Directions/SpinSelect.lean) · [SpinShift](Directions/SpinShift.lean) · [SpinShort](Directions/SpinShort.lean)

[SpinSingle](Directions/SpinSingle.lean) · [SpinSymmetric](Directions/SpinSymmetric.lean) · [SpinThird](Directions/SpinThird.lean) · [SpinTrack](Directions/SpinTrack.lean) · [SpinTrial](Directions/SpinTrial.lean) · [SpinTwinCodes](Directions/SpinTwinCodes.lean)

[SpinTwinRows](Directions/SpinTwinRows.lean) · [SpinTwins](Directions/SpinTwins.lean) · [SpinWide](Directions/SpinWide.lean) · [SpinWrap](Directions/SpinWrap.lean) · [SpireCancellation](Directions/SpireCancellation.lean) · [SpireCharges](Directions/SpireCharges.lean)

[SpireDivision](Directions/SpireDivision.lean) · [SpireEntire](Directions/SpireEntire.lean) · [SpireJet](Directions/SpireJet.lean) · [SpireNode](Directions/SpireNode.lean) · [SpirePairs](Directions/SpirePairs.lean) · [SpirePatch](Directions/SpirePatch.lean)

[SpireRank](Directions/SpireRank.lean) · [SpireTransform](Directions/SpireTransform.lean) · [SpireTwice](Directions/SpireTwice.lean) · [Spread](Directions/Spread.lean) · [SpreadBound](Directions/SpreadBound.lean) · [SpreadCapture](Directions/SpreadCapture.lean)

[SpreadCharge](Directions/SpreadCharge.lean) · [SpreadChart](Directions/SpreadChart.lean) · [SpreadCopies](Directions/SpreadCopies.lean) · [SpreadCut](Directions/SpreadCut.lean) · [SpreadDense](Directions/SpreadDense.lean) · [SpreadDensity](Directions/SpreadDensity.lean)

[SpreadDiagram](Directions/SpreadDiagram.lean) · [SpreadEnergy](Directions/SpreadEnergy.lean) · [SpreadExpansion](Directions/SpreadExpansion.lean) · [SpreadFamily](Directions/SpreadFamily.lean) · [SpreadFrame](Directions/SpreadFrame.lean) · [SpreadInverse](Directions/SpreadInverse.lean)

[SpreadLayers](Directions/SpreadLayers.lean) · [SpreadLength](Directions/SpreadLength.lean) · [SpreadLoss](Directions/SpreadLoss.lean) · [SpreadMass](Directions/SpreadMass.lean) · [SpreadObservation](Directions/SpreadObservation.lean) · [SpreadPeel](Directions/SpreadPeel.lean)

[SpreadPool](Directions/SpreadPool.lean) · [SpreadPrincipal](Directions/SpreadPrincipal.lean) · [SpreadRays](Directions/SpreadRays.lean) · [SpreadReadings](Directions/SpreadReadings.lean) · [SpreadScale](Directions/SpreadScale.lean) · [SpreadSeparate](Directions/SpreadSeparate.lean)

[SpreadSlope](Directions/SpreadSlope.lean) · [SpreadSmall](Directions/SpreadSmall.lean) · [SpreadSparse](Directions/SpreadSparse.lean) · [SpreadTable](Directions/SpreadTable.lean) · [SpreadTrace](Directions/SpreadTrace.lean) · [SpreadTransport](Directions/SpreadTransport.lean)

[SpreadWindow](Directions/SpreadWindow.lean) · [Stability](Directions/Stability.lean) · [Statement](Directions/Statement.lean) · [STCross](Directions/STCross.lean) · [STIncidence](Directions/STIncidence.lean) · [STRich](Directions/STRich.lean)

[STSample](Directions/STSample.lean) · [STSegment](Directions/STSegment.lean) · [STWedge](Directions/STWedge.lean) · [SupportDelete](Directions/SupportDelete.lean) · [SweepBands](Directions/SweepBands.lean) · [SweepBranch](Directions/SweepBranch.lean)

[SweepCells](Directions/SweepCells.lean) · [SweepChoice](Directions/SweepChoice.lean) · [SweepConic](Directions/SweepConic.lean) · [SweepCrossings](Directions/SweepCrossings.lean) · [SweepFamily](Directions/SweepFamily.lean) · [SweepFive](Directions/SweepFive.lean)

[SweepLight](Directions/SweepLight.lean) · [SweepOrdinary](Directions/SweepOrdinary.lean) · [SweepRadicals](Directions/SweepRadicals.lean) · [SweepRanks](Directions/SweepRanks.lean) · [SweepScale](Directions/SweepScale.lean) · [SweepSigns](Directions/SweepSigns.lean)

[SweepTies](Directions/SweepTies.lean) · [SweepVariation](Directions/SweepVariation.lean) · [SwitchedRim](Directions/SwitchedRim.lean) · [Symmetries](Directions/Symmetries.lean)

### T

[TangentChords](Directions/TangentChords.lean) · [Tangents](Directions/Tangents.lean) · [TenthAnchors](Directions/TenthAnchors.lean) · [TenthColumns](Directions/TenthColumns.lean) · [TenthCopies](Directions/TenthCopies.lean) · [TenthEnergy](Directions/TenthEnergy.lean)

[TenthEvents](Directions/TenthEvents.lean) · [TenthFraction](Directions/TenthFraction.lean) · [TenthLinear](Directions/TenthLinear.lean) · [TenthMass](Directions/TenthMass.lean) · [TenthParams](Directions/TenthParams.lean) · [TenthPull](Directions/TenthPull.lean)

[TenthRatio](Directions/TenthRatio.lean) · [TenthRecord](Directions/TenthRecord.lean) · [TenthRow](Directions/TenthRow.lean) · [TenthScale](Directions/TenthScale.lean) · [TenthSupport](Directions/TenthSupport.lean) · [TenthTransfer](Directions/TenthTransfer.lean)

[TenthWeight](Directions/TenthWeight.lean) · [Thin](Directions/Thin.lean) · [Third](Directions/Third.lean) · [ThirdBipartite](Directions/ThirdBipartite.lean) · [ThirdBound](Directions/ThirdBound.lean) · [ThirdCover](Directions/ThirdCover.lean)

[ThirdCross](Directions/ThirdCross.lean) · [ThreeDense](Directions/ThreeDense.lean) · [TideCarried](Directions/TideCarried.lean) · [TideTicks](Directions/TideTicks.lean) · [TideUniform](Directions/TideUniform.lean) · [TideVanishing](Directions/TideVanishing.lean)

[Tint28Asymptotic](Directions/Tint28Asymptotic.lean) · [Tint28Circle](Directions/Tint28Circle.lean) · [Tint28Cost](Directions/Tint28Cost.lean) · [Tint28Extend](Directions/Tint28Extend.lean) · [Tint28Group](Directions/Tint28Group.lean) · [Tint28Inner](Directions/Tint28Inner.lean)

[Tint28Joint](Directions/Tint28Joint.lean) · [Tint28Mean](Directions/Tint28Mean.lean) · [Tint28Move](Directions/Tint28Move.lean) · [Tint28Product](Directions/Tint28Product.lean) · [Tint28Real](Directions/Tint28Real.lean) · [Tint28Unit](Directions/Tint28Unit.lean)

[Tint28Weak](Directions/Tint28Weak.lean) · [TorsionCompare](Directions/TorsionCompare.lean) · [TorsionDescent](Directions/TorsionDescent.lean) · [TorsionGraph](Directions/TorsionGraph.lean) · [TorsionMobius](Directions/TorsionMobius.lean) · [TorsionRational](Directions/TorsionRational.lean)

[TorsionSample](Directions/TorsionSample.lean) · [TorsionTransport](Directions/TorsionTransport.lean) · [Trace27Affine](Directions/Trace27Affine.lean) · [Trace27AffineBridge](Directions/Trace27AffineBridge.lean) · [Trace27AngleDomain](Directions/Trace27AngleDomain.lean) · [Trace27AngleMasks](Directions/Trace27AngleMasks.lean)

[Trace27AnglePair](Directions/Trace27AnglePair.lean) · [Trace27Angular](Directions/Trace27Angular.lean) · [Trace27AngularLaw](Directions/Trace27AngularLaw.lean) · [Trace27AngularRN](Directions/Trace27AngularRN.lean) · [Trace27Aperture](Directions/Trace27Aperture.lean) · [Trace27Area](Directions/Trace27Area.lean)

[Trace27AreaField](Directions/Trace27AreaField.lean) · [Trace27Atlas](Directions/Trace27Atlas.lean) · [Trace27AtomicPass](Directions/Trace27AtomicPass.lean) · [Trace27Attach](Directions/Trace27Attach.lean) · [Trace27Averages](Directions/Trace27Averages.lean) · [Trace27Away](Directions/Trace27Away.lean)

[Trace27BandField](Directions/Trace27BandField.lean) · [Trace27Basis](Directions/Trace27Basis.lean) · [Trace27BoxMoment](Directions/Trace27BoxMoment.lean) · [Trace27Canonical](Directions/Trace27Canonical.lean) · [Trace27CDF](Directions/Trace27CDF.lean) · [Trace27Center](Directions/Trace27Center.lean)

[Trace27Choose](Directions/Trace27Choose.lean) · [Trace27Chord](Directions/Trace27Chord.lean) · [Trace27ChordBasic](Directions/Trace27ChordBasic.lean) · [Trace27ChordRadius](Directions/Trace27ChordRadius.lean) · [Trace27ChordRatio](Directions/Trace27ChordRatio.lean) · [Trace27ChordSpectrum](Directions/Trace27ChordSpectrum.lean)

[Trace27ChordThick](Directions/Trace27ChordThick.lean) · [Trace27ClosedRanks](Directions/Trace27ClosedRanks.lean) · [Trace27ClosedWindow](Directions/Trace27ClosedWindow.lean) · [Trace27CloudAxes](Directions/Trace27CloudAxes.lean) · [Trace27CloudBoundary](Directions/Trace27CloudBoundary.lean) · [Trace27CloudCount](Directions/Trace27CloudCount.lean)

[Trace27CloudScreen](Directions/Trace27CloudScreen.lean) · [Trace27CloudWeak](Directions/Trace27CloudWeak.lean) · [Trace27CodedPass](Directions/Trace27CodedPass.lean) · [Trace27Column](Directions/Trace27Column.lean) · [Trace27Compact](Directions/Trace27Compact.lean) · [Trace27Conclusion](Directions/Trace27Conclusion.lean)

[Trace27Cone](Directions/Trace27Cone.lean) · [Trace27ConeRate](Directions/Trace27ConeRate.lean) · [Trace27Countable](Directions/Trace27Countable.lean) · [Trace27Cover](Directions/Trace27Cover.lean) · [Trace27CutEnergy](Directions/Trace27CutEnergy.lean) · [Trace27Decompose](Directions/Trace27Decompose.lean)

[Trace27Delete](Directions/Trace27Delete.lean) · [Trace27Density](Directions/Trace27Density.lean) · [Trace27Differentiation](Directions/Trace27Differentiation.lean) · [Trace27Diffuse](Directions/Trace27Diffuse.lean) · [Trace27Dilate](Directions/Trace27Dilate.lean) · [Trace27EdgeCoordinates](Directions/Trace27EdgeCoordinates.lean)

[Trace27EdgeDensity](Directions/Trace27EdgeDensity.lean) · [Trace27Endpoint](Directions/Trace27Endpoint.lean) · [Trace27EnergyBill](Directions/Trace27EnergyBill.lean) · [Trace27EntropyAngle](Directions/Trace27EntropyAngle.lean) · [Trace27EntropyBasic](Directions/Trace27EntropyBasic.lean) · [Trace27EntropyDifferential](Directions/Trace27EntropyDifferential.lean)

[Trace27EntropyDivergence](Directions/Trace27EntropyDivergence.lean) · [Trace27EntropyField](Directions/Trace27EntropyField.lean) · [Trace27EntropyGrid](Directions/Trace27EntropyGrid.lean) · [Trace27EntropyIncrement](Directions/Trace27EntropyIncrement.lean) · [Trace27EntropyLimit](Directions/Trace27EntropyLimit.lean) · [Trace27EntropyLocal](Directions/Trace27EntropyLocal.lean)

[Trace27EntropyLower](Directions/Trace27EntropyLower.lean) · [Trace27EntropyNull](Directions/Trace27EntropyNull.lean) · [Trace27EntropyPoint](Directions/Trace27EntropyPoint.lean) · [Trace27EntropySmall](Directions/Trace27EntropySmall.lean) · [Trace27EntropyUniform](Directions/Trace27EntropyUniform.lean) · [Trace27EveryWindow](Directions/Trace27EveryWindow.lean)

[Trace27Extend](Directions/Trace27Extend.lean) · [Trace27Extract](Directions/Trace27Extract.lean) · [Trace27Finite](Directions/Trace27Finite.lean) · [Trace27Gate](Directions/Trace27Gate.lean) · [Trace27GridAverage](Directions/Trace27GridAverage.lean) · [Trace27GridCoarea](Directions/Trace27GridCoarea.lean)

[Trace27GridDeficit](Directions/Trace27GridDeficit.lean) · [Trace27GridDerivative](Directions/Trace27GridDerivative.lean) · [Trace27GridExterior](Directions/Trace27GridExterior.lean) · [Trace27GridMap](Directions/Trace27GridMap.lean) · [Trace27GridMesh](Directions/Trace27GridMesh.lean) · [Trace27GridOffset](Directions/Trace27GridOffset.lean)

[Trace27GridSign](Directions/Trace27GridSign.lean) · [Trace27GridSlope](Directions/Trace27GridSlope.lean) · [Trace27GridStream](Directions/Trace27GridStream.lean) · [Trace27GridStrip](Directions/Trace27GridStrip.lean) · [Trace27GridTile](Directions/Trace27GridTile.lean) · [Trace27GridWalls](Directions/Trace27GridWalls.lean)

[Trace27GridZero](Directions/Trace27GridZero.lean) · [Trace27Height](Directions/Trace27Height.lean) · [Trace27Inactive](Directions/Trace27Inactive.lean) · [Trace27Incident](Directions/Trace27Incident.lean) · [Trace27Internal](Directions/Trace27Internal.lean) · [Trace27Invert](Directions/Trace27Invert.lean)

[Trace27Jacobian](Directions/Trace27Jacobian.lean) · [Trace27Joined](Directions/Trace27Joined.lean) · [Trace27Label](Directions/Trace27Label.lean) · [Trace27LabelUpper](Directions/Trace27LabelUpper.lean) · [Trace27Law](Directions/Trace27Law.lean) · [Trace27LayerPair](Directions/Trace27LayerPair.lean)

[Trace27LayerWeight](Directions/Trace27LayerWeight.lean) · [Trace27Levels](Directions/Trace27Levels.lean) · [Trace27LogLayer](Directions/Trace27LogLayer.lean) · [Trace27LogLimit](Directions/Trace27LogLimit.lean) · [Trace27MassCap](Directions/Trace27MassCap.lean) · [Trace27Median](Directions/Trace27Median.lean)

[Trace27Mesh](Directions/Trace27Mesh.lean) · [Trace27Moving](Directions/Trace27Moving.lean) · [Trace27Near](Directions/Trace27Near.lean) · [Trace27Normal](Directions/Trace27Normal.lean) · [Trace27Normalize](Directions/Trace27Normalize.lean) · [Trace27NullLevel](Directions/Trace27NullLevel.lean)

[Trace27Observation](Directions/Trace27Observation.lean) · [Trace27ObservedMeasure](Directions/Trace27ObservedMeasure.lean) · [Trace27OffDiagonal](Directions/Trace27OffDiagonal.lean) · [Trace27OneRow](Directions/Trace27OneRow.lean) · [Trace27OpenRect](Directions/Trace27OpenRect.lean) · [Trace27Ordered](Directions/Trace27Ordered.lean)

[Trace27OrdinaryBand](Directions/Trace27OrdinaryBand.lean) · [Trace27OrdinaryInput](Directions/Trace27OrdinaryInput.lean) · [Trace27OrdinarySharp](Directions/Trace27OrdinarySharp.lean) · [Trace27Pair](Directions/Trace27Pair.lean) · [Trace27PartEnergy](Directions/Trace27PartEnergy.lean) · [Trace27Pass](Directions/Trace27Pass.lean)

[Trace27ProjectedMass](Directions/Trace27ProjectedMass.lean) · [Trace27Projection](Directions/Trace27Projection.lean) · [Trace27ProjectTests](Directions/Trace27ProjectTests.lean) · [Trace27Proportions](Directions/Trace27Proportions.lean) · [Trace27Pullback](Directions/Trace27Pullback.lean) · [Trace27Quantile](Directions/Trace27Quantile.lean)

[Trace27RadialBand](Directions/Trace27RadialBand.lean) · [Trace27RadialData](Directions/Trace27RadialData.lean) · [Trace27RadialPoint](Directions/Trace27RadialPoint.lean) · [Trace27Ramp](Directions/Trace27Ramp.lean) · [Trace27RankOne](Directions/Trace27RankOne.lean) · [Trace27Raw](Directions/Trace27Raw.lean)

[Trace27Rays](Directions/Trace27Rays.lean) · [Trace27RectExt](Directions/Trace27RectExt.lean) · [Trace27Reflect](Directions/Trace27Reflect.lean) · [Trace27Residual](Directions/Trace27Residual.lean) · [Trace27Restore](Directions/Trace27Restore.lean) · [Trace27Right](Directions/Trace27Right.lean)

[Trace27Round](Directions/Trace27Round.lean) · [Trace27RowBudget](Directions/Trace27RowBudget.lean) · [Trace27RowMeasure](Directions/Trace27RowMeasure.lean) · [Trace27SampleLaw](Directions/Trace27SampleLaw.lean) · [Trace27SampleLimit](Directions/Trace27SampleLimit.lean) · [Trace27Samples](Directions/Trace27Samples.lean)

[Trace27Screen](Directions/Trace27Screen.lean) · [Trace27ScreenAtom](Directions/Trace27ScreenAtom.lean) · [Trace27ScreenLimit](Directions/Trace27ScreenLimit.lean) · [Trace27Secant](Directions/Trace27Secant.lean) · [Trace27Select](Directions/Trace27Select.lean) · [Trace27Separate](Directions/Trace27Separate.lean)

[Trace27SharpBridge](Directions/Trace27SharpBridge.lean) · [Trace27Singleton](Directions/Trace27Singleton.lean) · [Trace27Singular](Directions/Trace27Singular.lean) · [Trace27SliceLaw](Directions/Trace27SliceLaw.lean) · [Trace27Stencil](Directions/Trace27Stencil.lean) · [Trace27Strip](Directions/Trace27Strip.lean)

[Trace27Teams](Directions/Trace27Teams.lean) · [Trace27Threshold](Directions/Trace27Threshold.lean) · [Trace27Tilt](Directions/Trace27Tilt.lean) · [Trace27Tiny](Directions/Trace27Tiny.lean) · [Trace27Trim](Directions/Trace27Trim.lean) · [Trace27Typical](Directions/Trace27Typical.lean)

[Trace27Unit](Directions/Trace27Unit.lean) · [Trace27Unweight](Directions/Trace27Unweight.lean) · [Trace27Variance](Directions/Trace27Variance.lean) · [Trace27Weak](Directions/Trace27Weak.lean) · [Trace27Wedge](Directions/Trace27Wedge.lean) · [Trace27WedgeLimit](Directions/Trace27WedgeLimit.lean)

[Trace27Weight](Directions/Trace27Weight.lean) · [Trace27Zoom](Directions/Trace27Zoom.lean) · [TraceFamily](Directions/TraceFamily.lean) · [TraceFive](Directions/TraceFive.lean) · [Transversal](Directions/Transversal.lean) · [TriangleCapacity](Directions/TriangleCapacity.lean)

[TriangleFloor](Directions/TriangleFloor.lean) · [TriangleGap](Directions/TriangleGap.lean) · [TriangleMaximizers](Directions/TriangleMaximizers.lean) · [TriangleRigidity](Directions/TriangleRigidity.lean) · [TriangleSpectrum](Directions/TriangleSpectrum.lean) · [TriangleStaircase](Directions/TriangleStaircase.lean)

[TrimmedMotion](Directions/TrimmedMotion.lean) · [Turn28Extract](Directions/Turn28Extract.lean) · [Turn28Finite](Directions/Turn28Finite.lean) · [Turn28Limits](Directions/Turn28Limits.lean) · [Turn28Measure](Directions/Turn28Measure.lean) · [Turn28Retained](Directions/Turn28Retained.lean)

[Turn28Unit](Directions/Turn28Unit.lean) · [Twin](Directions/Twin.lean) · [TwinAngle](Directions/TwinAngle.lean) · [TwinArc](Directions/TwinArc.lean) · [TwinClass](Directions/TwinClass.lean) · [TwinIndex](Directions/TwinIndex.lean)

[TwinIso](Directions/TwinIso.lean) · [TwinList](Directions/TwinList.lean) · [TwinMotion](Directions/TwinMotion.lean) · [TwinNormal](Directions/TwinNormal.lean) · [TwinOrbit](Directions/TwinOrbit.lean) · [TwinPerp](Directions/TwinPerp.lean)

[TwinSecant](Directions/TwinSecant.lean) · [TwinTest](Directions/TwinTest.lean) · [TwoAtom](Directions/TwoAtom.lean) · [TwoExceptions](Directions/TwoExceptions.lean) · [TwoMissing](Directions/TwoMissing.lean) · [TwoRecurrences](Directions/TwoRecurrences.lean)

[TypeConjugate](Directions/TypeConjugate.lean) · [TypeCount](Directions/TypeCount.lean) · [TypeFixed](Directions/TypeFixed.lean) · [TypeFour](Directions/TypeFour.lean) · [TypeInverse](Directions/TypeInverse.lean) · [TypeMotion](Directions/TypeMotion.lean)

[TypeOdd](Directions/TypeOdd.lean) · [TypePower](Directions/TypePower.lean) · [TypeReal](Directions/TypeReal.lean) · [TypeRotate](Directions/TypeRotate.lean) · [TypeSign](Directions/TypeSign.lean) · [TypeSquare](Directions/TypeSquare.lean)

[TypeSteps](Directions/TypeSteps.lean) · [TypeUnique](Directions/TypeUnique.lean)

### U

[Unbounded](Directions/Unbounded.lean) · [UngarBand](Directions/UngarBand.lean) · [UngarDirection](Directions/UngarDirection.lean) · [UngarMiddle](Directions/UngarMiddle.lean) · [UngarMirror](Directions/UngarMirror.lean) · [UngarOutside](Directions/UngarOutside.lean)

[UngarPacking](Directions/UngarPacking.lean) · [UngarReach](Directions/UngarReach.lean) · [UngarReversal](Directions/UngarReversal.lean) · [UngarSeam](Directions/UngarSeam.lean) · [UngarShrink](Directions/UngarShrink.lean) · [UngarSlots](Directions/UngarSlots.lean)

[UngarWindow](Directions/UngarWindow.lean) · [UnitGroup](Directions/UnitGroup.lean) · [Upper](Directions/Upper.lean)

### V

[Vandermonde](Directions/Vandermonde.lean) · [ViewBridge](Directions/ViewBridge.lean) · [ViewBudget](Directions/ViewBudget.lean) · [ViewConic](Directions/ViewConic.lean) · [ViewCut](Directions/ViewCut.lean) · [ViewEnergy](Directions/ViewEnergy.lean)

[ViewMajority](Directions/ViewMajority.lean) · [ViewPeel](Directions/ViewPeel.lean) · [ViewRow](Directions/ViewRow.lean) · [ViewThreshold](Directions/ViewThreshold.lean) · [ViewTwo](Directions/ViewTwo.lean) · [VisibleArc](Directions/VisibleArc.lean)

[VistaChord](Directions/VistaChord.lean) · [VistaCompare](Directions/VistaCompare.lean) · [VistaDerivative](Directions/VistaDerivative.lean) · [VistaInterpolation](Directions/VistaInterpolation.lean) · [VistaLog](Directions/VistaLog.lean) · [VistaMark](Directions/VistaMark.lean)

[VistaPencil](Directions/VistaPencil.lean) · [VistaScale](Directions/VistaScale.lean) · [VistaSeparation](Directions/VistaSeparation.lean) · [VistaSphere](Directions/VistaSphere.lean) · [Volterra27Affine](Directions/Volterra27Affine.lean) · [Volterra27Atlas](Directions/Volterra27Atlas.lean)

[Volterra27Benefit](Directions/Volterra27Benefit.lean) · [Volterra27Clipping](Directions/Volterra27Clipping.lean) · [Volterra27Comparison](Directions/Volterra27Comparison.lean) · [Volterra27Cross](Directions/Volterra27Cross.lean) · [Volterra27First](Directions/Volterra27First.lean) · [Volterra27Fold](Directions/Volterra27Fold.lean)

[Volterra27Inverse](Directions/Volterra27Inverse.lean) · [Volterra27Median](Directions/Volterra27Median.lean) · [Volterra27Moment](Directions/Volterra27Moment.lean) · [Volterra27Normalized](Directions/Volterra27Normalized.lean) · [Volterra27Outer](Directions/Volterra27Outer.lean) · [Volterra27Polynomial](Directions/Volterra27Polynomial.lean)

[Volterra27Sampled](Directions/Volterra27Sampled.lean) · [Volterra27Saving](Directions/Volterra27Saving.lean) · [Volterra27Shape](Directions/Volterra27Shape.lean) · [Volterra27Test](Directions/Volterra27Test.lean) · [Volterra27Transfer](Directions/Volterra27Transfer.lean) · [Volterra27Translate](Directions/Volterra27Translate.lean)

[Volterra27Velocity](Directions/Volterra27Velocity.lean) · [Volterra27Whole](Directions/Volterra27Whole.lean)

### W

[Widest](Directions/Widest.lean) · [Winding](Directions/Winding.lean) · [Window](Directions/Window.lean) · [WireAdjacent](Directions/WireAdjacent.lean) · [WireAfter](Directions/WireAfter.lean) · [WireAperture](Directions/WireAperture.lean)

[WireArms](Directions/WireArms.lean) · [WireBarrier](Directions/WireBarrier.lean) · [WireBlend](Directions/WireBlend.lean) · [WireBlockModel](Directions/WireBlockModel.lean) · [WireBoard](Directions/WireBoard.lean) · [WireBranch](Directions/WireBranch.lean)

[WireBudget](Directions/WireBudget.lean) · [WireCert](Directions/WireCert.lean) · [WireCheap](Directions/WireCheap.lean) · [WireClip](Directions/WireClip.lean) · [WireCollide](Directions/WireCollide.lean) · [WireCompare](Directions/WireCompare.lean)

[WireCorridor](Directions/WireCorridor.lean) · [WireCover](Directions/WireCover.lean) · [WireCube](Directions/WireCube.lean) · [WireCut](Directions/WireCut.lean) · [WireDepart](Directions/WireDepart.lean) · [WireEdge](Directions/WireEdge.lean)

[WireEnlarge](Directions/WireEnlarge.lean) · [WireExchange](Directions/WireExchange.lean) · [WireExplicit](Directions/WireExplicit.lean) · [WireExtend](Directions/WireExtend.lean) · [WireExtract](Directions/WireExtract.lean) · [WireFacing](Directions/WireFacing.lean)

[WireFar](Directions/WireFar.lean) · [WireFlight](Directions/WireFlight.lean) · [WireFlood](Directions/WireFlood.lean) · [WireFraction](Directions/WireFraction.lean) · [WireGrid](Directions/WireGrid.lean) · [WireGuard](Directions/WireGuard.lean)

[WireHeavy](Directions/WireHeavy.lean) · [WireHoles](Directions/WireHoles.lean) · [WireJoin](Directions/WireJoin.lean) · [WireLanes](Directions/WireLanes.lean) · [WireLayers](Directions/WireLayers.lean) · [WireLengths](Directions/WireLengths.lean)

[WireLevel](Directions/WireLevel.lean) · [WireLighted](Directions/WireLighted.lean) · [WireLimit](Directions/WireLimit.lean) · [WireLinear](Directions/WireLinear.lean) · [WireLitCover](Directions/WireLitCover.lean) · [WireLoad](Directions/WireLoad.lean)

[WireLocal](Directions/WireLocal.lean) · [WireLong](Directions/WireLong.lean) · [WireLoss](Directions/WireLoss.lean) · [WireMarked](Directions/WireMarked.lean) · [WireMedium](Directions/WireMedium.lean) · [WireMotion](Directions/WireMotion.lean)

[WireNarrow](Directions/WireNarrow.lean) · [WireNearby](Directions/WireNearby.lean) · [WireOrder](Directions/WireOrder.lean) · [WireOutline](Directions/WireOutline.lean) · [WirePack](Directions/WirePack.lean) · [WirePaint](Directions/WirePaint.lean)

[WireParam](Directions/WireParam.lean) · [WireParity](Directions/WireParity.lean) · [WirePaths](Directions/WirePaths.lean) · [WirePencil](Directions/WirePencil.lean) · [WirePiece](Directions/WirePiece.lean) · [WirePolygon](Directions/WirePolygon.lean)

[WirePool](Directions/WirePool.lean) · [WireProtected](Directions/WireProtected.lean) · [WireQuiet](Directions/WireQuiet.lean) · [WireRail](Directions/WireRail.lean) · [WireRegions](Directions/WireRegions.lean) · [WireRepeat](Directions/WireRepeat.lean)

[WireRetain](Directions/WireRetain.lean) · [WireRoutes](Directions/WireRoutes.lean) · [WireRuler](Directions/WireRuler.lean) · [WireSafe](Directions/WireSafe.lean) · [WireSamples](Directions/WireSamples.lean) · [WireScale](Directions/WireScale.lean)

[WireScaled](Directions/WireScaled.lean) · [WireSeed](Directions/WireSeed.lean) · [WireSelect](Directions/WireSelect.lean) · [WireSlide](Directions/WireSlide.lean) · [WireSpan](Directions/WireSpan.lean) · [WireSpare](Directions/WireSpare.lean)

[WireSplit](Directions/WireSplit.lean) · [WireSquare](Directions/WireSquare.lean) · [WireSteady](Directions/WireSteady.lean) · [WireStencil](Directions/WireStencil.lean) · [WireStrip](Directions/WireStrip.lean) · [WireSurvey](Directions/WireSurvey.lean)

[WireSwap](Directions/WireSwap.lean) · [WireTail](Directions/WireTail.lean) · [WireTieCost](Directions/WireTieCost.lean) · [WireTrace](Directions/WireTrace.lean) · [WireTraffic](Directions/WireTraffic.lean) · [WireTransfer](Directions/WireTransfer.lean)

[WireUnits](Directions/WireUnits.lean) · [WireWeight](Directions/WireWeight.lean) · [WireWindow](Directions/WireWindow.lean) · [WireWing](Directions/WireWing.lean) · [WireWronskian](Directions/WireWronskian.lean)

### Vendor

[Vendor.Bajnok.Both](Directions/Vendor/Bajnok/Both.lean) · [Vendor.Bajnok.Bound](Directions/Vendor/Bajnok/Bound.lean) · [Vendor.Bajnok.Compare](Directions/Vendor/Bajnok/Compare.lean) · [Vendor.Bajnok.Degenerate](Directions/Vendor/Bajnok/Degenerate.lean) · [Vendor.Bajnok.Delta](Directions/Vendor/Bajnok/Delta.lean) · [Vendor.Bajnok.Fifth](Directions/Vendor/Bajnok/Fifth.lean)

[Vendor.Bajnok.Frame](Directions/Vendor/Bajnok/Frame.lean) · [Vendor.Bajnok.Head](Directions/Vendor/Bajnok/Head.lean) · [Vendor.Bajnok.Isolate](Directions/Vendor/Bajnok/Isolate.lean) · [Vendor.Bajnok.Lifts](Directions/Vendor/Bajnok/Lifts.lean) · [Vendor.Bajnok.Local](Directions/Vendor/Bajnok/Local.lean) · [Vendor.Bajnok.Ratio](Directions/Vendor/Bajnok/Ratio.lean)

[Vendor.Bajnok.Reduction](Directions/Vendor/Bajnok/Reduction.lean) · [Vendor.Bajnok.Reverse](Directions/Vendor/Bajnok/Reverse.lean) · [Vendor.Bajnok.Runs](Directions/Vendor/Bajnok/Runs.lean) · [Vendor.Bajnok.Shape](Directions/Vendor/Bajnok/Shape.lean) · [Vendor.Bajnok.Single](Directions/Vendor/Bajnok/Single.lean) · [Vendor.Bajnok.Spectrum](Directions/Vendor/Bajnok/Spectrum.lean)

[Vendor.Bajnok.Step](Directions/Vendor/Bajnok/Step.lean) · [Vendor.Bajnok.Uniform](Directions/Vendor/Bajnok/Uniform.lean) · [Vendor.Bajnok.Wang](Directions/Vendor/Bajnok/Wang.lean) · [Vendor.PaperLib.Kneser](Directions/Vendor/PaperLib/Kneser.lean)
