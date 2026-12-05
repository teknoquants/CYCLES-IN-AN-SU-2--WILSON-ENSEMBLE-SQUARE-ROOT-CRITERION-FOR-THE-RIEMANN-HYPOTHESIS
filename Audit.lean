/-
Citation: Roger Cooperman and A.E. Petrunina V.V. (2026). Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis. XISOSIS, Vienna. GitHub https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS. DOI https://doi.org/10.5281/zenodo.24872028.

Work: Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis

MIT License

Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Previously released W2 materials retain their own attribution.
-/
import Research

#print axioms WilsonAnalytic.centering_comparison
#print axioms WilsonAnalytic.logarithmic_criterion
#print axioms WilsonAnalytic.logarithmic_implies_epsilon_family
#print axioms WilsonAnalytic.mean_centering_excludes_zeros
#print axioms WilsonAnalytic.mean_centering_requires_rh
#print axioms WilsonAnalytic.mean_logarithmic_centering_requires_rh
#print axioms WilsonAnalytic.ordinary_mean_budget
#print axioms WilsonAnalytic.ordinary_mean_log_scale
#print axioms WilsonAnalytic.square_root_criterion
#print axioms WilsonAnalytic.transfer_log_constant
#print axioms WilsonBoard.amplitude_bound
#print axioms WilsonBoard.bias_variance
#print axioms WilsonBoard.fluctuation_probability
#print axioms WilsonBoard.log_majorant
#print axioms WilsonBoard.mean_square_centered
#print axioms WilsonBoard.mean_square_tracking
#print axioms WilsonBoard.sample_L2
#print axioms WilsonBoard.sample_variance
#print axioms WilsonBoard.two_state_variance
#print axioms WilsonBoard.varianceBudget_summable
#print axioms WilsonBoard.variance_at_two
#print axioms WilsonBoard.variance_uniform
#print axioms WilsonExample.alignedConstant
#print axioms WilsonExample.alignedMatching
#print axioms WilsonExample.balancedFiniteLower
#print axioms WilsonExample.balancedFrequency
#print axioms WilsonExample.balancedHarmonics
#print axioms WilsonExample.balancedLower
#print axioms WilsonExample.balancedMass
#print axioms WilsonExample.balancedRow
#print axioms WilsonExample.balancedSquareProjection
#print axioms WilsonExample.binomialControl
#print axioms WilsonExample.budgetScale
#print axioms WilsonExample.changeFrame
#print axioms WilsonExample.chordSquare
#print axioms WilsonExample.circleCharacter
#print axioms WilsonExample.coefficientSum
#print axioms WilsonExample.conditionalRH
#print axioms WilsonExample.cosineIntegral
#print axioms WilsonExample.cycleZero
#print axioms WilsonExample.decodeSeparation
#print axioms WilsonExample.defectIntegralBounds
#print axioms WilsonExample.diagonalSpecialUnitary
#print axioms WilsonExample.expectedPower
#print axioms WilsonExample.explicitMatching
#print axioms WilsonExample.explicitPower
#print axioms WilsonExample.explicitRealBudget
#print axioms WilsonExample.explicitWindowTransfer
#print axioms WilsonExample.finiteTransfer
#print axioms WilsonExample.firstFourCoefficient
#print axioms WilsonExample.firstMomentBalanced
#print axioms WilsonExample.floorMatching
#print axioms WilsonExample.fluxDerivative
#print axioms WilsonExample.fluxEndpoints
#print axioms WilsonExample.fourCycles
#print axioms WilsonExample.fourInputs
#print axioms WilsonExample.fourMismatch
#print axioms WilsonExample.geometricCap
#print axioms WilsonExample.groupedAction
#print axioms WilsonExample.haarTest
#print axioms WilsonExample.integerBudget
#print axioms WilsonExample.integerCellTest
#print axioms WilsonExample.integerLogBudget
#print axioms WilsonExample.intervalTailBudget
#print axioms WilsonExample.logCubeToScale
#print axioms WilsonExample.logarithmicMatching
#print axioms WilsonExample.massPositive
#print axioms WilsonExample.matchingIdentity
#print axioms WilsonExample.normDirectionLoss
#print axioms WilsonExample.normalizedCharacter
#print axioms WilsonExample.normalizedMixture
#print axioms WilsonExample.opposedLower
#print axioms WilsonExample.opposedPoint
#print axioms WilsonExample.perturbedNumerator
#print axioms WilsonExample.phaseAtThree
#print axioms WilsonExample.phaseAtTwo
#print axioms WilsonExample.phaseLoss
#print axioms WilsonExample.phaseNorm
#print axioms WilsonExample.powerChord
#print axioms WilsonExample.powerTraceDeficit
#print axioms WilsonExample.primeBudget
#print axioms WilsonExample.psiRows
#print axioms WilsonExample.radialIdentity
#print axioms WilsonExample.radialMeanBound
#print axioms WilsonExample.readInteger
#print axioms WilsonExample.readTrace
#print axioms WilsonExample.reciprocalStep
#print axioms WilsonExample.reconstruct
#print axioms WilsonExample.recoverRelative
#print axioms WilsonExample.remainderNonnegative
#print axioms WilsonExample.reverseWindowTransfer
#print axioms WilsonExample.rowLogBudget
#print axioms WilsonExample.rowSquareBound
#print axioms WilsonExample.sameFieldCost
#print axioms WilsonExample.sameObservationRisk
#print axioms WilsonExample.scalarFactorization
#print axioms WilsonExample.signedLoop
#print axioms WilsonExample.sineSquareFrequency
#print axioms WilsonExample.splitBulkRepeats
#print axioms WilsonExample.stripDetAligned
#print axioms WilsonExample.stripDetBalanced
#print axioms WilsonExample.traceSpacing
#print axioms WilsonExample.twoEndpointControl
#print axioms WilsonExample.weightNonnegative
#print axioms WilsonExample.wholeLoop
#print axioms WilsonExample.windSum
#print axioms WilsonExample.windSumBound
#print axioms WilsonExample.zeroAction
#print axioms WilsonParent.analyticODEExclusion
#print axioms WilsonParent.arithmeticMellinIdentity
#print axioms WilsonParent.logarithmicSquareRootRequiresRH
#print axioms WilsonParent.mellinErrorAnalytic
#print axioms WilsonParent.regularizedEntire
#print axioms WilsonParent.squareRootPsiRequiresRH
#print axioms WilsonParent.weightedTransferToPsi
#print axioms WilsonParent.wilsonTransferNecessity
#print axioms WilsonParent.zeroExclusionIffRH
#print axioms WilsonSquare.first_negative_sample
#print axioms WilsonSquare.frame_power
#print axioms WilsonSquare.gibbs_calibration
#print axioms WilsonSquare.gibbs_weights
#print axioms WilsonSquare.phase_re_positive
#print axioms WilsonSquare.real_phase_pairs
#print axioms WilsonSquare.square_frame
#print axioms WilsonSquare.trace_frame
#print axioms WilsonStrip.cellWidthBound
#print axioms WilsonStrip.centredImage
#print axioms WilsonStrip.centredInverse
#print axioms WilsonStrip.constantKernel
#print axioms WilsonStrip.distinctIndicatorMeans
#print axioms WilsonStrip.exteriorMomentSplit
#print axioms WilsonStrip.fibreRecovery
#print axioms WilsonStrip.interiorNormBound
#print axioms WilsonStrip.poissonCompatibility
#print axioms WilsonStrip.rootedTrace
#print axioms WilsonStrip.sameFieldFinite
#print axioms WilsonStrip.stripCounts
#print axioms WilsonStrip.transitionGauge
#print axioms WilsonStrip.transitionPowers
#print axioms WilsonTracking.arithmetic_envelope
#print axioms WilsonTracking.arithmetic_tracks
#print axioms WilsonTracking.center_holonomy
#print axioms WilsonTracking.close_symmetric
#print axioms WilsonTracking.close_transitive
#print axioms WilsonTracking.defect_probability
#print axioms WilsonTracking.expected_tally
#print axioms WilsonTracking.explicit_tracking
#print axioms WilsonTracking.field_tracks
#print axioms WilsonTracking.finite_flips_track
#print axioms WilsonTracking.first_cutoff
#print axioms WilsonTracking.holonomy_SU2
#print axioms WilsonTracking.imaginary_step
#print axioms WilsonTracking.marginal_probability
#print axioms WilsonTracking.matrix_mixture
#print axioms WilsonTracking.mixture_difference
#print axioms WilsonTracking.phase_unit
#print axioms WilsonTracking.prescribed_phases_tracking
#print axioms WilsonTracking.realized_rh_iff
#print axioms WilsonTracking.realized_tracking
#print axioms WilsonTracking.rh_iff_field_centered
#print axioms WilsonTracking.row_magnitude
#print axioms WilsonTracking.row_telescope
#print axioms WilsonTracking.row_tracking
#print axioms WilsonTracking.sample_rh_almost_surely
#print axioms WilsonTracking.sample_tracks_almost_surely
#print axioms WilsonTracking.trace_winding
#print axioms WilsonTracking.uniform_tracking
#print axioms WilsonTracking.winding_loss
#print axioms WilsonWindows.centered_window_rate
#print axioms WilsonWindows.field_deficit_tends_to_infinity
#print axioms WilsonWindows.prime_two_row
#print axioms WilsonWindows.rational_prime_two_lower
#print axioms WilsonWindows.reconciliation_band
#print axioms WilsonWindows.rh_window_law
#print axioms WilsonWindows.window_relative_bound
#print axioms WilsonWindows.window_tracking
#print axioms WilsonWindows.window_tracking_lt_one
#print axioms WilsonWindows.worked_window

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
