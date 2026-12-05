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

Original strip and arithmetic formalization: Roger Cooperman and A.E. Petrunina V.V., DOI 10.5281/zenodo.24723822. Mathematical code retained from public commit 2ebd754de9b8317166da12872caf5af3811f93e3.
-/

import E2b

#print axioms WilsonExample.recoverRelative
#print axioms WilsonExample.reconstruct
#print axioms WilsonExample.changeFrame
#print axioms WilsonExample.signedLoop
#print axioms WilsonExample.wholeLoop
#print axioms WilsonExample.circleCharacter
#print axioms WilsonExample.haarTest
#print axioms WilsonExample.normalizedMixture
#print axioms WilsonExample.groupedAction
#print axioms WilsonExample.zeroAction
#print axioms WilsonExample.normDirectionLoss
#print axioms WilsonExample.perturbedNumerator
#print axioms WilsonExample.phaseNorm
#print axioms WilsonExample.phaseLoss
#print axioms WilsonExample.diagonalSpecialUnitary
#print axioms WilsonExample.chordSquare
#print axioms WilsonExample.powerChord
#print axioms WilsonExample.powerTraceDeficit
#print axioms WilsonExample.phaseAtTwo
#print axioms WilsonExample.phaseAtThree
#print axioms WilsonExample.weightNonnegative
#print axioms WilsonExample.fluxEndpoints
#print axioms WilsonExample.fluxDerivative
#print axioms WilsonExample.radialIdentity
#print axioms WilsonExample.remainderNonnegative
#print axioms WilsonExample.massPositive
#print axioms WilsonExample.radialMeanBound
#print axioms WilsonExample.alignedConstant
#print axioms WilsonExample.defectIntegralBounds
#print axioms WilsonExample.expectedPower
#print axioms WilsonExample.alignedMatching
#print axioms WilsonExample.firstMomentBalanced
#print axioms WilsonExample.cycleZero
#print axioms WilsonExample.coefficientSum
#print axioms WilsonExample.matchingIdentity
#print axioms WilsonExample.psiRows
#print axioms WilsonExample.finiteTransfer
#print axioms WilsonExample.rowSquareBound
#print axioms WilsonExample.integerLogBudget
#print axioms WilsonExample.rowLogBudget
#print axioms WilsonExample.reciprocalStep
#print axioms WilsonExample.integerBudget
#print axioms WilsonExample.primeBudget
#print axioms WilsonExample.logarithmicMatching
#print axioms WilsonExample.explicitPower
#print axioms WilsonExample.explicitMatching
#print axioms WilsonExample.floorMatching
#print axioms WilsonExample.logCubeToScale
#print axioms WilsonExample.explicitRealBudget
#print axioms WilsonExample.budgetScale
#print axioms WilsonExample.explicitWindowTransfer
#print axioms WilsonExample.reverseWindowTransfer
#print axioms WilsonExample.conditionalRH
#print axioms WilsonExample.opposedLower
#print axioms WilsonExample.balancedLower
#print axioms WilsonExample.opposedPoint
#print axioms WilsonExample.binomialControl
#print axioms WilsonExample.balancedFiniteLower
#print axioms WilsonExample.fourCycles
#print axioms WilsonExample.fourMismatch
#print axioms WilsonExample.fourInputs
#print axioms WilsonExample.twoEndpointControl
#print axioms WilsonExample.sameObservationRisk
#print axioms WilsonExample.integerCellTest
#print axioms WilsonExample.stripDetAligned
#print axioms WilsonExample.stripDetBalanced
#print axioms WilsonExample.scalarFactorization
#print axioms WilsonExample.firstFourCoefficient
#print axioms WilsonExample.splitBulkRepeats
#print axioms WilsonExample.geometricCap
#print axioms WilsonExample.intervalTailBudget
#print axioms WilsonExample.sameFieldCost
#print axioms WilsonExample.cosineIntegral
#print axioms WilsonExample.balancedMass
#print axioms WilsonExample.normalizedCharacter
#print axioms WilsonExample.sineSquareFrequency
#print axioms WilsonExample.balancedFrequency
#print axioms WilsonExample.balancedHarmonics
#print axioms WilsonExample.balancedRow
#print axioms WilsonExample.balancedSquareProjection
#print axioms WilsonExample.readTrace
#print axioms WilsonExample.readInteger
#print axioms WilsonExample.traceSpacing
#print axioms WilsonExample.decodeSeparation
#print axioms WilsonExample.windSum
#print axioms WilsonExample.windSumBound
#print axioms WilsonParent.regularizedEntire
#print axioms WilsonParent.zeroExclusionIffRH
#print axioms WilsonParent.mellinErrorAnalytic
#print axioms WilsonParent.arithmeticMellinIdentity
#print axioms WilsonParent.analyticODEExclusion
#print axioms WilsonParent.squareRootPsiRequiresRH
#print axioms WilsonParent.logarithmicSquareRootRequiresRH
#print axioms WilsonParent.weightedTransferToPsi
#print axioms WilsonParent.wilsonTransferNecessity

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
