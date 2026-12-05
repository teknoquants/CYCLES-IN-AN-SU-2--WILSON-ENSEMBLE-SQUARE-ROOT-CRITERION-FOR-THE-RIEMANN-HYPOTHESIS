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

import Research.Tracking
import E2b.Transfer

/-! The reverse implication uses the Mellin and ordinary-zeta ODE argument in
`E2b.Parent`. For the external forward estimates, see NIST DLMF 25.16.4
(https://dlmf.nist.gov/25.16.E4) and Schoenfeld, Mathematics of Computation 30
(1976), Theorem 10, (6.2), doi:10.1090/S0025-5718-1976-0457374-X.
The latter is used with the weaker starting cutoff 74. -/
noncomputable section
namespace WilsonAnalytic

open Filter Asymptotics WilsonTracking

/-- Absolute discrepancy between the ordinary reference and the new mean at finite cutoffs. -/
theorem ordinary_mean_budget {x : ℝ} (hx : 1 ≤ x) :
    |Chebyshev.psi x - G x| ≤ 2*(Real.log x)^3/(Real.log 2)^2 + 1/2 := by
  obtain ⟨hpos, hbound⟩ := arithmetic_envelope hx
  have htrack := uniform_tracking hx
  have hsum := abs_add_le (Chebyshev.psi x - S x) (S x - G x)
  rw [sub_add_sub_cancel, abs_of_nonneg hpos] at hsum
  have hfloor : 0 ≤ 1/(⌊x⌋₊:ℝ) := by positivity
  linarith

/-- A quantitative buffer on the logarithmic square-root scale, valid from two. -/
theorem ordinary_mean_log_scale {x : ℝ} (hx : 2 ≤ x) :
    |Chebyshev.psi x - G x| ≤ (9 / (2*(Real.log 2)^2))*WilsonExample.scale x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2log : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsqrt : 1 ≤ Real.sqrt x := by
    calc
      (1:ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hscale : (Real.log 2)^2 ≤ WilsonExample.scale x := by
    dsimp [WilsonExample.scale]
    calc
      _ ≤ (Real.log x)^2 := pow_le_pow_left₀ hlog.le h2log 2
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hsqrt
  have hcube := WilsonExample.logCubeToScale x hx
  calc
    _ ≤ 2*(Real.log x)^3/(Real.log 2)^2 + 1/2 := ordinary_mean_budget (by linarith)
    _ = (4*(Real.log x)^3 + (Real.log 2)^2)/(2*(Real.log 2)^2) := by
      field_simp [hlog.ne'] <;> ring
    _ ≤ (9*WilsonExample.scale x)/(2*(Real.log 2)^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hcube, hscale]
    _ = _ := by ring

/-- The two ordinary centering properties transfer with no analytic premise. -/
theorem centering_comparison : WilsonParent.PsiError ↔ Close G id := by
  have bridge := close_transitive arithmetic_tracks field_tracks
  change Close Chebyshev.psi id ↔ Close G id
  exact ⟨fun h => close_transitive (close_symmetric bridge) h,
         fun h => close_transitive bridge h⟩

/-- For this mean field, square-root centering rules out zeta zeros unconditionally
as an implication. No Chebyshev equivalence is supplied to this theorem. -/
theorem mean_centering_requires_rh (h : Close G id) : RiemannHypothesis :=
  WilsonParent.squareRootPsiRequiresRH (centering_comparison.mpr h)

theorem mean_centering_excludes_zeros (h : Close G id) :
    ∀ s ∈ WilsonParent.rightHalf, WilsonParent.regularizedZeta s ≠ 0 :=
  WilsonParent.zeroExclusionIffRH.mpr (mean_centering_requires_rh h)

/-- Only the classical forward estimate is a parameter of the new biconditional. -/
theorem square_root_criterion
    (publishedForward : RiemannHypothesis → WilsonParent.PsiError) :
    RiemannHypothesis ↔ Close G id :=
  ⟨fun h => centering_comparison.mp (publishedForward h), mean_centering_requires_rh⟩

/-- A fixed logarithmic allowance is absorbed by every positive power. -/
theorem logarithmic_implies_epsilon_family (F : ℝ → ℝ)
    (h : (fun x : ℝ => F x-x) =O[atTop]
      (fun x : ℝ => x^(1/2 : ℝ)*(Real.log x)^2)) : Close F id := by
  intro ε hε
  have hl : (fun x : ℝ => (Real.log x)^2) =O[atTop] (fun x : ℝ => x^ε) := by
    simpa only [Real.rpow_natCast] using (isLittleO_log_rpow_rpow_atTop (2:ℕ) hε).isBigO
  apply h.trans
  apply ((isBigO_refl (fun x : ℝ => x^(1/2 : ℝ)) atTop).mul hl).congr' (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (Real.rpow_add hx _ _).symm

theorem mean_logarithmic_centering_requires_rh
    (h : (fun x : ℝ => G x-x) =O[atTop]
      (fun x : ℝ => x^(1/2 : ℝ)*(Real.log x)^2)) : RiemannHypothesis :=
  mean_centering_requires_rh (logarithmic_implies_epsilon_family G h)

/-- Explicit arithmetic-to-field transfer on the sharper scale. The numerical
constant and cutoff in Schoenfeld's theorem may be instantiated here. -/
theorem transfer_log_constant {x K : ℝ} (hx : 2 ≤ x)
    (arithmetic : |Chebyshev.psi x - x| ≤ K * WilsonExample.scale x) :
    |G x - x| ≤ (K + 9/(2*(Real.log 2)^2))*WilsonExample.scale x := by
  have hsum := abs_add_le (G x-Chebyshev.psi x) (Chebyshev.psi x-x)
  rw [sub_add_sub_cancel, abs_sub_comm (G x) (Chebyshev.psi x)] at hsum
  rw [add_mul]
  linarith [ordinary_mean_log_scale hx]

/-- The logarithmic version of the title criterion with the precise external
Schoenfeld statement as its only named arithmetic input. -/
theorem logarithmic_criterion
    (publishedSchoenfeld : RiemannHypothesis → ∀ x : ℝ, 74 ≤ x →
      |Chebyshev.psi x - x| ≤ (1/(8*Real.pi))*WilsonExample.scale x) :
    RiemannHypothesis ↔ (fun x : ℝ => G x-x) =O[atTop]
      (fun x : ℝ => x^(1/2 : ℝ)*(Real.log x)^2) := by
  refine ⟨fun rh => ?_, mean_logarithmic_centering_requires_rh⟩
  apply IsBigO.of_bound (1/(8*Real.pi) + 9/(2*(Real.log 2)^2))
  filter_upwards [eventually_ge_atTop (74:ℝ)] with x hx
  have h := transfer_log_constant (by linarith : 2 ≤ x) (publishedSchoenfeld rh x hx)
  simp only [Real.norm_eq_abs]
  rw [← Real.sqrt_eq_rpow, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  exact h

end WilsonAnalytic
end

#print axioms WilsonAnalytic.ordinary_mean_budget
#print axioms WilsonAnalytic.ordinary_mean_log_scale
#print axioms WilsonAnalytic.centering_comparison
#print axioms WilsonAnalytic.mean_centering_requires_rh
#print axioms WilsonAnalytic.mean_centering_excludes_zeros
#print axioms WilsonAnalytic.square_root_criterion
#print axioms WilsonAnalytic.logarithmic_implies_epsilon_family
#print axioms WilsonAnalytic.mean_logarithmic_centering_requires_rh
#print axioms WilsonAnalytic.transfer_log_constant
#print axioms WilsonAnalytic.logarithmic_criterion

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
