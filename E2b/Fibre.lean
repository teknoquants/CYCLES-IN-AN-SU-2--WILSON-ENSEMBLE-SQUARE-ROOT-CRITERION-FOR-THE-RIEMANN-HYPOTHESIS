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

import Mathlib

open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Topology Matrix
set_option maxHeartbeats 1600000

namespace WilsonExample










noncomputable def radialWeight (s u : ℝ) : ℝ := Real.exp (s*Real.cos u)*Real.sin u^2

noncomputable def radialMass (s : ℝ) : ℝ := ∫ u in 0..Real.pi, radialWeight s u

noncomputable def lostMass (s : ℝ) : ℝ := ∫ u in 0..Real.pi, (1-Real.cos u)*radialWeight s u

noncomputable def remainderMass (s : ℝ) : ℝ := ∫ u in 0..Real.pi, (1-Real.cos u)^2*Real.exp (s*Real.cos u)

noncomputable def flux (s u : ℝ) : ℝ := Real.exp (s*Real.cos u)*Real.sin u*(1-Real.cos u)

theorem weightNonnegative (s u : ℝ) : 0 ≤ radialWeight s u := by unfold radialWeight; positivity

theorem fluxEndpoints (s : ℝ) : flux s 0=0 ∧ flux s Real.pi=0 := by simp [flux]

theorem fluxDerivative (s u : ℝ) :
    HasDerivAt (flux s) ((3/2)*radialWeight s u -
        (1/2)*((1-Real.cos u)^2*Real.exp (s*Real.cos u))-s*((1-Real.cos u)*radialWeight s u)) u := by
  have he := ((Real.hasDerivAt_cos u).const_mul s).exp
  have hd := (he.mul (Real.hasDerivAt_sin u)).mul ((hasDerivAt_const u (1:ℝ)).sub (Real.hasDerivAt_cos u))
  convert hd using 1
  · rfl
  simp only [Pi.mul_apply, Pi.sub_apply]
  unfold radialWeight
  have h := Real.sin_sq_add_cos_sq u
  linear_combination (Real.exp (s*Real.cos u)/2)*h

theorem radialIdentity (s : ℝ) : s*lostMass s=(3/2)*radialMass s-(1/2)*remainderMass s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=Real.pi) (fun u _ => fluxDerivative s u)
    (by apply Continuous.intervalIntegrable; unfold radialWeight; fun_prop)
  rw [(fluxEndpoints s).1,(fluxEndpoints s).2,sub_zero] at h
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] at h
  · simp only [intervalIntegral.integral_const_mul] at h
    unfold lostMass radialMass remainderMass
    linarith
  all_goals apply Continuous.intervalIntegrable; try unfold radialWeight
  all_goals fun_prop

theorem remainderNonnegative (s : ℝ) : 0≤remainderMass s := by
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro t _
  positivity

theorem massPositive (s : ℝ) : 0<radialMass s := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=Real.pi) Real.pi_pos.le
    (f:=fun t : ℝ => Real.exp (-|s|)*Real.sin t^2) (g:=radialWeight s)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold radialWeight; fun_prop)
    (fun t _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (show -(|s|) ≤ s * Real.cos t by
        have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg s)
        rw [← abs_mul,mul_one] at h1
        exact (abs_le.mp h1).1)) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul,integral_sin_sq] at h
  simp at h
  unfold radialMass
  exact lt_of_lt_of_le (by positivity) h

theorem radialMeanBound (s : ℝ) (hs : 0<s) : lostMass s/radialMass s ≤ 3/(2*s) := by
  have h := radialIdentity s
  have hr := remainderNonnegative s
  have hm := massPositive s
  apply (div_le_div_iff₀ hm (by positivity : 0<2*s)).2
  nlinarith

theorem alignedConstant (beta p : ℝ) (hb : 0<beta) (hp : 0<p) :
    3/(2*(2*beta*p^2))=(3/(4*beta))/p^2 := by field_simp; ring

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
