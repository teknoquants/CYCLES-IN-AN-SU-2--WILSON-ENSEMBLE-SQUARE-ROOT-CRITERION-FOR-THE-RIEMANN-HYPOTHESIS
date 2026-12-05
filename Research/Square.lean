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

/-! Gauge changes on a four-edge square and the normalization of its two-class Gibbs law. -/
noncomputable section
namespace WilsonSquare
open WilsonTracking

/-- The four vertex frames cancel around a closed plaquette. -/
theorem square_frame {Γ : Type*} [Group Γ] (g₀ g₁ g₂ g₃ a b c d : Γ) :
    (g₀*a*g₁⁻¹)*(g₁*b*g₂⁻¹)*(g₂*c*g₃⁻¹)*(g₃*d*g₀⁻¹) =
      g₀*(a*b*c*d)*g₀⁻¹ := by
  group

/-- A single conjugating frame persists at every winding. -/
theorem frame_power {Γ : Type*} [Group Γ] (g a : Γ) (k : ℕ) :
    (g*a*g⁻¹)^k = g*a^k*g⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; group

/-- Cyclicity removes the conjugation from a matrix trace. -/
theorem trace_frame (g a v : Matrix (Fin 2) (Fin 2) ℂ) (h : v*g=1) :
    Matrix.trace (g*a*v) = Matrix.trace a := by
  rw [Matrix.trace_mul_comm (g*a) v, ← Matrix.mul_assoc, h, one_mul]

/-- An elementary two-point Boltzmann normalization, valid at any real strength. -/
theorem gibbs_weights (t : ℝ) :
    Real.exp (-t)/(Real.exp t + Real.exp (-t)) = 1/(1+Real.exp (2*t)) := by
  rw [Real.exp_neg, two_mul, Real.exp_add]
  have ht := Real.exp_pos t
  field_simp
  ring

theorem phase_re_positive {p : ℕ} (hp : 2 ≤ p) : 0 < (phase p).re := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  change 0 < ((p:ℝ)^2-1)/((p:ℝ)^2+1)
  apply div_pos _ (by positivity)
  nlinarith [sq_nonneg ((p:ℝ)-2)]

def beta (p : ℕ) : ℝ := Real.log ((p:ℝ)^4-1)/(2*(phase p).re)

/-- For the prescribed strength the Gibbs negative-class probability equals precisely p⁻⁴. -/
theorem gibbs_calibration {p : ℕ} (hp : 2 ≤ p) :
    Real.exp (-(beta p * (phase p).re)) /
      (Real.exp (beta p * (phase p).re) + Real.exp (-(beta p * (phase p).re))) =
      defect p := by
  rw [gibbs_weights]
  have ha := (phase_re_positive hp).ne'
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h4 : (1:ℝ) < (p:ℝ)^4 := by nlinarith [sq_nonneg ((p:ℝ)^2-2)]
  have hlog : 2*(beta p*(phase p).re) = Real.log ((p:ℝ)^4-1) := by
    unfold beta
    field_simp
  rw [hlog, Real.exp_log (by linarith), show 1+((p:ℝ)^4-1) = (p:ℝ)^4 by ring]
  rfl

/-- At unit phase +1 the first 2m windings give m defects, each of size two. -/
theorem real_phase_pairs (m : ℕ) : signedRow (1 : ℂ) (2*m) = 2*(m:ℝ) := by
  induction m with
  | zero => simp [signedRow]
  | succ m ih =>
    have hp : (-(1:ℂ))^(2*m) = 1 := by
      rw [pow_mul]
      norm_num
    have hodd : (-(1:ℂ))^(2*m+1) = -1 := by rw [pow_succ,hp]; ring
    have heven : (-(1:ℂ))^(2*m+1+1) = 1 := by rw [pow_succ,hodd]; ring
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    unfold signedRow at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    simp [hodd,heven]
    ring

/-- At the first cutoff a negative sign gives an individual discrepancy exceeding one half. -/
theorem first_negative_sample (b : ℕ → Bool) (hb : b 2 = true) :
    S 2-sample b 2 = (6/5)*Real.log 2 ∧ 1/2 < S 2-sample b 2 := by
  have hp : Nat.primesLE 2 = {2} := by decide
  have hk : Nat.log 2 2 = 1 := by decide
  have he : S 2-sample b 2 = (6/5)*Real.log 2 := by
    norm_num [S,sample,hp,hk,rowS,phase,hb]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  linarith [Real.log_two_gt_d9]

end WilsonSquare
end

#print axioms WilsonSquare.square_frame
#print axioms WilsonSquare.frame_power
#print axioms WilsonSquare.trace_frame
#print axioms WilsonSquare.gibbs_weights
#print axioms WilsonSquare.phase_re_positive
#print axioms WilsonSquare.gibbs_calibration
#print axioms WilsonSquare.real_phase_pairs
#print axioms WilsonSquare.first_negative_sample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
