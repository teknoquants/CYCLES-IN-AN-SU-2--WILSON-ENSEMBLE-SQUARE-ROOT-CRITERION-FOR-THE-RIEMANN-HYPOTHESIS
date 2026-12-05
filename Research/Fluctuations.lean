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
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open WilsonTracking

namespace WilsonBoard

local instance : IsProbabilityMeasure fieldLaw := by
  unfold fieldLaw
  infer_instance

/-- Contribution from one component in state b. The true state is a central sign flip. -/
def rowValue (N p : ℕ) (b : Bool) : ℝ :=
  Real.log p * rowS (if b then -phase p else phase p) (p.log N)

/-- Positive-minus-negative row difference; it may have either sign. -/
def rowAmplitude (N p : ℕ) : ℝ :=
  rowValue N p false - rowValue N p true

private theorem bool_L2 (f : Bool → ℝ) (μ : Measure Bool) [IsFiniteMeasure μ] :
    MemLp f 2 μ := by
  apply MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (max |f false| |f true|)
  filter_upwards with b
  cases b <;> simp [Real.norm_eq_abs]

private theorem evalRow_L2 (N p : ℕ) :
    MemLp (fun ω : ℕ → Bool => rowValue N p (ω p)) 2 fieldLaw :=
  (bool_L2 (rowValue N p) (signLaw p)).comp_measurePreserving
    (measurePreserving_eval_infinitePi signLaw p)

/-- Every selected cutoff is square integrable under the specified product law. -/
theorem sample_L2 (x : ℝ) : MemLp (fun ω => sample ω x) 2 fieldLaw :=
by
  let N := ⌊x⌋₊
  change MemLp (fun ω : ℕ → Bool => ∑ p ∈ N.primesLE, rowValue N p (ω p)) 2 fieldLaw
  exact memLp_finsetSum _ (fun p _ => evalRow_L2 N p)

/-- An arbitrary observable on a two-point Bernoulli space has an explicit variance. -/
theorem two_state_variance (f : Bool → ℝ) (q : unitInterval) :
    variance f (bernoulliMeasure true false q) =
      (q:ℝ)*(1-(q:ℝ))*(f false - f true)^2 := by
  rw [variance_eq_sub (bool_L2 f _), integral_bernoulliMeasure, integral_bernoulliMeasure]
  simp only [Pi.pow_apply, smul_eq_mul]
  ring

/-- Variance of the finite Wilson-cycle tally on the countable product probability space. -/
theorem sample_variance (x : ℝ) :
    variance (fun ω => sample ω x) fieldLaw =
      ∑ p ∈ ⌊x⌋₊.primesLE, defect p*(1-defect p)*(rowAmplitude ⌊x⌋₊ p)^2 := by
  let N := ⌊x⌋₊
  let X (p : ℕ) (ω : ℕ → Bool) := rowValue N p (ω p)
  have hs : (fun ω => sample ω x) = ∑ p ∈ N.primesLE, X p := by
    ext ω
    simp [sample, X, rowValue, N]
  have hi : iIndepFun X fieldLaw :=
    iIndepFun_infinitePi (P := signLaw) (fun i => measurable_of_countable (rowValue N i))
  have hpair : Set.Pairwise (N.primesLE : Set ℕ) (fun p q => IndepFun (X p) (X q) fieldLaw) := by
    intro p hp q hq hne
    exact hi.indepFun hne
  rw [hs, IndepFun.variance_sum (X := X) (s := N.primesLE) (fun p _ => evalRow_L2 N p) hpair]
  apply sum_congr rfl
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  have heval := (measurePreserving_eval_infinitePi signLaw p).variance_fun_comp
    (measurable_of_countable (rowValue N p)).aemeasurable
  change variance (fun ω : ℕ → Bool => rowValue N p (ω p)) (Measure.infinitePi signLaw) = _
  rw [heval]
  unfold signLaw
  rw [two_state_variance]
  simp [weight,hprime,rowAmplitude,N]

/-- A row is bounded independently of the number of included windings. -/
theorem amplitude_bound {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    |rowAmplitude N p| ≤ Real.log p*p := by
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have him : 0 < (phase p).im := by
    change 0 < 2*p/((p:ℝ)^2+1)
    positivity
  have hid : rowAmplitude N p = Real.log p * signedRow (phase p) (p.log N) := by
    simp [rowAmplitude,rowValue,signedRow,rowS,sum_sub_distrib,mul_sub]
  rw [hid, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg p)
  apply (row_magnitude (phase_unit p) him _).trans
  change 1/(2*(p:ℝ)/((p:ℝ)^2+1)) ≤ p
  field_simp
  nlinarith

private theorem variance_row_bound {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    defect p * (1-defect p) * (rowAmplitude N p)^2 ≤ (Real.log p)^2/(p:ℝ)^2 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hd := (defect_probability hp).1
  have ha := pow_le_pow_left₀ (abs_nonneg _) (amplitude_bound hp N) 2
  rw [sq_abs] at ha
  calc
    _ ≤ defect p * (rowAmplitude N p)^2 := by nlinarith [sq_nonneg (defect p * rowAmplitude N p)]
    _ ≤ defect p * (Real.log p * (p:ℝ))^2 := mul_le_mul_of_nonneg_left ha hd.le
    _ = _ := by
      unfold defect
      field_simp

/-- Elementary comparison with a convergent numerical p-series independent of arithmetic RH. -/
theorem log_majorant {p : ℕ} (hp : 0 < p) :
    (Real.log p)^2/(p:ℝ)^2 ≤ 16*(p:ℝ)^(-(3/2):ℝ) := by
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hl : Real.log p ≤ 4*(p:ℝ)^(1/4:ℝ) := by
    linarith [Real.log_le_rpow_div (Nat.cast_nonneg p) (by norm_num : 0 < (1/4:ℝ))]
  have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg p) hl 2
  calc
    _ ≤ (4*(p:ℝ)^(1/4:ℝ))^2 / (p:ℝ)^2 :=
      div_le_div_of_nonneg_right hsq (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg p) (1/4:ℝ) 2]
      rw [show (1/4:ℝ)*((2:ℕ):ℝ) = 1/2 by norm_num]
      apply (div_eq_iff (by positivity : (p:ℝ)^2 ≠ 0)).2
      rw [show ((p:ℝ)^2) = (p:ℝ)^(2:ℝ) by norm_num]
      rw [mul_assoc, ← Real.rpow_add hpr, show (-(3/2):ℝ)+2=1/2 by norm_num]
      ring

def varianceBudget : ℝ := ∑' n : ℕ, 16*(n:ℝ)^(-(3/2):ℝ)

theorem varianceBudget_summable : Summable (fun n : ℕ => 16*(n:ℝ)^(-(3/2):ℝ)) :=
  (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1)).mul_left _

/-- All real cutoffs satisfy the same variance bound. -/
theorem variance_uniform (x : ℝ) : variance (fun ω => sample ω x) fieldLaw ≤ varianceBudget := by
  rw [sample_variance]
  calc
    _ ≤ ∑ p ∈ ⌊x⌋₊.primesLE, 16*(p:ℝ)^(-(3/2):ℝ) := by
      apply sum_le_sum
      intro p hp
      have hprime := (Nat.mem_primesLE.mp hp).2
      exact (variance_row_bound hprime.two_le _).trans (log_majorant hprime.pos)
    _ ≤ _ := varianceBudget_summable.sum_le_tsum _ (fun p _ => by positivity)

/-- Integration here is over the genuine field law, and G is its proven mean. -/
theorem mean_square_centered (x : ℝ) :
    ∫ ω, (sample ω x-G x)^2 ∂fieldLaw ≤ varianceBudget := by
  have v := variance_uniform x
  rw [variance_eq_integral (sample_L2 x).aemeasurable,expected_tally] at v
  exact v

/-- At each cutoff the probability of an ensemble fluctuation beyond t is uniformly controlled. -/
theorem fluctuation_probability (x t : ℝ) (ht : 0 < t) :
    fieldLaw {ω | t ≤ |sample ω x-G x|} ≤ ENNReal.ofReal (varianceBudget/t^2) := by
  have h := meas_ge_le_variance_div_sq (sample_L2 x) ht
  rw [expected_tally] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (variance_uniform x) (sq_nonneg t)))


/-- Mean-square error against the deterministic prime-labelled tally splits exactly into
sampling variance and squared discrepancy of the ensemble mean. -/
theorem bias_variance (x : ℝ) :
    ∫ ω, (sample ω x-S x)^2 ∂fieldLaw =
      variance (fun ω => sample ω x) fieldLaw + (G x-S x)^2 := by
  let H : (ℕ → Bool) → ℝ := fun ω => sample ω x-S x
  have hm : MemLp H 2 fieldLaw := (sample_L2 x).sub (memLp_const (S x))
  have hid : (∫ ω, H ω ∂fieldLaw) = G x-S x := by
    dsimp [H]
    rw [integral_sub ((sample_L2 x).integrable (by norm_num)) (integrable_const (S x)),
      expected_tally,integral_const,smul_eq_mul]
    simp
  have v := variance_eq_sub hm
  change variance H fieldLaw = (∫ ω, (H ω)^2 ∂fieldLaw)-(∫ ω, H ω ∂fieldLaw)^2 at v
  rw [hid,show variance H fieldLaw = variance (fun ω => sample ω x) fieldLaw from
    variance_sub_const (sample_L2 x).aestronglyMeasurable (S x)] at v
  change (∫ ω, (H ω)^2 ∂fieldLaw) = _
  linarith

theorem mean_square_tracking {x : ℝ} (hx : 1 ≤ x) :
    ∫ ω, (sample ω x-S x)^2 ∂fieldLaw ≤ varianceBudget+1/4 := by
  rw [bias_variance]
  have ht := uniform_tracking hx
  have hab : |G x-S x| ≤ 1/2 := by
    rw [abs_sub_comm]
    linarith [show 0 ≤ 1/(⌊x⌋₊:ℝ) by positivity]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at hsq
  linarith [variance_uniform x]

theorem variance_at_two : variance (fun ω => sample ω 2) fieldLaw = (27/320)*(Real.log 2)^2 := by
  rw [sample_variance]
  have hp : Nat.primesLE 2 = {2} := by decide
  have hk : Nat.log 2 2 = 1 := by decide
  norm_num [hp,hk,rowAmplitude,rowValue,rowS,phase,defect]
  ring


end WilsonBoard
end

#print axioms WilsonBoard.sample_L2
#print axioms WilsonBoard.two_state_variance
#print axioms WilsonBoard.sample_variance
#print axioms WilsonBoard.amplitude_bound
#print axioms WilsonBoard.log_majorant
#print axioms WilsonBoard.varianceBudget_summable
#print axioms WilsonBoard.variance_uniform
#print axioms WilsonBoard.mean_square_centered
#print axioms WilsonBoard.fluctuation_probability
#print axioms WilsonBoard.bias_variance
#print axioms WilsonBoard.mean_square_tracking
#print axioms WilsonBoard.variance_at_two

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
