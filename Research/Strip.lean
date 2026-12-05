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
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace WilsonStrip

open Finset

/-- Two rows of vertices, two horizontal rows of edges, and one row of rungs. -/
theorem stripCounts (m : ℕ) :
    Fintype.card (Fin 2 × Fin (m + 1)) = 2 * m + 2 ∧
    Fintype.card ((Fin 2 × Fin m) ⊕ Fin (m + 1)) = 3 * m + 1 ∧
    Fintype.card (Fin 2 × ((Fin 2 × Fin m) ⊕ Fin (m + 1))) = 6 * m + 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
  omega

/-- Relative transport and the first face give all face holonomies. -/
def fibreEquiv (G I : Type*) [Group G] : (G × (I → G)) ≃ (G × (I → G)) where
  toFun q := (q.1, fun j => q.1 * q.2 j)
  invFun q := (q.1, fun j => q.1⁻¹ * q.2 j)
  left_inv q := by cases q; simp
  right_inv q := by cases q; simp

theorem fibreRecovery {G I : Type*} [Group G] (x : G) (w : I → G) :
    (fibreEquiv G I).symm ((fibreEquiv G I) (x, w)) = (x, w) :=
  Equiv.symm_apply_apply _ _

/-- The Bernoulli mean in ordered state coordinates 0,1. -/
def bernoulliMean (q : ℝ) (f : ℝ × ℝ) : ℝ := (1 - q) * f.1 + q * f.2

/-- Positive conditional generator, with the stated gap on the centred line. -/
def generator (q : ℝ) (f : ℝ × ℝ) : ℝ × ℝ :=
  ((f.1 - bernoulliMean q f)/64, (f.2 - bernoulliMean q f)/64)

theorem centredImage (q : ℝ) (f : ℝ × ℝ) : bernoulliMean q (generator q f) = 0 := by
  simp [generator, bernoulliMean]
  ring

theorem centredInverse (q : ℝ) (f : ℝ × ℝ) (h : bernoulliMean q f = 0) :
    64 * (generator q f).1 = f.1 ∧ 64 * (generator q f).2 = f.2 := by
  simp [generator, h]
  constructor <;> ring

theorem constantKernel (q c : ℝ) : generator q (c,c) = (0,0) := by
  ext <;> simp [generator, bernoulliMean] <;> ring

theorem distinctIndicatorMeans :
    bernoulliMean (1/4) (0,1) = 1/4 ∧ bernoulliMean (3/4) (0,1) = 3/4 := by
  norm_num [bernoulliMean]

/-- A Poisson equation is soluble precisely for the actual conditional mean. -/
theorem poissonCompatibility (q : ℝ) (f : ℝ × ℝ) (c : ℝ) :
    (∃ u : ℝ × ℝ, generator q u = (f.1 - c, f.2 - c)) ↔ c = bernoulliMean q f := by
  constructor
  · rintro ⟨u, hu⟩
    have h₀ := centredImage q u
    rw [hu] at h₀
    simp only [bernoulliMean] at h₀ ⊢
    nlinarith
  · rintro rfl
    refine ⟨(64 * f.1, 64 * f.2), ?_⟩
    ext <;> simp [generator, bernoulliMean] <;> ring

open MeasureTheory
open scoped ENNReal

/-- A countable field-cost sum with summable mean costs is finite on almost every field. -/
theorem sameFieldFinite {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) (cost : I → Ω → ℝ≥0∞) (hmeas : ∀ i, AEMeasurable (cost i) μ)
    (hsum : (∑' i, ∫⁻ ω, cost i ω ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, (∑' i, cost i ω) < ∞ := by
  apply ae_lt_top' (AEMeasurable.tsum hmeas)
  rwa [lintegral_tsum hmeas]

/-- Adjacency with weights on the entering arc. -/
def transition {E R : Type*} [Zero R] (allowed : E → E → Prop) [DecidableRel allowed]
    (weight : E → R) : Matrix E E R := fun e f => if allowed e f then weight f else 0

theorem transitionGauge {E V R : Type*} [Fintype E] [DecidableEq E] [Semiring R]
    (allowed : E → E → Prop) [DecidableRel allowed] (head tail : E → V)
    (join : ∀ e f, allowed e f → head e = tail f) (g : V → Rˣ) (u : E → R) :
    transition allowed (fun f => (g (tail f) : R) * u f * ((g (head f))⁻¹ : Rˣ)) =
      Matrix.diagonal (fun e => (g (head e) : R)) * transition allowed u *
      Matrix.diagonal (fun f => (((g (head f))⁻¹ : Rˣ) : R)) := by
  ext e f
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : allowed e f
  · simp [transition, h, join e f h]
  · simp [transition, h]

theorem exteriorMomentSplit {d : ℕ} (z : Fin d → ℂ) (R : ℝ) (n : ℕ) :
    (∑ i, z i ^ n) = (∑ i, if R < ‖z i‖ then z i ^ n else 0) +
      ∑ i, if ‖z i‖ ≤ R then z i ^ n else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : R < ‖z i‖
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem interiorNormBound {d : ℕ} (z : Fin d → ℂ) (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ‖∑ i, if ‖z i‖ ≤ R then z i ^ n else 0‖ ≤ (d : ℝ) * R ^ n := by
  calc
    _ ≤ ∑ i : Fin d, ‖if ‖z i‖ ≤ R then z i ^ n else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, R ^ n := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ‖z i‖ ≤ R
      · simpa [h, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) h n
      · simp [h, pow_nonneg hR]
    _ = _ := by simp

/-- A constant on a half-open cell incurs at least half its width in uniform error. -/
theorem cellWidthBound (a b v C : ℝ) (hab : a < b)
    (h : ∀ x : ℝ, a ≤ x → x < b → |v - x| ≤ C) : (b-a)/2 ≤ C := by
  have ha := h a le_rfl hab
  have hc : 0 ≤ C := (abs_nonneg _).trans ha
  by_contra! hbad
  let t := (a + 2*C + b)/2
  have hat : a ≤ t := by dsimp [t]; linarith
  have htb : t < b := by dsimp [t]; linarith
  have h₁ := (abs_le.mp ha).2
  have h₂ := (abs_le.mp (h t hat htb)).1
  dsimp [t] at h₂
  linarith

/-- Total weight of allowed paths with prescribed first and last arc state. -/
def pathWeight {E R : Type*} [Fintype E] [DecidableEq E] [Semiring R]
    (allowed : E → E → Prop) [DecidableRel allowed] (weight : E → R) : ℕ → E → E → R
  | 0, e, f => if e = f then 1 else 0
  | n+1, e, f => ∑ a, pathWeight allowed weight n e a * transition allowed weight a f

theorem transitionPowers {E R : Type*} [Fintype E] [DecidableEq E] [Semiring R]
    (allowed : E → E → Prop) [DecidableRel allowed] (weight : E → R) (n : ℕ) :
    ∀ e f, (transition allowed weight ^ n) e f = pathWeight allowed weight n e f := by
  induction n with
  | zero => intro e f; simp [pathWeight, Matrix.one_apply]
  | succ n ih => intro e f; simp only [pow_succ, Matrix.mul_apply, pathWeight, ih]

theorem rootedTrace {E R : Type*} [Fintype E] [DecidableEq E] [Semiring R]
    (allowed : E → E → Prop) [DecidableRel allowed] (weight : E → R) (n : ℕ) :
    Matrix.trace (transition allowed weight ^ n) = ∑ e, pathWeight allowed weight n e e := by
  simp [Matrix.trace, Matrix.diag, transitionPowers]

end WilsonStrip

#print axioms WilsonStrip.stripCounts
#print axioms WilsonStrip.fibreRecovery
#print axioms WilsonStrip.centredImage
#print axioms WilsonStrip.centredInverse
#print axioms WilsonStrip.constantKernel
#print axioms WilsonStrip.distinctIndicatorMeans
#print axioms WilsonStrip.poissonCompatibility
#print axioms WilsonStrip.sameFieldFinite
#print axioms WilsonStrip.transitionGauge
#print axioms WilsonStrip.exteriorMomentSplit
#print axioms WilsonStrip.interiorNormBound
#print axioms WilsonStrip.cellWidthBound
#print axioms WilsonStrip.transitionPowers
#print axioms WilsonStrip.rootedTrace

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
