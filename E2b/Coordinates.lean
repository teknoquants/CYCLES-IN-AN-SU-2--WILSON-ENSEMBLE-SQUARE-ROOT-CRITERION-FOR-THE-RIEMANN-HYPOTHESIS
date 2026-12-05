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














theorem haarTest {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] :
    MeasurePreserving (fun z : G × G => (z.1,z.1*z.2)) (μ.prod μ) (μ.prod μ) :=
  measurePreserving_prod_mul μ μ

theorem normalizedMixture {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure V) (ν : Measure W) [SFinite μ] [SFinite ν]
    (w f : V × W → ℝ) (hi : Integrable (fun z => f z*w z) (μ.prod ν))
    (hZ : ∀ v, (∫ t, w (v,t) ∂ν) ≠ 0) :
    (∫ v, ((∫ t, f (v,t)*w (v,t) ∂ν)/(∫ t, w (v,t) ∂ν))*(∫ t, w (v,t) ∂ν) ∂μ) =
      ∫ z, f z*w z ∂(μ.prod ν) := by
  simp only [div_mul_cancel₀ _ (hZ _)]
  exact (integral_prod _ hi).symm

theorem groupedAction {V ι : Type*} [AddCommMonoid V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (s : Finset ι) (w : ι → V) :
    ∑ j ∈ s, f (w j) = f (∑ j ∈ s, w j) := by simp

theorem zeroAction {V ι : Type*} [AddCommMonoid V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (s : Finset ι) (w : ι → V) (h : ∑ j ∈ s, w j = 0) :
    Real.exp (∑ j ∈ s, f (w j)) = 1 := by rw [groupedAction,h,map_zero,Real.exp_zero]

theorem normDirectionLoss (a b t : ℝ) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t)
    (h : t≤a+b) : t^2 ≤ 2*a^2+2*b^2 := by
  have hh := pow_le_pow_left₀ ht h 2
  nlinarith [sq_nonneg (a-b)]

theorem perturbedNumerator (β s p d : ℝ) (hb : 0<β) (hp : 0<p)
    (hs : p^2 ≤ s) (h : d≤3/(β*s)+4/p^2) : d≤(3/β+4)/p^2 := by
  have hpos : 0<β*p^2 := mul_pos hb (sq_pos_of_pos hp)
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) hpos (mul_le_mul_of_nonneg_left hs hb.le)
  calc
    d ≤ 3/(β*s)+4/p^2 := h
    _ ≤ 3/(β*p^2)+4/p^2 := by linarith
    _ = _ := by ring

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
