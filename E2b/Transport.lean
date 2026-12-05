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














def fine {G : Type*} [Group G] (x w : G) : G := x*w

theorem recoverRelative {G : Type*} [Group G] (x w : G) : x⁻¹*fine x w=w := by simp [fine]

theorem reconstruct {G : Type*} [Group G] (x h : G) : fine x (x⁻¹*h)=h := by simp [fine]

theorem changeFrame {G : Type*} [Group G] (g x w : G) :
    fine (g*x*g⁻¹) (g*w*g⁻¹)=g*fine x w*g⁻¹ := by simp [fine,mul_assoc]

theorem signedLoop (z e : ℂ) (k : ℤ) : (e*z)^k=e^k*z^k := mul_zpow ..

theorem wholeLoop (z : ℂ) (hz : z ≠ 0) (steps : List (ℂ × ℤ)) :
    (steps.map (fun v => (v.1*z)^v.2)).prod =
      (steps.map (fun v => v.1^v.2)).prod * z^((steps.map Prod.snd).sum) := by
  induction steps with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih,mul_zpow,zpow_add₀ hz]
    ring

noncomputable def phase (p : ℕ) : ℂ :=
  ⟨((p:ℝ)^2-1)/((p:ℝ)^2+1), (2*(p:ℝ))/((p:ℝ)^2+1)⟩

theorem phaseNorm (p : ℕ) : ‖phase p‖ = 1 := by
  have he : Complex.normSq (phase p)=1 := by
    rw [Complex.normSq_apply]; simp only [phase]
    field_simp
    <;> ring
  have h := Complex.sq_norm (phase p)
  nlinarith [norm_nonneg (phase p)]

theorem phaseLoss (p : ℕ) : 1-(phase p).re=2/((p:ℝ)^2+1) := by
  unfold phase
  field_simp
  <;> ring

noncomputable def diagColour (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z,0;0,star z]

theorem diagonalSpecialUnitary (z : ℂ) (hz : ‖z‖=1) :
    (diagColour z).det=1 ∧ (diagColour z).conjTranspose * diagColour z=1 := by
  have hnorm : Complex.normSq z=1 := by rw [← Complex.sq_norm,hz]; norm_num
  have hc : z*star z=1 := by simpa [Complex.mul_conj,hnorm]
  constructor
  · simpa [diagColour,Matrix.det_fin_two] using hc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diagColour,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,hc,mul_comm] <;> exact hc

theorem chordSquare (z : ℂ) (hz : ‖z‖=1) : ‖z-1‖^2=2*(1-z.re) := by
  have hn := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at hn
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
  nlinarith

theorem powerChord (z : ℂ) (hz : ‖z‖=1) (k : ℕ) : ‖z^k-1‖ ≤ (k:ℝ)*‖z-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show z^k*z-1=(z^k-1)*z+(z-1) by ring]
    calc
      _ ≤ ‖(z^k-1)*z‖+‖z-1‖ := norm_add_le ..
      _ ≤ _ := by rw [norm_mul,hz,mul_one,Nat.cast_succ]; linarith

theorem powerTraceDeficit (z : ℂ) (hz : ‖z‖=1) (k : ℕ) :
    0 ≤ 1-(z^k).re ∧ 1-(z^k).re ≤ (k:ℝ)^2*(1-z.re) := by
  have hk : ‖z^k‖=1 := by simp [hz]
  have h1 := chordSquare z hz
  have h2 := chordSquare (z^k) hk
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (powerChord z hz k) 2
  rw [mul_pow] at h3
  constructor
  · nlinarith [sq_nonneg ‖z^k-1‖]
  · nlinarith only [h1,h2,h3,congrArg (fun t : ℝ => (k:ℝ)^2*t) h1]

theorem phaseAtTwo : (phase 2).re=3/5 ∧ ((phase 2)^2).re= -7/25 := by
  norm_num [phase,pow_two,Complex.mul_re]

theorem phaseAtThree : (phase 3).re=4/5 := by norm_num [phase]

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
