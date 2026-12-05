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
import E2b.Arithmetic
import E2b.Fibre

open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Topology Matrix
set_option maxHeartbeats 1600000

namespace WilsonExample











noncomputable def circlePoint (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

noncomputable def defectIntegral (s : ℝ) (k : ℕ) : ℝ :=
  ∫ t in 0..Real.pi, (1-((circlePoint t)^k).re)*radialWeight s t

noncomputable def meanMoment (s : ℝ) (k : ℕ) : ℝ := 1-defectIntegral s k/radialMass s

theorem circleCharacter (t : ℝ) (k : ℕ) : ((circlePoint t)^k).re = Real.cos ((k:ℝ)*t) := by
  unfold circlePoint
  rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem defectIntegralBounds (s : ℝ) (k : ℕ) :
    0 ≤ defectIntegral s k ∧ defectIntegral s k ≤ (k:ℝ)^2*lostMass s := by
  have hc : Continuous (fun t => circlePoint t) := by unfold circlePoint; fun_prop
  have hw : Continuous (fun t => radialWeight s t) := by unfold radialWeight; fun_prop
  have pt (t : ℝ) := powerTraceDeficit (circlePoint t) (by simp [circlePoint]) k
  constructor
  · apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro t _
    exact mul_nonneg (pt t).1 (weightNonnegative s t)
  · unfold defectIntegral lostMass
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro t _
      have h := mul_le_mul_of_nonneg_right (pt t).2 (weightNonnegative s t)
      simpa [circlePoint,mul_assoc] using h

theorem expectedPower (s : ℝ) (hs : 0<s) (k : ℕ) :
    0≤1-meanMoment s k ∧ 1-meanMoment s k ≤ (k:ℝ)^2*(3/(2*s)) := by
  have hm := massPositive s
  have hn := defectIntegralBounds s k
  have h := radialMeanBound s hs
  have eqn : 1-meanMoment s k = defectIntegral s k / radialMass s := by unfold meanMoment; ring
  rw [eqn]
  refine ⟨div_nonneg hn.1 hm.le, ?_⟩
  calc
    _ ≤ ((k:ℝ)^2*lostMass s) / radialMass s := div_le_div_of_nonneg_right hn.2 hm.le
    _ = (k:ℝ)^2*(lostMass s / radialMass s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem alignedMatching (beta : ℝ) (hb : 0<beta) (N : ℕ) (hN : 2≤N) :
    let w := fun (p k : ℕ) => meanMoment (2*beta*(p:ℝ)^2) k
    0≤Chebyshev.psi N - cycleSum w N ∧
    Chebyshev.psi N - cycleSum w N ≤ (3/(4*beta))*(Real.log N)^3/(Real.log 2)^2 := by
  dsimp only
  apply logarithmicMatching _ (3/(4*beta)) (by positivity) _ N hN
  intro p hp k
  have hpos : (0:ℝ)<p := by exact_mod_cast hp.pos
  have h := expectedPower (2*beta*(p:ℝ)^2) (by positivity) k
  rw [alignedConstant beta p hb hpos] at h
  exact h

theorem firstMomentBalanced : meanMoment 0 1 = 0 := by
  have hf (u : ℝ) : HasDerivAt (fun t => Real.sin t ^ 3 / 3) (Real.cos u * Real.sin u ^ 2) u := by
    convert ((Real.hasDerivAt_sin u).pow 3).div_const 3 using 1 <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi) (fun u _ => hf u) (by apply Continuous.intervalIntegrable; fun_prop)
  simp at h
  have hm := massPositive 0
  have hdiff : defectIntegral 0 1 = radialMass 0 := by
    unfold defectIntegral radialMass
    simp only [pow_one,circlePoint,Complex.exp_ofReal_mul_I_re,radialWeight,zero_mul,Real.exp_zero,one_mul,sub_mul]
    rw [intervalIntegral.integral_sub,h,sub_zero]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  simp [meanMoment,hdiff,hm.ne']

theorem opposedLower (w : ℕ → ℕ → ℝ)
    (hfirst : ∀ p : ℕ, p.Prime → w p 1 = 0)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k, 0≤1-w p k)
    (N : ℕ) : Chebyshev.theta N ≤ Chebyshev.psi N - cycleSum w N := by
  rw [psiRows,Chebyshev.theta_eq_sum_primesLE_log]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primesLE hp
  have hpn := Nat.le_of_mem_primesLE hp
  have hl : 1≤p.log N := Nat.le_log_of_pow_le hpr.one_lt (by simpa using hpn)
  have hh : (1:ℝ) ≤ ∑ j ∈ range (p.log N), (1-w p (j+1)) := by
    have hg := Finset.single_le_sum (f:=fun j : ℕ => 1-w p (j+1))
      (fun j _ => hbound p hpr (j+1)) (mem_range.mpr (by omega : 0<p.log N))
    simpa [hfirst p hpr] using hg
  simpa using mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by exact_mod_cast hpr.one_le) : 0≤Real.log p)

theorem balancedLower (N : ℕ) :
    Chebyshev.theta N ≤ Chebyshev.psi N - cycleSum (fun _ k => meanMoment 0 k) N := by
  apply opposedLower _ (fun _ _ => firstMomentBalanced)
  intro p hp k
  dsimp only [meanMoment]
  have h := div_nonneg (defectIntegralBounds 0 k).1 (massPositive 0).le
  linarith

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
