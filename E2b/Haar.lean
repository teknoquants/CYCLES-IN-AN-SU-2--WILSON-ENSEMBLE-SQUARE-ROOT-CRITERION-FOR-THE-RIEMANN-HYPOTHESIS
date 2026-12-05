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
import E2b.Ensembles

open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Topology Matrix
set_option maxHeartbeats 1600000

namespace WilsonExample













theorem cosineIntegral (k : ℕ) (hk : k ≠ 0) : (∫ t in 0..Real.pi, Real.cos ((k:ℝ)*t)) = 0 := by
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin ((k:ℝ)*t)/(k:ℝ)) (Real.cos ((k:ℝ)*t)) t := by
    convert (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (k:ℝ))).div_const (k:ℝ)) using 1
    · rfl
    · simp [id_eq,hp]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=Real.pi) (fun t _ => hd t) (by apply Continuous.intervalIntegrable; fun_prop)
  simpa using h

theorem balancedMass : radialMass 0 = Real.pi/2 := by simp [radialMass,radialWeight,integral_sin_sq]

theorem normalizedCharacter (s : ℝ) (k : ℕ) :
    meanMoment s k = (∫ t in 0..Real.pi, Real.cos ((k:ℝ)*t)*radialWeight s t)/radialMass s := by
  have hm := (massPositive s).ne'
  have he : defectIntegral s k = radialMass s - ∫ t in 0..Real.pi, Real.cos ((k:ℝ)*t)*radialWeight s t := by
    unfold defectIntegral radialMass
    simp only [circleCharacter,sub_mul,one_mul]
    rw [intervalIntegral.integral_sub]
    all_goals apply Continuous.intervalIntegrable; unfold radialWeight; fun_prop
  rw [meanMoment,he]; field_simp <;> ring

theorem sineSquareFrequency (n : ℕ) (t : ℝ) :
    4*(Real.cos (((n:ℝ)+2)*t)*Real.sin t^2) =
     2*Real.cos (((n:ℝ)+2)*t)-Real.cos (((n:ℝ)+4)*t)-Real.cos ((n:ℝ)*t) := by
  have ha : ((n:ℝ)+4)*t = ((n:ℝ)+2)*t + 2*t := by ring
  have hb : (n:ℝ)*t = ((n:ℝ)+2)*t - 2*t := by ring
  nth_rw 1 [ha]
  nth_rw 1 [hb]
  rw [Real.cos_add,Real.cos_sub,Real.cos_two_mul_eq_one_sub]
  ring

theorem balancedFrequency (n : ℕ) :
    4*(∫ t in 0..Real.pi, Real.cos (((n:ℝ)+2)*t)*Real.sin t^2) =
    -(∫ t in 0..Real.pi, Real.cos ((n:ℝ)*t)) := by
  rw [← intervalIntegral.integral_const_mul]
  have hi := intervalIntegral.integral_congr (μ:=volume) (a:=0) (b:=Real.pi) (fun t _ => sineSquareFrequency n t)
  rw [hi,intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul]
  · have h2 := cosineIntegral (n+2) (by omega)
    have h4 := cosineIntegral (n+4) (by omega)
    push_cast at h2 h4
    rw [h2,h4]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem balancedHarmonics (k : ℕ) :
    meanMoment 0 k = if k=0 then 1 else if k=2 then -(1/2:ℝ) else 0 := by
  match k with
  | 0 => simp [meanMoment,defectIntegral]
  | 1 => simpa using firstMomentBalanced
  | n+2 =>
    rw [normalizedCharacter,balancedMass]
    simp only [radialWeight,zero_mul,Real.exp_zero,one_mul,Nat.cast_add,Nat.cast_ofNat]
    have h := balancedFrequency n
    by_cases hn : n=0
    · subst n
      simp at h ⊢
      field_simp
      linarith
    · rw [cosineIntegral n hn] at h
      have hh : (∫ t in 0..Real.pi, Real.cos (((n:ℝ)+2)*t)*Real.sin t^2)=0 := by linarith
      rw [hh]
      simp [hn]

theorem balancedRow (K : ℕ) :
    ∑ j ∈ range K, meanMoment 0 (j+1) = if 2 ≤ K then -(1/2:ℝ) else 0 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,balancedHarmonics]
    split_ifs <;> first | contradiction | omega | norm_num

theorem balancedSquareProjection (N : ℕ) :
    cycleSum (fun _ k => meanMoment 0 k) N = -(1/2:ℝ)*Chebyshev.theta (Nat.sqrt N) := by
  have sub := Nat.sqrt_le_self N
  have filt : (Nat.primesLE N).filter (fun p => 2 ≤ p.log N) = Nat.primesLE (Nat.sqrt N) := by
    ext p
    rw [mem_filter,Nat.mem_primesLE,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp,hpr⟩,h⟩
      have hn : N ≠ 0 := by have := hpr.two_le; omega
      exact ⟨Nat.le_sqrt'.2 ((Nat.le_log_iff_pow_le hpr.one_lt hn).1 h),hpr⟩
    · rintro ⟨hp,hpr⟩
      have hN := hp.trans sub
      have hn : N ≠ 0 := by have := hpr.two_le; omega
      exact ⟨⟨hN,hpr⟩,(Nat.le_log_iff_pow_le hpr.one_lt hn).2 (Nat.le_sqrt'.1 hp)⟩
  rw [cycleSum,Chebyshev.theta_eq_sum_primesLE_log,← filt,Finset.mul_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [balancedRow]
  split_ifs <;> simp

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
