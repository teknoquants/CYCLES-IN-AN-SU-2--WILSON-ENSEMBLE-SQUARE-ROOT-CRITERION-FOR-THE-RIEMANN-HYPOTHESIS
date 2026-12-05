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
import E2b.Transport

open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Topology Matrix
set_option maxHeartbeats 1600000

namespace WilsonExample












noncomputable def cycleSum (w : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N, (∑ j ∈ range (p.log N), w p (j+1)) * Real.log p

noncomputable def coeff (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := cycleSum w n - cycleSum w (n-1)

theorem cycleZero (w : ℕ → ℕ → ℝ) : cycleSum w 0 = 0 := by simp [cycleSum]

theorem coefficientSum (w : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, coeff w n = cycleSum w N := by
  induction N with
  | zero => simp [cycleZero]
  | succ N ih =>
    have hs : Ioc 0 (N+1) = insert (N+1) (Ioc 0 N) := by
      ext k
      simp only [mem_insert, mem_Ioc]
      omega
    rw [hs, sum_insert (by simp), ih]
    simp [coeff]

theorem psiRows (w : ℕ → ℕ → ℝ) (N : ℕ) :
    Chebyshev.psi N - cycleSum w N =
    ∑ p ∈ Nat.primesLE N, (∑ j ∈ range (p.log N), (1-w p (j+1))) * Real.log p := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime, cycleSum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [Finset.sum_sub_distrib]
  simp
  ring

theorem matchingIdentity (w : ℕ → ℕ → ℝ) (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n - coeff w n) =
    Chebyshev.psi x - cycleSum w ⌊x⌋₊ := by rw [sum_sub_distrib, coefficientSum]; rfl

theorem finiteTransfer (w : ℕ → ℕ → ℝ) (x A B : ℝ)
    (hA : |cycleSum w ⌊x⌋₊-x|≤A)
    (hB : |∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n - coeff w n)|≤B) :
    |Chebyshev.psi x-x|≤A+B := by
  rw [matchingIdentity] at hB
  have ht := abs_add_le (Chebyshev.psi x-cycleSum w ⌊x⌋₊) (cycleSum w ⌊x⌋₊-x)
  rw [sub_add_sub_cancel] at ht
  linarith

theorem rowSquareBound (u : ℕ → ℝ) (d : ℝ) (hd : 0≤d) (K : ℕ)
    (h : ∀ k, u k ≤ (k:ℝ)^2*d) :
    ∑ j ∈ range K, u (j+1) ≤ (K:ℝ)^3*d := by
  calc
    _ ≤ ∑ j ∈ range K, (K:ℝ)^2*d := by
      apply sum_le_sum
      intro j hj
      have hh : (↑(j+1):ℝ)≤K := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
      exact (h _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) hd)
    _ = _ := by simp; ring

theorem integerLogBudget (p N : ℕ) (hp : 2≤p) (hN : 0<N) :
    (Nat.log p N:ℝ)*Real.log p ≤ Real.log N := by
  have h : ((p:ℝ)^(p.log N))≤(N:ℝ) := by exact_mod_cast Nat.pow_log_le_self p hN.ne'
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow] at this

theorem rowLogBudget (K L v b : ℝ) (hK : 0≤K) (hb : 0<b)
    (hv : b≤v) (h : K*v≤L) : K^3*v ≤ L^3/b^2 := by
  have hvp : 0<v := lt_of_lt_of_le hb hv
  have hh := pow_le_pow_left₀ (mul_nonneg hK hvp.le) h 3
  have hv2 := pow_le_pow_left₀ hb.le hv 2
  apply (le_div_iff₀ (sq_pos_of_pos hb)).2
  calc
    K^3*v*b^2 ≤ K^3*v*v^2 := mul_le_mul_of_nonneg_left hv2 (by positivity)
    _ = (K*v)^3 := by ring
    _ ≤ _ := hh

theorem reciprocalStep (t : ℝ) (ht : 0<t) :
    1/(t+1)^2 ≤ 1/t - 1/(t+1) := by
  field_simp
  nlinarith [sq_nonneg t]

theorem integerBudget (N : ℕ) :
    ∑ j ∈ range N, (1:ℝ)/((j:ℝ)+2)^2 ≤ 1-1/((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h := reciprocalStep ((N:ℝ)+1) (by positivity)
    rw [show (N:ℝ)+1+1=(N:ℝ)+2 by ring] at h ⊢
    linarith

theorem primeBudget (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, (1:ℝ)/(p:ℝ)^2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1/((j:ℝ)+2)^2
  have sub : (Nat.primesLE N).image (fun p => p-2) ⊆ range N := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have := Nat.le_of_mem_primesLE hp
    have := (Nat.prime_of_mem_primesLE hp).two_le
    simp only [mem_range]; omega
  calc
    _ = ∑ p ∈ Nat.primesLE N, f (p-2) := by
      apply sum_congr rfl; intro p hp
      dsimp [f]
      rw [Nat.cast_sub (Nat.prime_of_mem_primesLE hp).two_le]
      norm_num
    _ = ∑ j ∈ (Nat.primesLE N).image (fun p => p-2), f j := by
      symm; apply Finset.sum_image; intro a ha b hb he
      have := (Nat.prime_of_mem_primesLE ha).two_le
      have := (Nat.prime_of_mem_primesLE hb).two_le
      dsimp at he; omega
    _ ≤ ∑ j ∈ range N, f j := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by dsimp [f]; positivity)
    _ ≤ 1 := le_trans (integerBudget N) (sub_le_self 1 (by positivity))


theorem logarithmicMatching (w : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0≤C)
    (hm : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0≤1-w p k ∧ 1-w p k≤(k:ℝ)^2*(C/(p:ℝ)^2))
    (N : ℕ) (hN : 2≤N) : 0≤Chebyshev.psi N-cycleSum w N ∧
    Chebyshev.psi N-cycleSum w N ≤ C*(Real.log N)^3/(Real.log 2)^2 := by
  rw [psiRows]
  have h2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hn : (0:ℝ)≤Real.log N := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  constructor
  · apply sum_nonneg; intro p hp
    have pr := Nat.prime_of_mem_primesLE hp
    exact mul_nonneg (sum_nonneg fun j _ => (hm p pr _).1) (Real.log_nonneg (by exact_mod_cast pr.one_le))
  · calc
      _ ≤ ∑ p ∈ Nat.primesLE N, (C*(Real.log N)^3/(Real.log 2)^2)*(1/(p:ℝ)^2) := by
        apply sum_le_sum; intro p hp
        have pr := Nat.prime_of_mem_primesLE hp
        have hpp : (0:ℝ)<p := by exact_mod_cast pr.pos
        have lp : Real.log 2≤Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast pr.two_le)
        have hrow := rowSquareBound (fun k => 1-w p k) (C/(p:ℝ)^2) (by positivity) (p.log N)
          (fun k => (hm p pr k).2)
        have hlog := rowLogBudget (p.log N) (Real.log N) (Real.log p) (Real.log 2)
          (by positivity) h2 lp (integerLogBudget p N pr.two_le (by omega))
        calc
          _ ≤ ((p.log N:ℝ)^3*(C/(p:ℝ)^2))*Real.log p :=
            mul_le_mul_of_nonneg_right hrow (h2.le.trans lp)
          _ = ((p.log N:ℝ)^3*Real.log p)*(C/(p:ℝ)^2) := by ring
          _ ≤ ((Real.log N)^3/(Real.log 2)^2)*(C/(p:ℝ)^2) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
          _ = _ := by ring
      _ = (C*(Real.log N)^3/(Real.log 2)^2)*(∑ p ∈ Nat.primesLE N,(1:ℝ)/(p:ℝ)^2) := by rw [mul_sum]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (primeBudget N) (show 0≤C*(Real.log N)^3/(Real.log 2)^2 by positivity)

noncomputable def explicitMoment (p k : ℕ) : ℝ := ((phase p)^k).re

theorem explicitPower (p k : ℕ) (hp : p.Prime) :
    0≤1-explicitMoment p k ∧ 1-explicitMoment p k≤(k:ℝ)^2*(2/(p:ℝ)^2) := by
  have h := powerTraceDeficit (phase p) (phaseNorm p) k
  rw [phaseLoss] at h
  have hpos : (0:ℝ)<p := by exact_mod_cast hp.pos
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hpos) (by linarith)) (sq_nonneg _))⟩

theorem explicitMatching (N : ℕ) (hN : 2≤N) :
    0≤Chebyshev.psi N-cycleSum explicitMoment N ∧
    Chebyshev.psi N-cycleSum explicitMoment N ≤ 2*(Real.log N)^3/(Real.log 2)^2 :=
  logarithmicMatching explicitMoment 2 (by norm_num) (fun p hp k => explicitPower p k hp) N hN

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
