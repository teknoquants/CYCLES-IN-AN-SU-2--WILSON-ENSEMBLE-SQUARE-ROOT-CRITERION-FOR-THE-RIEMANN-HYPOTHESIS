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
import Mathlib
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli

noncomputable section
namespace WilsonTracking
open Finset Filter Asymptotics

def phase (p : ℕ) : ℂ :=
  ⟨((p:ℝ)^2-1)/((p:ℝ)^2+1), 2*p/((p:ℝ)^2+1)⟩

def defect (p : ℕ) : ℝ := 1/(p:ℝ)^4

def meanTrace (z : ℂ) (d : ℝ) (k : ℕ) : ℝ :=
  (1-d)*(z^k).re + d*((-z)^k).re

def rowS (z : ℂ) (K : ℕ) : ℝ :=
  ∑ j ∈ range K, (z^(j+1)).re

def rowG (z : ℂ) (d : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ range K, meanTrace z d (j+1)

def signedRow (z : ℂ) (K : ℕ) : ℝ :=
  ∑ j ∈ range K, ((z^(j+1)).re-((-z)^(j+1)).re)

def S (x : ℝ) : ℝ :=
  let N := ⌊x⌋₊
  ∑ p ∈ N.primesLE, Real.log p*rowS (phase p) (p.log N)

def G (x : ℝ) : ℝ :=
  let N := ⌊x⌋₊
  ∑ p ∈ N.primesLE, Real.log p*rowG (phase p) (defect p) (p.log N)

theorem phase_unit (p : ℕ) : ‖phase p‖ = 1 := by
  have hd : (p:ℝ)^2+1 ≠ 0 := by positivity
  have h : ‖phase p‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (((p:ℝ)^2-1)/((p:ℝ)^2+1))*(((p:ℝ)^2-1)/((p:ℝ)^2+1))+
      (2*p/((p:ℝ)^2+1))*(2*p/((p:ℝ)^2+1)) = 1
    field_simp
    ring
  nlinarith [norm_nonneg (phase p)]

theorem defect_probability {p : ℕ} (hp : 2 ≤ p) :
    0 < defect p ∧ defect p < 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold defect
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by nlinarith [sq_nonneg ((p:ℝ)^2-2)])

theorem mixture_difference (z : ℂ) (d : ℝ) (K : ℕ) :
    rowS z K - rowG z d K = d*signedRow z K := by
  unfold rowS rowG signedRow meanTrace
  rw [← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private theorem even_power (z : ℂ) (m : ℕ) : (-z)^(2*m) = z^(2*m) := by
  simp [pow_mul]

private theorem odd_power (z : ℂ) (m : ℕ) : (-z)^(2*m+1) = -(z^(2*m+1)) := by
  rw [pow_succ, pow_succ, even_power]
  ring

theorem imaginary_step (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    (z^(k+2)).im-(z^k).im = 2*z.im*(z^(k+1)).re := by
  have h := Complex.sq_norm_sub_sq_re z
  rw [hz] at h
  simp only [pow_succ z k, pow_succ z (k+1), Complex.mul_im, Complex.mul_re]
  linear_combination -(z^k).im*h

private theorem pair_increment (z : ℂ) (m : ℕ) :
    signedRow z (2*m+2) = signedRow z (2*m)+2*(z^(2*m+1)).re := by
  unfold signedRow
  rw [sum_range_succ, sum_range_succ, show 2*m+1+1=2*(m+1) by omega, even_power, odd_power, Complex.neg_re]
  ring

private theorem paired (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    z.im*signedRow z (2*m) = (z^(2*m)).im := by
  induction m with
  | zero => simp [signedRow]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega, pair_increment, mul_add, ih]
    linarith [imaginary_step z hz (2*m)]

theorem row_telescope (z : ℂ) (hz : ‖z‖ = 1) (K : ℕ) :
    z.im*signedRow z K = (z^(2*((K+1)/2))).im := by
  let m := K/2
  have parity : K = 2*m ∨ K = 2*m+1 := by dsimp [m]; omega
  rcases parity with hk | hk
  · have hh : (K+1)/2=m := by omega
    rw [hh, hk]
    exact paired z hz m
  · have hh : (K+1)/2=m+1 := by omega
    have hn : signedRow z (2*m+2) = signedRow z (2*m+1) := by
      unfold signedRow
      rw [sum_range_succ, show 2*m+1+1=2*(m+1) by omega, even_power]
      ring
    rw [hh, hk, ← hn, show 2*m+2=2*(m+1) by omega]
    exact paired z hz (m+1)

theorem row_magnitude {z : ℂ} (hz : ‖z‖ = 1) (him : 0 < z.im) (K : ℕ) :
    |signedRow z K| ≤ 1/z.im := by
  have h := Complex.abs_im_le_norm (z^(2*((K+1)/2)))
  rw [norm_pow,hz,one_pow, ← row_telescope z hz, abs_mul, abs_of_pos him] at h
  exact (le_div_iff₀ him).mpr (by linarith)

theorem row_tracking {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    |Real.log p*(rowS (phase p) K-rowG (phase p) (defect p) K)| ≤ 1/(2*(p:ℝ)^2) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have hden : 0 < (p:ℝ)^2+1 := by positivity
  have him : 0 < (phase p).im := by change 0<2*p/((p:ℝ)^2+1); positivity
  rw [mixture_difference, abs_mul, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p),
    abs_of_pos (defect_probability hp).1]
  calc
    _ ≤ Real.log p*(defect p*(1/(phase p).im)) := by
      gcongr
      · exact (defect_probability hp).1.le
      · exact row_magnitude (phase_unit p) him K
    _ ≤ ((p:ℝ)-1)*(defect p*(1/(phase p).im)) := by
      apply mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hpos)
      exact mul_nonneg (defect_probability hp).1.le (by positivity)
    _ ≤ _ := by
      change ((p:ℝ)-1)*(1/(p:ℝ)^4*(1/(2*p/((p:ℝ)^2+1)))) ≤ _
      field_simp
      nlinarith [sq_nonneg ((p:ℝ)-1), sq_nonneg ((p:ℝ)-1/2)]

private theorem inverse_square_sum (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ N.primesLE, (1/(p:ℝ)^2) ≤ 1-1/(N:ℝ) := by
  have htel (n : ℕ) : ∑ k ∈ Icc 2 (n+1), (1/((k:ℝ)-1)-1/(k:ℝ)) =
      1-1/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      push_cast
      ring_nf
  have hmem : N.primesLE ⊆ Icc 2 N := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hp'.2.two_le,hp'.1⟩
  calc
    _ ≤ ∑ k ∈ Icc 2 N, (1/(k:ℝ)^2) := sum_le_sum_of_subset_of_nonneg hmem
      (fun k _ _ => by positivity)
    _ ≤ ∑ k ∈ Icc 2 N, (1/((k:ℝ)-1)-1/(k:ℝ)) := by
      apply sum_le_sum
      intro k hk
      have hk' : (2:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      have h₁ : 0 < (k:ℝ)-1 := by linarith
      have h₂ : 0 < (k:ℝ) := by linarith
      field_simp
      nlinarith
    _ = _ := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      simpa using htel n

theorem uniform_tracking {x : ℝ} (hx : 1 ≤ x) :
    |S x-G x| ≤ (1-1/(⌊x⌋₊:ℝ))/2 := by
  let N := ⌊x⌋₊
  have hn : 1 ≤ N := Nat.floor_pos.mpr hx
  let f (p : ℕ) := Real.log p*(rowS (phase p) (p.log N)-rowG (phase p) (defect p) (p.log N))
  have hid : S x-G x = ∑ p ∈ N.primesLE, f p := by
    unfold S G
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    dsimp [f,N]
    ring
  rw [hid]
  calc
    _ ≤ ∑ p ∈ N.primesLE, |f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ N.primesLE, (1/(2*(p:ℝ)^2)) :=
      sum_le_sum fun p hp => row_tracking (Nat.mem_primesLE.mp hp).2.two_le _
    _ = (∑ p ∈ N.primesLE, (1/(p:ℝ)^2))/2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by linarith [inverse_square_sum N hn]

theorem explicit_tracking (ε : ℝ) (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    |S x-G x| ≤ (1/2)*x^((1/2:ℝ)+ε) := by
  have h := uniform_tracking hx
  have hpow : (1:ℝ) ≤ x^((1/2:ℝ)+ε) := Real.one_le_rpow hx (by linarith)
  have hnon : 0 ≤ 1/(⌊x⌋₊:ℝ) := by positivity
  linarith


private theorem power_chord (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖z^k-1‖ ≤ (k:ℝ)*‖z-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖z^(k+1)-1‖ = ‖(z^k-1)*z+(z-1)‖ := by congr 1; ring
      _ ≤ ‖(z^k-1)*z‖+‖z-1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul,hz,mul_one]; push_cast; linarith

private theorem chord_squared (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z-1‖^2 = 2*(1-z.re) := by
  have h := Complex.sq_norm_sub_sq_re z
  rw [hz] at h
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  nlinarith

theorem winding_loss (p k : ℕ) :
    0 ≤ 1-((phase p)^k).re ∧
    1-((phase p)^k).re ≤ 2*(k:ℝ)^2/((p:ℝ)^2+1) := by
  let z := phase p
  have hz : ‖z‖ = 1 := phase_unit p
  have hzk : ‖z^k‖ = 1 := by rw [norm_pow,hz,one_pow]
  have h := chord_squared (z^k) hzk
  have hbase : ‖z-1‖^2 = 4/((p:ℝ)^2+1) := by
    rw [chord_squared z hz]
    change 2*(1-((p:ℝ)^2-1)/((p:ℝ)^2+1)) = _
    have hd : (p:ℝ)^2+1 ≠ 0 := by positivity
    field_simp
    ring
  have hp := pow_le_pow_left₀ (norm_nonneg _) (power_chord z hz k) 2
  rw [mul_pow, hbase, h] at hp
  change 0 ≤ 1-(z^k).re ∧ 1-(z^k).re ≤ _
  constructor
  · nlinarith [sq_nonneg ‖z^k-1‖]
  · linarith [h, show (k:ℝ)^2*(4/((p:ℝ)^2+1)) = 2*(2*(k:ℝ)^2/((p:ℝ)^2+1)) by ring]

private theorem row_arithmetic {N p : ℕ} (hN : 1 ≤ N) (hp : p.Prime) :
    let K := p.log N
    0 ≤ (K:ℝ)*Real.log p-Real.log p*rowS (phase p) K ∧
    (K:ℝ)*Real.log p-Real.log p*rowS (phase p) K ≤
      (2*(Real.log N)^3/(Real.log 2)^2)*(1/(p:ℝ)^2) := by
  let K := p.log N
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hnl := Real.log_natCast_nonneg N
  have hK : (K:ℝ)*Real.log p ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p (by omega : N≠0))
  have hr : (K:ℝ)*Real.log 2 ≤ Real.log N :=
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg K)).trans hK
  have hsq : (K:ℝ)^2*(Real.log 2)^2 ≤ (Real.log N)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hr 2
  have hcube : (K:ℝ)^3*Real.log p ≤ (Real.log N)^3/(Real.log 2)^2 := by
    apply (le_div_iff₀ (by positivity : 0<(Real.log 2)^2)).mpr
    calc
      _ = ((K:ℝ)*Real.log p)*((K:ℝ)^2*(Real.log 2)^2) := by ring
      _ ≤ Real.log N*(Real.log N)^2 := mul_le_mul hK hsq (by positivity) hnl
      _ = _ := by ring
  have total : (K:ℝ)*Real.log p-Real.log p*rowS (phase p) K =
      Real.log p*(∑ j ∈ range K, (1-((phase p)^(j+1)).re)) := by
    unfold rowS
    rw [sum_sub_distrib]
    simp
    ring
  change 0 ≤ (K:ℝ)*Real.log p-Real.log p*rowS (phase p) K ∧ _
  rw [total]
  constructor
  · exact mul_nonneg hlp.le (sum_nonneg fun j _ => (winding_loss p _).1)
  · have hsum : ∑ j ∈ range K, (1-((phase p)^(j+1)).re) ≤
        (K:ℝ)*(2*(K:ℝ)^2/(p:ℝ)^2) := calc
      _ ≤ ∑ _j ∈ range K, (2*(K:ℝ)^2/(p:ℝ)^2) := by
        apply sum_le_sum
        intro j hj
        have hk : j+1 ≤ K := mem_range.mp hj
        have hk' : ((j+1:ℕ):ℝ) ≤ (K:ℝ) := by exact_mod_cast hk
        apply (winding_loss p (j+1)).2.trans
        apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
        gcongr
      _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ Real.log p*((K:ℝ)*(2*(K:ℝ)^2/(p:ℝ)^2)) := mul_le_mul_of_nonneg_left hsum hlp.le
      _ = 2*((K:ℝ)^3*Real.log p)*(1/(p:ℝ)^2) := by ring
      _ ≤ (2*((Real.log N)^3/(Real.log 2)^2))*(1/(p:ℝ)^2) := by gcongr
      _ = _ := by ring

theorem arithmetic_envelope {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Chebyshev.psi x-S x ∧
    Chebyshev.psi x-S x ≤ 2*(Real.log x)^3/(Real.log 2)^2 := by
  let N := ⌊x⌋₊
  have hn : 1 ≤ N := Nat.floor_pos.mpr hx
  let A := 2*(Real.log N)^3/(Real.log 2)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let loss (p : ℕ) := (p.log N:ℝ)*Real.log p-Real.log p*rowS (phase p) (p.log N)
  have hid : Chebyshev.psi x-S x = ∑ p ∈ N.primesLE, loss p := by
    rw [Chebyshev.psi_eq_psi_coe_floor x,Chebyshev.psi_eq_sum_mul_log_prime]
    unfold S
    exact (sum_sub_distrib ..).symm
  rw [hid]
  constructor
  · exact sum_nonneg fun p hp => (row_arithmetic hn (Nat.mem_primesLE.mp hp).2).1
  · calc
      _ ≤ ∑ p ∈ N.primesLE, A*(1/(p:ℝ)^2) :=
        sum_le_sum fun p hp => (row_arithmetic hn (Nat.mem_primesLE.mp hp).2).2
      _ = A*(∑ p ∈ N.primesLE, 1/(p:ℝ)^2) := (mul_sum ..).symm
      _ ≤ A*1 := by
        apply mul_le_mul_of_nonneg_left _ hA
        linarith [inverse_square_sum N hn, show 0 ≤ 1/(N:ℝ) by positivity]
      _ ≤ _ := by
        rw [mul_one]
        dsimp [A]
        have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
        have hf : (N:ℝ) ≤ x := Nat.floor_le (by linarith)
        gcongr

def Close (F H : ℝ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  (fun x => F x-H x) =O[atTop] (fun x : ℝ => x^((1/2:ℝ)+ε))

theorem field_tracks : Close S G := by
  intro ε he
  apply IsBigO.of_bound (1/2)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _)]
    using explicit_tracking ε he hx

theorem arithmetic_tracks : Close Chebyshev.psi S := by
  intro ε he
  have hsmall : (fun x : ℝ => (Real.log x)^3) =o[atTop] (fun x : ℝ => x^((1/2:ℝ)+ε)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (s:=1/2+ε) ((3:ℕ):ℝ) (by linarith))
  apply IsBigO.trans _ hsmall.isBigO
  apply IsBigO.of_bound (2/(Real.log 2)^2)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h := arithmetic_envelope hx
  rw [Real.norm_of_nonneg h.1,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) 3)]
  linarith [h.2, show 2*(Real.log x)^3/(Real.log 2)^2=(2/(Real.log 2)^2)*(Real.log x)^3 by ring]

theorem close_symmetric {F H : ℝ → ℝ} (h : Close F H) : Close H F := by
  intro ε he
  simpa only [Pi.neg_apply,neg_sub] using (h ε he).neg_left

theorem close_transitive {F H J : ℝ → ℝ} (hf : Close F H) (hh : Close H J) : Close F J := by
  intro ε he
  convert (hf ε he).add (hh ε he) using 1
  ext x
  ring

theorem rh_iff_field_centered
    (chebyshevCriterion : RiemannHypothesis ↔ Close Chebyshev.psi id) :
    RiemannHypothesis ↔ Close G id := by
  have bridge := close_transitive arithmetic_tracks field_tracks
  exact chebyshevCriterion.trans
    ⟨fun h => close_transitive (close_symmetric bridge) h, fun h => close_transitive bridge h⟩

def holonomy (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![z,star z]

theorem holonomy_SU2 {z : ℂ} (hz : ‖z‖ = 1) :
    holonomy z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h : z*(starRingEnd ℂ z) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [holonomy, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h, mul_comm (starRingEnd ℂ z) z]
  · simpa [holonomy,Matrix.det_diagonal,Fin.prod_univ_two] using h

theorem trace_winding (z : ℂ) (k : ℕ) :
    (Matrix.trace ((holonomy z)^k)).re/2 = (z^k).re := by
  rw [holonomy,Matrix.diagonal_pow,Matrix.trace_diagonal,Fin.sum_univ_two]
  have hc : (((starRingEnd ℂ) z)^k).re = (z^k).re := by rw [← map_pow]; rfl
  simp [hc]

theorem center_holonomy (z : ℂ) : holonomy (-z) = -holonomy z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [holonomy, Matrix.diagonal]

theorem matrix_mixture (z : ℂ) (d : ℝ) (k : ℕ) :
    (1-d)*((Matrix.trace ((holonomy z)^k)).re/2)+
      d*((Matrix.trace ((holonomy (-z))^k)).re/2) = meanTrace z d k := by
  rw [trace_winding,trace_winding]
  rfl


open MeasureTheory ProbabilityTheory
open scoped ENNReal

def sample (b : ℕ → Bool) (x : ℝ) : ℝ :=
  let N := ⌊x⌋₊
  ∑ p ∈ N.primesLE, Real.log p * rowS (if b p then -phase p else phase p) (p.log N)

private theorem row_change (z : ℂ) (K : ℕ) :
    rowS z K-rowS (-z) K = signedRow z K := by
  simp [rowS,signedRow,sum_sub_distrib]

theorem finite_flips_track (b : ℕ → Bool) (h : {p : ℕ | p.Prime ∧ b p = true}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |S x-sample b x| ≤ C := by
  classical
  let B := h.toFinset
  let c (p : ℕ) := Real.log p / (phase p).im
  have hc (p : ℕ) : 0 ≤ c p := by
    unfold c phase
    positivity
  refine ⟨∑ p ∈ B, c p, sum_nonneg (fun p _ => hc p), ?_⟩
  intro x _
  let N := ⌊x⌋₊
  let err (p : ℕ) := Real.log p *
    (rowS (phase p) (p.log N) - rowS (if b p then -(phase p) else phase p) (p.log N))
  have hid : S x-sample b x = ∑ p ∈ N.primesLE, err p := by
    unfold S sample
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    dsimp [err,N]
    ring
  rw [hid]
  calc
    _ ≤ ∑ p ∈ N.primesLE, |err p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ N.primesLE, (if p ∈ B then c p else 0) := by
      apply sum_le_sum
      intro p hp
      have hprime := (Nat.mem_primesLE.mp hp).2
      by_cases hb : b p = true
      · have hm : p ∈ B := h.mem_toFinset.mpr ⟨hprime,hb⟩
        have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
        have him : 0 < (phase p).im := by change 0 < 2*p/((p:ℝ)^2+1); positivity
        simp only [err,hb,ite_true,hm,row_change,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg p)]
        exact (mul_le_mul_of_nonneg_left (row_magnitude (phase_unit p) him _) (Real.log_natCast_nonneg p)).trans_eq (by dsimp [c]; ring)
      · have hm : p ∉ B := fun hp' => hb (h.mem_toFinset.mp hp').2
        simp [err,hb,hm]
    _ = ∑ p ∈ N.primesLE.filter (fun p => p ∈ B), c p := (sum_filter ..).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2) (fun p _ _ => hc p)

theorem sample_tracks_almost_surely {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (flip : Ω → ℕ → Bool)
    (marginal : ∀ n : ℕ, μ {ω | n.Prime ∧ flip ω n = true} ≤ ENNReal.ofReal (defect n)) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |S x-sample (flip ω) x| ≤ C := by
  have ss : Summable defect := Real.summable_one_div_nat_pow.mpr (by norm_num : 1<4)
  have hsum : ∑' n, μ {ω | n.Prime ∧ flip ω n = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ss.tsum_ofReal_ne_top (tsum_le_tsum marginal)
  filter_upwards [ae_finite_setOfPred_mem hsum] with ω hω
  exact finite_flips_track (flip ω) hω

theorem first_cutoff : S 2-G 2 = (3/40)*Real.log 2 := by
  have hp : Nat.primesLE 2 = {2} := by decide
  have hk : Nat.log 2 2 = 1 := by decide
  norm_num [S,G,hp,hk,rowS,rowG,meanTrace,phase,defect]
  ring

theorem sample_rh_almost_surely {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (flip : Ω → ℕ → Bool)
    (marginal : ∀ n : ℕ, μ {ω | n.Prime ∧ flip ω n = true} ≤ ENNReal.ofReal (defect n))
    (criterion : RiemannHypothesis ↔ Close Chebyshev.psi id) :
    ∀ᵐ ω ∂μ, (RiemannHypothesis ↔ Close (sample (flip ω)) id) := by
  filter_upwards [sample_tracks_almost_surely μ flip marginal] with ω hω
  obtain ⟨C,hC,hbound⟩ := hω
  have track : Close S (sample (flip ω)) := by
    intro ε he
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)]
    exact (hbound x hx).trans (le_mul_of_one_le_right hC (Real.one_le_rpow hx (by linarith)))
  have bridge := close_transitive arithmetic_tracks track
  exact criterion.trans
    ⟨fun h => close_transitive (close_symmetric bridge) h, fun h => close_transitive bridge h⟩

def weight (p : ℕ) : unitInterval :=
  if h : p.Prime then ⟨defect p,(defect_probability h.two_le).1.le,
    (defect_probability h.two_le).2.le⟩ else 0

def signLaw (p : ℕ) : Measure Bool := bernoulliMeasure true false (weight p)

instance (p : ℕ) : IsProbabilityMeasure (signLaw p) := by unfold signLaw; infer_instance

def fieldLaw : Measure (ℕ → Bool) := Measure.infinitePi signLaw

theorem marginal_probability (n : ℕ) :
    fieldLaw {ω | n.Prime ∧ ω n = true} ≤ ENNReal.ofReal (defect n) := by
  classical
  by_cases hn : n.Prime
  · have hset : {ω : ℕ → Bool | n.Prime ∧ ω n = true} =
        (fun ω : ℕ → Bool => ω n) ⁻¹' ({true} : Set Bool) := by ext ω; simp [hn]
    rw [hset]
    change Measure.infinitePi signLaw _ ≤ _
    rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true),
      Measure.infinitePi_map_eval]
    unfold signLaw
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp)]
    simp [weight,hn,unitInterval.toNNReal,ENNReal.ofReal]
    apply ENNReal.coe_le_coe.mpr
    change defect n ≤ ((defect n).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (defect_probability hn.two_le).1.le]
  · simp [hn]

theorem expected_tally (x : ℝ) : ∫ ω, sample ω x ∂fieldLaw = G x := by
  let N := ⌊x⌋₊
  let f (p : ℕ) (b : Bool) := Real.log p * rowS (if b then -phase p else phase p) (p.log N)
  have hint (p : ℕ) : Integrable (f p) (signLaw p) := integrable_bernoulliMeasure .. 
  have hpull (p : ℕ) : Integrable (fun ω : ℕ → Bool => f p (ω p)) fieldLaw :=
    (measurePreserving_eval_infinitePi signLaw p).integrable_comp_of_integrable (hint p)
  change (∫ ω, ∑ p ∈ N.primesLE, f p (ω p) ∂fieldLaw) = _
  rw [integral_finsetSum _ (fun p _ => hpull p)]
  apply sum_congr rfl
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hmap : Measure.map (fun ω : ℕ → Bool => ω p) fieldLaw = signLaw p :=
    Measure.infinitePi_map_eval signLaw p
  have hi : (∫ ω, f p (ω p) ∂fieldLaw) = ∫ b, f p b ∂signLaw p := by
    rw [← hmap]
    symm
    exact integral_map (measurable_pi_apply p).aemeasurable (by rw [hmap]; exact (hint p).aestronglyMeasurable)
  rw [hi]
  unfold signLaw
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul,weight,dite_eq_left hprime] 
  change defect p*(Real.log p*rowS (-phase p) (p.log N))+
      (1-defect p)*(Real.log p*rowS (phase p) (p.log N)) = Real.log p*rowG (phase p) (defect p) (p.log N)
  unfold rowG meanTrace rowS
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

theorem realized_tracking :
    ∀ᵐ ω ∂fieldLaw, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |S x-sample ω x| ≤ C :=
  sample_tracks_almost_surely fieldLaw id marginal_probability

theorem realized_rh_iff (criterion : RiemannHypothesis ↔ Close Chebyshev.psi id) :
    ∀ᵐ ω ∂fieldLaw, (RiemannHypothesis ↔ Close (sample ω) id) :=
  sample_rh_almost_surely fieldLaw id marginal_probability criterion


/-- A logarithmic discrepancy bound for any prescribed set of prime phases. -/
theorem prescribed_phases_tracking (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ = 1)
    {x : ℝ} (hx : 1 ≤ x) :
    let N := ⌊x⌋₊
    |(∑ p ∈ N.primesLE, Real.log p * rowS (u p) (p.log N)) -
     (∑ p ∈ N.primesLE, Real.log p * rowG (u p) (defect p) (p.log N))| ≤
      2 * Real.log x := by
  let N := ⌊x⌋₊
  have hn : 1 ≤ N := Nat.floor_pos.mpr hx
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hfloor : Real.log N ≤ Real.log x :=
    Real.log_le_log hn0 (Nat.floor_le (by linarith))
  have hrow (p K : ℕ) : |signedRow (u p) K| ≤ 2*(K:ℝ) := by
    unfold signedRow
    calc
      _ ≤ ∑ j ∈ range K, |(u p^(j+1)).re-((-u p)^(j+1)).re| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range K, (2:ℝ) := by
        apply sum_le_sum
        intro j _
        have ha := Complex.abs_re_le_norm (u p^(j+1))
        have hb := Complex.abs_re_le_norm ((-u p)^(j+1))
        rw [norm_pow,hu,one_pow] at ha
        rw [norm_pow,norm_neg,hu,one_pow] at hb
        exact (abs_sub _ _).trans (by linarith)
      _ = _ := by simp [nsmul_eq_mul]; ring
  dsimp only
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ N.primesLE,
        |Real.log p*rowS (u p) (p.log N)-Real.log p*rowG (u p) (defect p) (p.log N)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ N.primesLE, 2*Real.log x*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
      have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp2
      have hp0 : 0 < (p:ℝ) := by linarith
      have hd := (defect_probability hp2).1
      have hK : (p.log N:ℝ)*Real.log p ≤ Real.log x := by
        rw [← Real.log_pow]
        apply le_trans _ hfloor
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p (by omega : N≠0))
      have hd' : defect p ≤ 1/(p:ℝ)^2 := by
        change 1/(p:ℝ)^4 ≤ 1/(p:ℝ)^2
        apply one_div_le_one_div_of_le (by positivity)
        calc
          (p:ℝ)^2 ≤ (p:ℝ)^2 * (p:ℝ)^2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
          _ = _ := by ring
      rw [← mul_sub,mixture_difference,abs_mul,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg p),
          abs_of_pos hd]
      calc
        _ ≤ Real.log p*(defect p*(2*(p.log N:ℝ))) := by
          gcongr
          exact hrow p _
        _ = 2*((p.log N:ℝ)*Real.log p)*defect p := by ring
        _ ≤ 2*Real.log x*(1/(p:ℝ)^2) :=
          mul_le_mul (by linarith) hd' hd.le (by positivity)
    _ = 2*Real.log x*(∑ p ∈ N.primesLE, 1/(p:ℝ)^2) := (mul_sum ..).symm
    _ ≤ 2*Real.log x*1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [inverse_square_sum N hn, show 0 ≤ 1/(N:ℝ) by positivity]
    _ = _ := mul_one _

end WilsonTracking
end

#print axioms WilsonTracking.phase_unit
#print axioms WilsonTracking.defect_probability
#print axioms WilsonTracking.mixture_difference
#print axioms WilsonTracking.imaginary_step
#print axioms WilsonTracking.row_telescope
#print axioms WilsonTracking.row_magnitude
#print axioms WilsonTracking.row_tracking
#print axioms WilsonTracking.uniform_tracking
#print axioms WilsonTracking.explicit_tracking
#print axioms WilsonTracking.winding_loss
#print axioms WilsonTracking.arithmetic_envelope
#print axioms WilsonTracking.field_tracks
#print axioms WilsonTracking.arithmetic_tracks
#print axioms WilsonTracking.close_symmetric
#print axioms WilsonTracking.close_transitive
#print axioms WilsonTracking.rh_iff_field_centered
#print axioms WilsonTracking.holonomy_SU2
#print axioms WilsonTracking.trace_winding
#print axioms WilsonTracking.center_holonomy
#print axioms WilsonTracking.matrix_mixture
#print axioms WilsonTracking.finite_flips_track
#print axioms WilsonTracking.sample_tracks_almost_surely
#print axioms WilsonTracking.first_cutoff
#print axioms WilsonTracking.sample_rh_almost_surely
#print axioms WilsonTracking.marginal_probability
#print axioms WilsonTracking.expected_tally
#print axioms WilsonTracking.realized_tracking
#print axioms WilsonTracking.realized_rh_iff
#print axioms WilsonTracking.prescribed_phases_tracking

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
