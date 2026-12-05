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

/-! Window observables and comparison of the two arithmetic discrepancies. -/
noncomputable section
namespace WilsonWindows
open Finset Filter Asymptotics WilsonTracking

/-- Both endpoint budgets are retained. The theorem also holds for unordered endpoints. -/
theorem window_tracking {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |(G y-G x)-(S y-S x)| ≤
      1-(1/(⌊x⌋₊:ℝ)+1/(⌊y⌋₊:ℝ))/2 := by
  have ht := abs_sub (G y-S y) (G x-S x)
  rw [abs_sub_comm (G y) (S y), abs_sub_comm (G x) (S x)] at ht
  rw [show (G y-G x)-(S y-S x)=(G y-S y)-(G x-S x) by ring]
  linarith [uniform_tracking hx, uniform_tracking hy]

theorem window_tracking_lt_one {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |(G y-G x)-(S y-S x)| < 1 := by
  have hfx : (0:ℝ)<⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  have hfy : (0:ℝ)<⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hy
  linarith [window_tracking hx hy, one_div_pos.mpr hfx, one_div_pos.mpr hfy]

/-- An absolute centering estimate at both endpoints gives an explicit relative rate. -/
theorem window_relative_bound (F : ℝ → ℝ) {x h C ε η : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C)
    (he : 0 < ε) (heη : ε < η) (hη : η < 1/2) (hh : x^((1/2:ℝ)+η) ≤ h) (hhx : h ≤ x)
    (hleft : |F x-x| ≤ C*x^((1/2:ℝ)+ε))
    (hright : |F (x+h)-(x+h)| ≤ C*(x+h)^((1/2:ℝ)+ε)) :
    |(F (x+h)-F x)/h-1| ≤ 3*C*x^(ε-η) := by
  let a : ℝ := 1/2+ε
  let b : ℝ := 1/2+η
  have hxpos : 0 < x := by linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hxb : 0 < x^b := Real.rpow_pos_of_pos hxpos _
  have hhpos : 0 < h := hxb.trans_le hh
  have htwo : (2:ℝ)^a ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha')
  have hamb : (x+h)^a ≤ 2*x^a := calc
    _ ≤ (2*x)^a := Real.rpow_le_rpow (by linarith) (by linarith) ha
    _ = (2:ℝ)^a*x^a := Real.mul_rpow (by norm_num) hxpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hxpos.le _)
  have hnum : |(F (x+h)-F x)-h| ≤ 3*C*x^a := by
    rw [show (F (x+h)-F x)-h=(F (x+h)-(x+h))-(F x-x) by ring]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ C*(x+h)^a+C*x^a := add_le_add hright hleft
      _ ≤ C*(2*x^a)+C*x^a := by gcongr
      _ = _ := by ring
  rw [show (F (x+h)-F x)/h-1=((F (x+h)-F x)-h)/h by field_simp [hhpos.ne'],
      abs_div, abs_of_pos hhpos]
  calc
    _ ≤ (3*C*x^a)/h := div_le_div_of_nonneg_right hnum hhpos.le
    _ ≤ (3*C*x^a)/(x^b) := div_le_div_of_nonneg_left (by positivity) hxb hh
    _ = 3*C*x^(ε-η) := by
      rw [show ε-η=a-b by dsimp [a,b]; ring, Real.rpow_sub hxpos]
      ring

/-- The cutoff onset and constant are chosen before the width. -/
theorem centered_window_rate {F : ℝ → ℝ} (hF : Close F id) {η ε : ℝ}
    (he : 0 < ε) (heη : ε < η) (hη : η < 1/2) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, x^((1/2:ℝ)+η) ≤ h → h ≤ x →
      |(F (x+h)-F x)/h-1| ≤ 3*C*x^(ε-η) := by
  obtain ⟨C,hC,hbound⟩ := isBigO_iff'.mp (hF ε he)
  obtain ⟨X,hX⟩ := eventually_atTop.1 hbound
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 X)] with x hx
  have hx1 := (le_max_left 1 X).trans hx
  have hxX := (le_max_right 1 X).trans hx
  intro h hh hhx
  have hhpos : 0<h := (Real.rpow_pos_of_pos (by linarith : 0 < x) _).trans_le hh
  apply window_relative_bound F hx1 hC.le he heη hη hh hhx
  · simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg
        (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hX x hxX
  · simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg
        (Real.rpow_nonneg (by linarith : 0 ≤ x+h) _)] using hX (x+h) (by linarith)

/-- An RH prediction for every admissible width, uniformly beyond one cutoff. -/
theorem rh_window_law (criterion : RiemannHypothesis ↔ Close Chebyshev.psi id)
    (rh : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hw : η < 1/2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, x^((1/2:ℝ)+η) ≤ h → h ≤ x →
      |(G (x+h)-G x)/h-1| < δ := by
  have hcenter := (rh_iff_field_centered criterion).mp rh
  obtain ⟨C,_,hbound⟩ := centered_window_rate hcenter
    (show 0 < η/2 by linarith) (show η/2 < η by linarith) hw
  intro δ hδ
  have hz : Tendsto (fun x : ℝ => 3*C*x^(η/2-η)) atTop (nhds 0) := by
    have hp := tendsto_rpow_neg_atTop (show 0 < η/2 by linarith)
    simpa only [show η/2-η= -(η/2) by ring, mul_zero] using
      (tendsto_const_nhds (x:=3*C)).mul hp
  filter_upwards [hbound, hz.eventually_lt_const hδ] with x he hc h hh hhx
  exact (he h hh hhx).trans_lt hc

private theorem geometric_row (z : ℂ) (K : ℕ) :
    (∑ j ∈ range K, z^(j+1))*(z-1) = z*(z^K-1) := by
  calc
    _ = (∑ j ∈ range K, z^j)*z*(z-1) := by simp only [sum_mul,pow_succ]
    _ = ((∑ j ∈ range K, z^j)*(z-1))*z := by ring
    _ = _ := by rw [geom_sum_mul]; ring

/-- The real part of the complete prime-two winding prefix is uniformly bounded. -/
theorem prime_two_row (K : ℕ) : rowS (phase 2) K ≤ Real.sqrt 5 := by
  let z := phase 2
  let T := ∑ j ∈ range K, z^(j+1)
  have hden : ‖z-1‖^2 = 4/5 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [z,phase,Complex.sub_re,Complex.sub_im]
  have hdenpos : 0 < ‖z-1‖ := by nlinarith [norm_nonneg (z-1)]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hconst : Real.sqrt 5*‖z-1‖=2 := by
    have h2 : (Real.sqrt 5*‖z-1‖)^2=4 := by rw [mul_pow,hs,hden]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg (z-1))]
  have hz : ‖z‖=1 := phase_unit 2
  have hprod : ‖T‖*‖z-1‖ ≤ 2 := by
    rw [← norm_mul, show T*(z-1)=z*(z^K-1) from geometric_row z K,norm_mul,hz,one_mul]
    calc
      _ ≤ ‖z^K‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow,hz]; norm_num
  have hsum : rowS z K = T.re := by simp [rowS,T,Complex.re_sum]
  rw [show phase 2=z from rfl,hsum]
  calc
    _ ≤ ‖T‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ _ := (le_of_mul_le_mul_right (hprod.trans_eq hconst.symm) hdenpos)

/-- Keeping only the positive deficit of the prime-two row. -/
theorem rational_prime_two_lower {x : ℝ} (hx : 2 ≤ x) :
    Real.log 2*((Nat.log 2 ⌊x⌋₊:ℝ)-Real.sqrt 5) ≤ Chebyshev.psi x-S x := by
  let N := ⌊x⌋₊
  let loss (p : ℕ) :=
    ((p.log N:ℝ)-rowS (phase p) (p.log N))*Real.log p
  have hid : Chebyshev.psi x-S x=∑ p ∈ N.primesLE, loss p := by
    rw [Chebyshev.psi_eq_psi_coe_floor x,Chebyshev.psi_eq_sum_mul_log_prime]
    unfold S
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    dsimp [N,loss]
    ring
  have hrow (p K : ℕ) : rowS (phase p) K ≤ K := by
    calc
      _ ≤ ∑ _j ∈ range K, (1:ℝ) := by
        apply sum_le_sum
        intro j _
        linarith [(winding_loss p (j+1)).1]
      _ = _ := by simp
  have n2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hm : 2 ∈ N.primesLE := Nat.mem_primesLE.mpr ⟨n2,Nat.prime_two⟩
  rw [hid]
  calc
    _ ≤ loss 2 := by
      dsimp [loss,N]
      rw [mul_comm (Real.log 2) _]
      exact mul_le_mul_of_nonneg_right (by linarith [prime_two_row (Nat.log 2 ⌊x⌋₊)]) (by positivity)
    _ ≤ _ := single_le_sum (f:=loss) (fun p _ => mul_nonneg (sub_nonneg.mpr (hrow p _))
      (Real.log_natCast_nonneg p)) hm

/-- A two-sided quantitative comparison valid on the full real half-line x ≥ 2. -/
theorem reconciliation_band {x : ℝ} (hx : 2 ≤ x) :
    Real.log 2*((Nat.log 2 ⌊x⌋₊:ℝ)-Real.sqrt 5)-1/2 ≤ Chebyshev.psi x-G x ∧
    Chebyshev.psi x-G x ≤ 2*(Real.log x)^3/(Real.log 2)^2+1/2 := by
  have hx1 : 1 ≤ x := by linarith
  have hu := uniform_tracking hx1
  have habs : |S x-G x| ≤ 1/2 := by
    linarith [show 0 ≤ 1/(⌊x⌋₊:ℝ) by positivity]
  obtain ⟨hm,hp⟩ := abs_le.mp habs
  constructor
  · linarith [rational_prime_two_lower hx]
  · linarith [(arithmetic_envelope hx1).2]

theorem field_deficit_tends_to_infinity :
    Tendsto (fun x : ℝ => Chebyshev.psi x-G x) atTop atTop := by
  rw [tendsto_atTop]
  intro A
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_ge ((A+1/2)/Real.log 2+Real.sqrt 5)
  have hbudget : A+1/2 ≤ ((k:ℝ)-Real.sqrt 5)*Real.log 2 := by
    apply (div_le_iff₀ hlog).mp
    linarith
  filter_upwards [eventually_ge_atTop (max (2:ℝ) (((2:ℕ)^k:ℕ):ℝ))] with x hx
  have hx2 := (le_max_left (2:ℝ) (((2:ℕ)^k:ℕ):ℝ)).trans hx
  have hN : (2:ℕ)^k ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_right (2:ℝ) _).trans hx)
  have hn0 : ⌊x⌋₊ ≠ 0 := ne_of_gt ((pow_pos (by norm_num : 0 < (2:ℕ)) k).trans_le hN)
  have hlen : (k:ℝ) ≤ (Nat.log 2 ⌊x⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_log_iff_pow_le (by norm_num : 1<2) hn0).mpr hN
  have hmul := mul_le_mul_of_nonneg_left hlen hlog.le
  change A ≤ Chebyshev.psi x-G x
  linarith [(reconciliation_band hx2).1]

private theorem interval_64_80 (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ (80:ℕ).primesLE, f p (p.log 80)) -
    (∑ p ∈ (64:ℕ).primesLE, f p (p.log 64)) =
    ∑ p ∈ ({67,71,73,79}:Finset ℕ), f p 1 := by
  let old := (64:ℕ).primesLE
  let added : Finset ℕ := {67,71,73,79}
  have hset : (80:ℕ).primesLE=old ∪ added := by decide
  have hd : Disjoint old added := by decide
  have ho : ∀ p ∈ old, p.log 80 = p.log 64 := by decide
  have ha : ∀ p ∈ added, p.log 80 = 1 := by decide
  have oldeq : ∑ p ∈ old, f p (p.log 80) = ∑ p ∈ old, f p (p.log 64) :=
    sum_congr rfl (fun p hp => congrArg (f p) (ho p hp))
  have neweq : ∑ p ∈ added, f p (p.log 80) = ∑ p ∈ added, f p 1 :=
    sum_congr rfl (fun p hp => congrArg (f p) (ha p hp))
  change (∑ p ∈ (80:ℕ).primesLE, f p (p.log 80))-(∑ p ∈ old, f p (p.log 64)) =
    ∑ p ∈ added, f p 1
  rw [hset,sum_union hd,oldeq,neweq]
  ring

/-- At x=64, h=16, every new prime power is a first winding. -/
theorem worked_window :
    S 80-S 64 = ∑ p ∈ ({67,71,73,79}:Finset ℕ), Real.log p*(phase p).re ∧
    G 80-G 64 = ∑ p ∈ ({67,71,73,79}:Finset ℕ),
      Real.log p*((1-2*defect p)*(phase p).re) := by
  constructor
  · simp only [S,Nat.floor_ofNat]
    simpa [rowS] using interval_64_80 (fun p K => Real.log p*rowS (phase p) K)
  · simp only [G,Nat.floor_ofNat]
    rw [interval_64_80 (fun p K => Real.log p*rowG (phase p) (defect p) K)]
    apply sum_congr rfl
    intro p _
    apply congrArg (fun t : ℝ => Real.log p*t)
    simp only [rowG,sum_range_one,Nat.zero_add,meanTrace,pow_one,Complex.neg_re]
    ring

end WilsonWindows
end

#print axioms WilsonWindows.window_tracking
#print axioms WilsonWindows.window_tracking_lt_one
#print axioms WilsonWindows.window_relative_bound
#print axioms WilsonWindows.centered_window_rate
#print axioms WilsonWindows.rh_window_law
#print axioms WilsonWindows.prime_two_row
#print axioms WilsonWindows.rational_prime_two_lower
#print axioms WilsonWindows.reconciliation_band
#print axioms WilsonWindows.field_deficit_tends_to_infinity
#print axioms WilsonWindows.worked_window

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
