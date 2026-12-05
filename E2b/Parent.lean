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

open Complex Set Filter Asymptotics MeasureTheory
open scoped BigOperators Topology Matrix
set_option maxHeartbeats 1600000

namespace WilsonParent











noncomputable def regularizedZeta : ℂ → ℂ :=
  Function.update (fun s => (s-1)*riemannZeta s) 1 1

def rightHalf : Set ℂ := {s | 1/2<s.re}

def PsiError : Prop := ∀ ε : ℝ, 0<ε →
  (fun t : ℝ => Chebyshev.psi t-t) =O[atTop] (fun t : ℝ => t^(1/2+ε : ℝ))

noncomputable def cutError (t : ℝ) : ℂ :=
  ((Ioi (1:ℝ)).indicator (fun x : ℝ => Chebyshev.psi x-x) t : ℝ)

theorem regularizedEntire : Differentiable ℂ regularizedZeta := by
  have off (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ regularizedZeta s := by
    have near : regularizedZeta =ᶠ[𝓝 s] (fun z => (z-1)*riemannZeta z) := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      exact Function.update_of_ne hz _ _
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hs))).congr_of_eventuallyEq near
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (f:=regularizedZeta) ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact off z hz
    · simpa only [regularizedZeta,continuousAt_update_same] using riemannZeta_residue_one
  · exact off s hs

theorem zeroExclusionIffRH :
    (∀ s ∈ rightHalf, regularizedZeta s≠0) ↔ RiemannHypothesis := by
  constructor
  · intro exclude s hz htriv h1
    have h0 : s≠0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hΓ : Complex.Gammaℝ s ≠ 0 := by
      intro he
      obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ n => exact htriv ⟨n, by rw [hn,Nat.cast_succ]; ring⟩
    have completeZero : completedRiemannZeta s=0 := by
      rw [riemannZeta_def_of_ne_zero h0,div_eq_zero_iff] at hz
      exact hz.resolve_right hΓ
    have reflected : riemannZeta (1-s)=0 := by
      rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr h1.symm),
        completedRiemannZeta_one_sub,completeZero,zero_div]
    apply le_antisymm
    · by_contra! high
      apply exclude s high
      simp [regularizedZeta,Function.update_of_ne h1,hz]
    · by_contra! low
      have high : 1-s ∈ rightHalf := by
        change 1/2 < (1-s).re
        rw [Complex.sub_re,Complex.one_re]; linarith
      have hr : 1-s ≠ 1 := by intro he; apply h0; linear_combination -he
      exact exclude (1-s) high (by simp [regularizedZeta,Function.update_of_ne hr,reflected])
  · intro rh s hs
    rcases eq_or_ne s 1 with rfl | h1
    · simp [regularizedZeta]
    · rw [regularizedZeta,Function.update_of_ne h1]
      apply mul_ne_zero (sub_ne_zero.mpr h1)
      intro hz
      have hn : ¬∃ n : ℕ, s = -2*(n+1) := by
        rintro ⟨n,rfl⟩
        change 1/2 < ((-2 : ℂ)*(n+1)).re at hs
        simp [Complex.mul_re] at hs
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      exact (show 1/2<s.re from hs).ne' (rh s hz hn h1)

theorem mellinErrorAnalytic (bound : PsiError) :
    AnalyticOnNhd ℂ (fun s => mellin cutError (-s)) rightHalf := by
  have hopen : IsOpen rightHalf := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hopen
  intro s hs
  let ε := (s.re-1/2)/2
  have he : 0<ε := by dsimp [ε]; linarith [show 1/2<s.re from hs]
  have hloc : LocallyIntegrableOn cutError (Ioi 0) := by
    apply Complex.ofRealCLM.locallyIntegrableOn_comp
    exact (((Chebyshev.psi_mono.locallyIntegrable.sub continuous_id.locallyIntegrable).indicator
      measurableSet_Ioi).locallyIntegrableOn _)
  have ht : cutError =O[atTop] (fun x : ℝ => x^(1/2+ε : ℝ)) := by
    obtain ⟨C,_,hC⟩ := (bound ε he).exists_pos
    apply IsBigO.of_bound C
    filter_upwards [hC.bound,eventually_gt_atTop (1:ℝ)] with x hx hx1
    simpa only [cutError,Set.indicator_of_mem (show x ∈ Ioi (1:ℝ) from hx1),
      Complex.norm_real] using hx
  have hb : cutError =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x^(s.re+1)) := by
    apply IsBigO.of_bound 1
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx
    simp [cutError,Set.indicator_of_notMem (show x ∉ Ioi (1:ℝ) by exact not_lt.mpr (show x<1 from hx).le)]
  have hm := mellin_differentiableAt_of_isBigO_rpow (a:=-(1/2+ε)) (b:=-(s.re+1))
    (s:=-s) hloc (by simpa using ht) (by simp [ε]; linarith [show 1/2<s.re from hs])
    (by simpa using hb) (by simp)
  exact (hm.comp s (differentiableAt_id.neg)).differentiableWithinAt

theorem arithmeticMellinIdentity (s : ℂ) (hs : 1<s.re) :
    -deriv riemannZeta s / riemannZeta s =
      s * (1/(s-1)+mellin cutError (-s)) := by
  let a := ArithmeticFunction.vonMangoldt
  have sums (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, a k) = Chebyshev.psi n := by
    simp [Chebyshev.psi,a,← Finset.Icc_add_one_left_eq_Ioc]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1:ℝ)) := by
    apply IsBigO.of_bound (Real.log 4+4)
    apply Eventually.of_forall
    intro n
    simpa [sums,abs_of_nonneg (Chebyshev.psi_nonneg _)] using
      (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n))
  have integralRep := LSeries_eq_mul_integral_of_nonneg a zero_le_one hs hO
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sumsC (t : ℝ) : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (a k : ℂ)) = (Chebyshev.psi t : ℂ) := by
    rw [← Complex.ofReal_sum,sums,← Chebyshev.psi_eq_psi_coe_floor]
  simp_rw [sumsC,neg_add'] at integralRep
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,integralRep]
  congr 1
  have ht : (-s).re < -1 := by simpa using hs
  have intMain := integrableOn_Ioi_cpow_of_lt ht (c:=1) zero_lt_one
  have main : (∫ t : ℝ in Ioi 1, (t : ℂ)^(-s)) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt ht zero_lt_one,ofReal_one,one_cpow]
    rw [show -s+1 = -(s-1) by ring,neg_div_neg_eq]
  have intFull : IntegrableOn (fun t : ℝ => (Chebyshev.psi t : ℂ)*(t:ℂ)^(-s-1)) (Ioi 1) := by
    apply (intMain.norm.const_mul (Real.log 4+4)).mono'
    · apply Measurable.aestronglyMeasurable
      exact (Complex.measurable_ofReal.comp Chebyshev.psi_mono.measurable).mul (by fun_prop)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have ht0 : 0<t := lt_trans zero_lt_one ht
      have htC : (t:ℂ)≠0 := by exact_mod_cast ht0.ne'
      rw [Complex.cpow_sub _ _ htC,Complex.cpow_one,norm_mul,norm_div,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Chebyshev.psi_nonneg _),
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0.le]
      have b := mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht0.le)
        (div_nonneg (norm_nonneg ((t:ℂ)^(-s))) ht0.le)
      field_simp [ht0.ne'] at b ⊢
      nlinarith only [b]
  have cutEq : mellin cutError (-s) =
      ∫ t : ℝ in Ioi 1, ((Chebyshev.psi t : ℂ)*(t:ℂ)^(-s-1) - (t:ℂ)^(-s)) := by
    unfold mellin
    have point (t : ℝ) : (t:ℂ)^(-s-1) • cutError t =
        (Ioi (1:ℝ)).indicator
        (fun x : ℝ => (Chebyshev.psi x : ℂ)*(x:ℂ)^(-s-1) - (x:ℂ)^(-s)) t := by
      by_cases h : 1<t
      · have hn : (t:ℂ)≠0 := by exact_mod_cast (lt_trans zero_lt_one h).ne'
        simp only [cutError,Set.indicator_of_mem (show t ∈ Ioi (1:ℝ) from h),Complex.ofReal_sub,smul_eq_mul,
          Complex.cpow_sub _ _ hn,Complex.cpow_one]
        field_simp
      · simp [cutError,Set.indicator_of_notMem (show t ∉ Ioi (1:ℝ) from h)]
    simp_rw [point]
    rw [setIntegral_indicator measurableSet_Ioi]
    simp
  rw [cutEq, integral_sub intFull intMain,← main]
  ring

theorem analyticODEExclusion (F H : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (conn : IsPreconnected U) (hf : AnalyticOnNhd ℂ F U) (hh : AnalyticOnNhd ℂ H U)
    (ode : ∀ z ∈ U, deriv F z=H z*F z) (b : ℂ) (hb : b ∈ U) (hn : F b≠0) :
    ∀ s ∈ U, F s≠0 := by
  intro s hs hz
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU s hs
  let B := Metric.ball s r
  have sm : s∈B := Metric.mem_ball_self hr
  obtain ⟨P,hP⟩ := (hh.differentiableOn.mono hball).isExactOn_ball
  let g := fun z => Complex.exp (-P z)*F z
  have dg (z : ℂ) (hzB : z ∈ B) : HasDerivAt g 0 z := by
    have d := (((hP z hzB).neg).cexp).mul (hf z (hball hzB)).differentiableAt.hasDerivAt
    convert d using 1
    rw [ode z (hball hzB)]
    ring
  have eqB : EqOn g (fun _ => (0:ℂ)) B :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball s r).isPreconnected
      (fun z hzB => (dg z hzB).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun z hzB => by simp [(dg z hzB).deriv]) sm (by simp [g,hz])
  have germ : F =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [Metric.ball_mem_nhds s hr] with z hzB
    exact (mul_eq_zero.mp (eqB hzB)).resolve_left (Complex.exp_ne_zero _)
  exact hn (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn hs germ hb)

theorem squareRootPsiRequiresRH (bound : PsiError) : RiemannHypothesis := by
  let H := fun s : ℂ => -1-s*mellin cutError (-s)
  have hH : AnalyticOnNhd ℂ H rightHalf :=
    fun s hs => analyticAt_const.sub (analyticAt_id.mul (mellinErrorAnalytic bound s hs))
  have hF : AnalyticOnNhd ℂ regularizedZeta rightHalf := fun s _ => regularizedEntire.analyticAt s
  have odeRight (z : ℂ) (hz : 1<z.re) : deriv regularizedZeta z=H z*regularizedZeta z := by
    have h1 : z≠1 := by rintro rfl; norm_num at hz
    have hζ := riemannZeta_ne_zero_of_one_lt_re hz
    have d := ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta h1).hasDerivAt
    have near : regularizedZeta =ᶠ[𝓝 z] (fun t => (t-1)*riemannZeta t) := by
      filter_upwards [eventually_ne_nhds h1] with t ht
      exact Function.update_of_ne ht _ _
    have df : deriv (fun t : ℂ => (t-1)*riemannZeta t) z =
        1*riemannZeta z+(z-1)*deriv riemannZeta z := d.deriv
    rw [near.deriv_eq,df,near.eq_of_nhds]
    have eq := arithmeticMellinIdentity z hz
    dsimp [H]
    field_simp [hζ,sub_ne_zero.mpr h1] at eq ⊢
    linear_combination -eq
  have h2 : (2:ℂ) ∈ rightHalf := by norm_num [rightHalf]
  have near2 : ∀ᶠ z : ℂ in 𝓝 2, 1<z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have conn := (convex_halfSpace_re_gt (1/2)).isPreconnected
  have hdF : AnalyticOnNhd ℂ (deriv regularizedZeta) rightHalf := fun z hz => (hF z hz).deriv
  have allOde := hdF.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hH z hz).mul (hF z hz))
      conn h2 (near2.mono (fun z hz => odeRight z hz))
  apply zeroExclusionIffRH.mp
  exact analyticODEExclusion regularizedZeta H rightHalf (isOpen_lt continuous_const Complex.continuous_re)
    conn hF hH (fun z hz => allOde hz) 1 (by norm_num [rightHalf]) (by simp [regularizedZeta])

theorem logarithmicSquareRootRequiresRH
    (h : (fun x : ℝ => Chebyshev.psi x-x) =O[atTop]
      (fun x : ℝ => x^(1/2 : ℝ)*(Real.log x)^2)) : RiemannHypothesis := by
  apply squareRootPsiRequiresRH
  intro ε he
  have hl : (fun x : ℝ => (Real.log x)^2) =O[atTop] (fun x : ℝ => x^ε) := by
    simpa only [Real.rpow_natCast] using (isLittleO_log_rpow_rpow_atTop (2:ℕ) he).isBigO
  apply h.trans
  apply ((isBigO_refl (fun x : ℝ => x^(1/2 : ℝ)) atTop).mul hl).congr' (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (Real.rpow_add hx _ _).symm

theorem weightedTransferToPsi (a : ℕ → ℝ) (x boundA boundB : ℝ)
    (cycles : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)-x| ≤ boundA)
    (matching : |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n - a n)| ≤ boundB) :
    |Chebyshev.psi x-x| ≤ boundA+boundB := by
  rw [Finset.sum_sub_distrib,← Chebyshev.psi] at matching
  have t := abs_add_le (Chebyshev.psi x-∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)
    ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)-x)
  rw [sub_add_sub_cancel] at t
  linarith

theorem wilsonTransferNecessity (a : ℕ → ℝ)
    (err : ℝ → ℝ) (hscale : err =O[atTop] (fun x : ℝ => x^(1/2 : ℝ)*(Real.log x)^2))
    (hcycle : ∀ᶠ x : ℝ in atTop, |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)-x| ≤ err x)
    (hmatch : ∀ᶠ x : ℝ in atTop,
      |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n - a n)| ≤ err x) :
    RiemannHypothesis := by
  apply logarithmicSquareRootRequiresRH
  apply IsBigO.trans _ hscale
  apply IsBigO.of_bound 2
  filter_upwards [hcycle,hmatch] with x hc hm
  have h := weightedTransferToPsi a x (err x) (err x) hc hm
  simp only [Real.norm_eq_abs]
  linarith [le_abs_self (err x)]

end WilsonParent

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
