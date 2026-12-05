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
import E2b.Parent

open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Topology Matrix
set_option maxHeartbeats 1600000

namespace WilsonExample













noncomputable def scale (x : ℝ) : ℝ := Real.sqrt x*(Real.log x)^2

theorem floorMatching (w : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0≤C)
    (hi : ∀ N : ℕ, 2≤N → 0≤Chebyshev.psi N-cycleSum w N ∧
     Chebyshev.psi N-cycleSum w N ≤ C*(Real.log N)^3/(Real.log 2)^2)
    (x : ℝ) (hx : 2≤x) :
    0≤Chebyshev.psi x-cycleSum w ⌊x⌋₊ ∧ Chebyshev.psi x-cycleSum w ⌊x⌋₊ ≤ C*(Real.log x)^3/(Real.log 2)^2 := by
  have hN : 2≤⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by simpa using hx)
  obtain ⟨ha,hb⟩ := hi _ hN
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  refine ⟨ha,hb.trans ?_⟩
  have hp : (0:ℝ)<⌊x⌋₊ := by exact_mod_cast (show 0<⌊x⌋₊ by omega)
  have hg : (0:ℝ)≤Real.log ⌊x⌋₊ := Real.log_nonneg (by exact_mod_cast (show 1≤⌊x⌋₊ by omega))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg (Real.log_le_log hp (Nat.floor_le (by linarith))) 3) hC) (sq_nonneg _)

theorem logCubeToScale (x : ℝ) (hx : 2≤x) : (Real.log x)^3 ≤ 2*scale x := by
  have hpos : 0<x := by linarith
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hpos)
  rw [Real.log_sqrt hpos.le] at hl
  have hh : Real.log x≤2*Real.sqrt x := by linarith
  unfold scale
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (Real.log x))]

theorem explicitRealBudget (x : ℝ) (hx : 2≤x) :
    0≤Chebyshev.psi x-cycleSum explicitMoment ⌊x⌋₊ ∧
    Chebyshev.psi x-cycleSum explicitMoment ⌊x⌋₊ ≤ 2*(Real.log x)^3/(Real.log 2)^2 :=
  floorMatching explicitMoment 2 (by norm_num) explicitMatching x hx

theorem budgetScale (x : ℝ) (hx : 2≤x) :
    |Chebyshev.psi x-cycleSum explicitMoment ⌊x⌋₊| ≤ (4/(Real.log 2)^2)*scale x := by
  obtain ⟨ha,hb⟩ := explicitRealBudget x hx
  rw [abs_of_nonneg ha]
  calc
    _ ≤ _ := hb
    _ ≤ 2*(2*scale x)/(Real.log 2)^2 := by gcongr; exact logCubeToScale x hx
    _ = _ := by ring

theorem explicitWindowTransfer (K x : ℝ) (hx : 2≤x)
    (h : |cycleSum explicitMoment ⌊x⌋₊-x|≤K*scale x) :
    |Chebyshev.psi x-x|≤(K+4/(Real.log 2)^2)*scale x := by
  have t := abs_add_le (Chebyshev.psi x-cycleSum explicitMoment ⌊x⌋₊) (cycleSum explicitMoment ⌊x⌋₊-x)
  rw [sub_add_sub_cancel] at t
  linarith [budgetScale x hx]

theorem reverseWindowTransfer (K x : ℝ) (hx : 2≤x) (h : |Chebyshev.psi x-x|≤K*scale x) :
    |cycleSum explicitMoment ⌊x⌋₊-x|≤(K+4/(Real.log 2)^2)*scale x := by
  have t := abs_add_le (cycleSum explicitMoment ⌊x⌋₊-Chebyshev.psi x) (Chebyshev.psi x-x)
  rw [sub_add_sub_cancel] at t
  have he := budgetScale x hx
  rw [abs_sub_comm (Chebyshev.psi x) (cycleSum explicitMoment ⌊x⌋₊)] at he
  linarith

theorem conditionalRH (K X0 : ℝ)
    (h : ∀ x : ℝ, X0≤x → |cycleSum explicitMoment ⌊x⌋₊-x|≤K*scale x) : RiemannHypothesis := by
  apply WilsonParent.logarithmicSquareRootRequiresRH
  apply Asymptotics.IsBigO.of_bound (K+4/(Real.log 2)^2)
  filter_upwards [eventually_ge_atTop (max 2 X0)] with x hx
  have h2 := le_trans (le_max_left 2 X0) hx
  have he := explicitWindowTransfer K x h2 (h x ((le_max_right 2 X0).trans hx))
  simp only [Real.norm_eq_abs]
  rw [← Real.sqrt_eq_rpow,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  exact he

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
