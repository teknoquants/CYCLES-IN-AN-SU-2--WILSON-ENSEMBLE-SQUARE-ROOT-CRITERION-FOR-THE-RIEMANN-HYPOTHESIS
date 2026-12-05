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














theorem opposedPoint (N : ℕ) :
    Chebyshev.theta N ≤ Chebyshev.psi N - cycleSum (fun _ k => (Complex.I^k).re) N := by
  apply opposedLower
  · intro _ _; simp
  · intro _ _ k; exact (powerTraceDeficit _ Complex.norm_I k).1

theorem binomialControl (N : ℕ) :
    (N:ℝ)*Real.log 2 - Real.log (N+1) - 2*Real.sqrt N*Real.log N ≤ Chebyshev.theta N :=
  Chebyshev.theta_ge N

theorem balancedFiniteLower (N : ℕ) :
    (N:ℝ)*Real.log 2 - Real.log (N+1) - 2*Real.sqrt N*Real.log N ≤
    Chebyshev.psi N - cycleSum (fun _ k => meanMoment 0 k) N :=
  (binomialControl N).trans (balancedLower N)

theorem fourCycles : cycleSum explicitMoment 4 = 8/25*Real.log 2 + 4/5*Real.log 3 := by
  have hp : Nat.primesLE 4 = {2,3} := by decide
  have h2 : Nat.log 2 4 = 2 := by decide
  have h3 : Nat.log 3 4 = 1 := by decide
  unfold cycleSum
  rw [hp,sum_insert (by decide),sum_singleton,h2,h3]
  norm_num [Finset.sum_range_succ,explicitMoment,phase,pow_two,Complex.mul_re]
  <;> ring

theorem fourMismatch :
    Chebyshev.psi 4 - cycleSum explicitMoment 4 = 42/25*Real.log 2 + 1/5*Real.log 3 := by
  have hp : Nat.primesLE 4 = {2,3} := by decide
  have h2 : Nat.log 2 4 = 2 := by decide
  have h3 : Nat.log 3 4 = 1 := by decide
  rw [fourCycles, show Chebyshev.psi 4 = Chebyshev.psi (4:ℕ) by norm_num,
      Chebyshev.psi_eq_sum_mul_log_prime,hp,sum_insert (by decide),sum_singleton,h2,h3]
  norm_num <;> ring

theorem fourInputs :
    |cycleSum explicitMoment 4-4| ≤ 10/3 ∧ |Chebyshev.psi 4-cycleSum explicitMoment 4| ≤ 52/25 := by
  have l2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have l3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
  have u2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have u3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  rw [fourMismatch,fourCycles]
  constructor <;> rw [abs_le] <;> constructor <;> norm_num at * <;> linarith

theorem twoEndpointControl (a b y E : ℝ) (ha : |y-a|≤E) (hb : |y-b|≤E) : b-a≤2*E := by
  rcases abs_le.mp ha with ⟨_,ha⟩
  rcases abs_le.mp hb with ⟨hb,_⟩
  linarith

theorem sameObservationRisk (m n d : ℝ) : |m-n|/2 ≤ max |m-d| |n-d| := by
  have h := abs_add_le (m-d) (d-n)
  rw [sub_add_sub_cancel,abs_sub_comm d n] at h
  linarith [le_max_left |m-d| |n-d|,le_max_right |m-d| |n-d|]

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
