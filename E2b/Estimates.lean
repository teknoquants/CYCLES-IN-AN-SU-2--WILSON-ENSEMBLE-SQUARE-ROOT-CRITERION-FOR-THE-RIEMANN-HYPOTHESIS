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














theorem splitBulkRepeats (T I R m B C : ℝ) (hid : T = I + R + m)
    (hi : |I| ≤ B) (hr : |R| ≤ C) : |T-m| ≤ B+C := by
  rw [hid,add_sub_cancel_right]
  exact (abs_add_le ..).trans (add_le_add hi hr)

theorem geometricCap (r : ℝ) (hr : 1<r) (k : ℕ) :
    ∑ d ∈ range k, r^(d+1) ≤ r/(r-1)*r^k := by
  have hpos : 0<r-1 := by linarith
  have hn : 0≤r := by linarith
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ ≤ r/(r-1)*r^k+r^k*r := by linarith
      _ = r/(r-1)*(r^k*r) := by field_simp; ring

theorem intervalTailBudget (v t : ℝ) (J : ℕ) (hv : v<1) (ht : 0≤t) (htv : t≤v) :
    2*t^(2*J)/(1-t^2) ≤ 2*t^(2*J)/(1-v^2) := by
  have h1 : 0<1-v^2 := by nlinarith [sq_nonneg v,mul_pos (by linarith : 0<1-v) (by linarith : 0<1+v)]
  have he := pow_le_pow_left₀ ht htv 2
  apply div_le_div_of_nonneg_left (by positivity) h1
  linarith

theorem integerCellTest (s lo hi n x C : ℝ) (hl : lo ≤ s) (hh : s≤hi)
    (hleft : n≤x) (hright : x≤n+1) (h1 : hi-n≤C) (h2 : n+1-lo≤C) : |s-x|≤C := by
  rw [abs_le]
  constructor <;> linarith

theorem sameFieldCost (D L C : ℝ) (hD : 0 ≤ D) (h : D ≤ L^3*C) : |D| ≤ L^3*C := by rwa [abs_of_nonneg hD]

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
