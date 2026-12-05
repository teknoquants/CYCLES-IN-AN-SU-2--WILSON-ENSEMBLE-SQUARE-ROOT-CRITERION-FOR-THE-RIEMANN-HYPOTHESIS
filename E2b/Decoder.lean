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














noncomputable def traceCode (p : ℝ) : ℝ := (p^2-1)/(p^2+1)

theorem readTrace (p : ℝ) : (1+traceCode p)/(1-traceCode p) = p^2 := by
  have hp : p^2+1 ≠ 0 := by positivity
  have h : 1-traceCode p = 2/(p^2+1) := by unfold traceCode; field_simp; ring
  rw [h]; unfold traceCode; field_simp <;> ring

theorem readInteger (p : ℝ) (hp : 0 ≤ p) : Real.sqrt ((1+traceCode p)/(1-traceCode p)) = p := by
  rw [readTrace,Real.sqrt_sq hp]

theorem traceSpacing (p : ℝ) :
    traceCode (p+1)-traceCode p = 2*(2*p+1)/((p^2+1)*((p+1)^2+1)) := by
  unfold traceCode
  have h : (p+1)^2+1 ≠ 0 := by positivity
  have h' : p^2+1 ≠ 0 := by positivity
  field_simp <;> ring

theorem decodeSeparation (a b y δ : ℝ) (ha : |y-a| ≤ δ) (hb : |y-b| ≤ δ) (h : 2*δ<b-a) : False := by
  rcases abs_le.mp ha with ⟨_,ha⟩
  rcases abs_le.mp hb with ⟨hb,_⟩
  linarith

theorem windSum (z : ℂ) (K : ℕ) : (z-1)*∑ k ∈ range K, z^(k+1) = z*(z^K-1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ z k]
    ring

theorem windSumBound (z : ℂ) (hz : ‖z‖=1) (K : ℕ) :
    ‖z-1‖ * ‖∑ k ∈ range K, z^(k+1)‖ ≤ 2 := by
  rw [← norm_mul,windSum,norm_mul,hz,one_mul]
  calc
    ‖z^K-1‖ ≤ ‖z^K‖+‖(1:ℂ)‖ := norm_sub_le ..
    _ = 2 := by simp [hz]; norm_num

end WilsonExample

-- Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
-- Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
