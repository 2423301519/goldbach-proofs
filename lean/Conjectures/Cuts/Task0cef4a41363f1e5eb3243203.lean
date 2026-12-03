import Mathlib
import Conjectures.Cuts.Task046dcd935eb10cc193ca4c5b
import Conjectures.Cuts.Taskc970eabf441444d74f9a5fff

theorem Conjectures.Cuts.Task0cef4a41363f1e5eb3243203 : (∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  have hs : (0 : ℝ) ≤ √x1 := Real.sqrt_nonneg _
  have a1 : x1 - Chebyshev.psi x1 ≤ (47 / 50 : ℝ) * √x1 := by
    by_cases c1 : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ)
    · have h := Conjectures.Cuts.Task046dcd935eb10cc193ca4c5b x1 (by linarith) (by linarith)
      linarith [(abs_le.mp h).1]
    · have h := Conjectures.Cuts.Taskc970eabf441444d74f9a5fff x1 (by linarith) (by linarith)
      linarith [h]
  exact by linarith
