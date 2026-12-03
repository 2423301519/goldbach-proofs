import Mathlib
import Conjectures.Cuts.Task046dcd935eb10cc193ca4c5b
import Conjectures.Cuts.Taskb2be226ad55306fdc652c807

theorem Conjectures.Cuts.Task382e4a874136edaf294b9419 : (∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) < x1 → (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h1 h2 h3
  have hs : (0 : ℝ) ≤ √x1 := Real.sqrt_nonneg _
  have a1 : Chebyshev.psi x1 - x1 ≤ (47 / 50 : ℝ) * √x1 := by
    by_cases c1 : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ)
    · have h := Conjectures.Cuts.Task046dcd935eb10cc193ca4c5b x1 (by linarith) (by linarith)
      linarith [(abs_le.mp h).2]
    · have h := Conjectures.Cuts.Taskb2be226ad55306fdc652c807 x1 (by linarith) (by linarith)
      linarith [(abs_le.mp h).2]
  have a2 : x1 - Chebyshev.psi x1 ≤ (47 / 50 : ℝ) * √x1 := by
    by_cases c1 : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ)
    · have h := Conjectures.Cuts.Task046dcd935eb10cc193ca4c5b x1 (by linarith) (by linarith)
      linarith [(abs_le.mp h).1]
    · have h := Conjectures.Cuts.Taskb2be226ad55306fdc652c807 x1 (by linarith) (by linarith)
      linarith [(abs_le.mp h).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
