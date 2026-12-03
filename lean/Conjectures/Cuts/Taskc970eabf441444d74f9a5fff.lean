import Mathlib
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838
open private Psi14.rangeB from Conjectures.Cuts.Task67355b135a5a1ae0ca134930
open private Psi14.rangeC from Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

theorem Conjectures.Cuts.Taskc970eabf441444d74f9a5fff : (∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  have key : ∀ x : ℝ, (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x - x| ≤ 0.94 * √x := by
    intro x h1 h2
    have hlow : ((300002852880 : ℕ) : ℝ) ≤ x :=
      (by norm_num : ((300002852880 : ℕ) : ℝ) ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ)).trans h1
    have hhigh : x ≤ ((1000002830352 : ℕ) : ℝ) :=
      h2.trans (by norm_num : (10 : ℝ) ^ (12 : ℕ) ≤ ((1000002830352 : ℕ) : ℝ))
    exact (Psi13.range4.comp (Psi14.rangeA.comp (Psi14.rangeB.comp Psi14.rangeC))) x hlow hhigh
  intro x h1 h2
  have h := (abs_le.mp (key x h1 h2)).1
  linarith
