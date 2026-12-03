import Mathlib
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838
open private Psi14.rangeB from Conjectures.Cuts.Task67355b135a5a1ae0ca134930
open private Psi14.rangeC from Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

theorem Conjectures.Cuts.Task8ab6f115487f9cc799d02ba1 : (∀ (x1 : ℝ), ((10 : ℝ) ^ (11 : ℕ) + (10 : ℝ) ^ (12 : ℕ)) / (2 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  have key : ∀ x : ℝ, ((10 : ℝ) ^ (11 : ℕ) + (10 : ℝ) ^ (12 : ℕ)) / (2 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x - x| ≤ 0.94 * √x := by
    intro x h1 h2
    have hlow : ((500001947664 : ℕ) : ℝ) ≤ x :=
      (by norm_num : ((500001947664 : ℕ) : ℝ) ≤ ((10 : ℝ) ^ (11 : ℕ) + (10 : ℝ) ^ (12 : ℕ)) / (2 : ℝ)).trans h1
    have hhigh : x ≤ ((1000002830352 : ℕ) : ℝ) :=
      h2.trans (by norm_num : (10 : ℝ) ^ (12 : ℕ) ≤ ((1000002830352 : ℕ) : ℝ))
    exact ((Psi14.rangeA.comp (Psi14.rangeB.comp Psi14.rangeC))) x hlow hhigh
  intro x h1 h2
  exact key x h1.le h2
