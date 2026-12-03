import Mathlib
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838
import Conjectures.Cuts.Task37c554ff148b52930367d702
open private Psi14.rangeB from Conjectures.Cuts.Task67355b135a5a1ae0ca134930
open private Psi14.rangeC from Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

theorem Conjectures.Cuts.Taskcd315a96cb913a3f0fd857f8 : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → (0 : ℝ) ≤ x1 → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  have key : ∀ x : ℝ, (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x - x| ≤ 0.94 * √x := by
    intro x h1 h2
    by_cases c1 : x ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 x h1 c1
    · by_cases c2 : x ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
      · exact Conjectures.Cuts.Task37c554ff148b52930367d702 x (not_le.mp c1) c2
      · have hlow : ((49863999504 : ℕ) : ℝ) ≤ x :=
          (by norm_num : ((49863999504 : ℕ) : ℝ) ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)).trans (not_le.mp c2).le
        have hhigh : x ≤ ((1000002830352 : ℕ) : ℝ) :=
          h2.trans (by norm_num : (10 : ℝ) ^ (12 : ℕ) ≤ ((1000002830352 : ℕ) : ℝ))
        exact (W11bLeaf.both.comp (Psi12.range4.comp (Psi13.range4.comp (Psi14.rangeA.comp (Psi14.rangeB.comp Psi14.rangeC))))) x hlow hhigh
  intro x h1 h2 _
  have h := (abs_le.mp (key x h1 h2)).1
  linarith
