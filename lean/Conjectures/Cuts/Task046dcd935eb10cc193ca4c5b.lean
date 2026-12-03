import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Task9517ac57ee2129528abaeb93

theorem Conjectures.Cuts.Task046dcd935eb10cc193ca4c5b :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 hlo hhi
  have hRange : ChebyshevRangeA94d.PsiVariantWalk.RangeBoth 49863999504 500001947664 :=
    ChebyshevRangeA94d.PsiVariantWalk.RangeBoth.comp W11bLeaf.both
      (ChebyshevRangeA94d.PsiVariantWalk.RangeBoth.comp Psi12.range4 Psi13.range4)
  have hA : ((49863999504 : ℕ) : ℝ) ≤ x1 := by
    have : ((49863999504 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (11 : ℕ) := by norm_num
    linarith
  have hB : x1 ≤ ((500001947664 : ℕ) : ℝ) := by
    have : (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ ((500001947664 : ℕ) : ℝ) := by norm_num
    linarith
  exact hRange x1 hA hB
