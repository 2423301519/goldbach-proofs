import Mathlib
import Conjectures.Cuts.Task875e5842896d193009aad8d8
import Conjectures.Cuts.Task9517ac57ee2129528abaeb93

-- The range [10^11, 3*10^11] is Conjectures.Cuts.Task875e5842896d193009aad8d8 of this repository (kewang0622, commit 5b207a3607ea342642d1290004ec80b50a065668);
-- the range [3*10^11, 5*10^11] is Conjectures.Cuts.Task9517ac57ee2129528abaeb93 of this repository (kewang0622, commit bd33c3941beb57f59da0b63e7a0614343104e7cf).
-- New here: only the case split at 3*10^11. Following the pattern of
-- Conjectures.Cuts.Task6a06a16dfed58dc8539b798f (saladday, commit 5b0d7f6113a441ee89239de4640ac216d0dcd5e0), the side conditions are
-- discharged by omega and the bound is transferred by linarith. Nothing else is new.

theorem Conjectures.Cuts.Task525253c7f9544942e8f95d65 : (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x1 h1 h2
  by_cases c1 : x1 ≤ (300000000000 : ℕ)
  · have h := Conjectures.Cuts.Task875e5842896d193009aad8d8 x1 (by omega) (by omega) (by omega)
    have h' := abs_le.mp h
    exact abs_le.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩
  · have h := Conjectures.Cuts.Task9517ac57ee2129528abaeb93 x1 (by omega) (by omega) (by omega)
    have h' := abs_le.mp h
    exact abs_le.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩
