import Mathlib
import Conjectures.Cuts.Task875e5842896d193009aad8d8
import Conjectures.Cuts.Task9517ac57ee2129528abaeb93

namespace PCoverb18f7edcP875e589517ac

open Finset

theorem psi_natCast (n : ℕ) : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k := by
  have h : range (n + 1) = insert 0 (Ioc 0 n) := by ext k; simp only [mem_range, mem_insert, mem_Ioc]; omega
  rw [Chebyshev.psi, Nat.floor_natCast, h, Finset.sum_insert (by simp)]; simp

end PCoverb18f7edcP875e589517ac

theorem Conjectures.Cuts.Taskb18f7edca4f47990bc5b32db : (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → ↑x1 - ∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x1 h1 h2
  have hs : (0 : ℝ) ≤ √(↑x1 : ℝ) := Real.sqrt_nonneg _
  have e0 := PCoverb18f7edcP875e589517ac.psi_natCast x1
  have a1 : (↑x1 : ℝ) - Chebyshev.psi (↑x1 : ℝ) ≤ (47 / 50 : ℝ) * √(↑x1 : ℝ) := by
    by_cases c1 : x1 ≤ (300000000000 : ℕ)
    · have h := Conjectures.Cuts.Task875e5842896d193009aad8d8 x1 (by omega) (by omega) (by omega)
      linarith [(abs_le.mp h).1]
    · have h := Conjectures.Cuts.Task9517ac57ee2129528abaeb93 x1 (by omega) (by omega) (by omega)
      linarith [(abs_le.mp h).1]
  exact by linarith
