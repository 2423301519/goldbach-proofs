import Mathlib
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task205278aa2a17617033c3bd76
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task9735a555a6e03c94a8c560af
import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8

namespace PCover23b8b816P9735a5

open Finset

theorem psi_natCast (n : ℕ) : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k := by
  have h : range (n + 1) = insert 0 (Ioc 0 n) := by ext k; simp only [mem_range, mem_insert, mem_Ioc]; omega
  rw [Chebyshev.psi, Nat.floor_natCast, h, Finset.sum_insert (by simp)]; simp

theorem w11b (x : ℝ) (h1 : (49863999504 : ℝ) ≤ x) (h2 : x ≤ (100000612368 : ℝ)) :
    |Chebyshev.psi x - x| ≤ 0.94 * √x :=
  W11bLeaf.both x (by norm_num; linarith) (by norm_num; linarith)

end PCover23b8b816P9735a5

theorem Conjectures.Cuts.Task23b8b816d7045706fa33f99b : (∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1) := by
  intro x1 h1 h2 h3
  have hs : (0 : ℝ) ≤ √(↑x1 : ℝ) := Real.sqrt_nonneg _
  have e0 := PCover23b8b816P9735a5.psi_natCast x1
  have a1 : Chebyshev.psi (↑x1 : ℝ) - (↑x1 : ℝ) ≤ (2 : ℝ) * √(↑x1 : ℝ) := by
    by_cases c1 : x1 ≤ (10000000000 : ℕ)
    · have t1 : (8000000000 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (8000000000 : ℕ) ≤ x1 by omega)
      have t2 : (↑x1 : ℝ) ≤ (10000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (10000000000 : ℕ) by omega)
      have h := Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 (↑x1 : ℝ) (by linarith) (by linarith)
      linarith [(abs_le.mp h.1).2]
    · by_cases c2 : x1 ≤ (25000000000 : ℕ)
      · have t1 : (10000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (10000000001 : ℕ) ≤ x1 by omega)
        have t2 : (↑x1 : ℝ) ≤ (25000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (25000000000 : ℕ) by omega)
        have h := Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 (↑x1 : ℝ) (by linarith) (by linarith)
        linarith [(abs_le.mp h).2]
      · by_cases c3 : x1 ≤ (50000000000 : ℕ)
        · have t1 : (25000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (25000000001 : ℕ) ≤ x1 by omega)
          have t2 : (↑x1 : ℝ) ≤ (50000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (50000000000 : ℕ) by omega)
          have h := Conjectures.Cuts.Task37c554ff148b52930367d702 (↑x1 : ℝ) (by linarith) (by linarith)
          linarith [(abs_le.mp h).2]
        · by_cases c4 : x1 ≤ (100000612368 : ℕ)
          · have t1 : (50000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (50000000001 : ℕ) ≤ x1 by omega)
            have t2 : (↑x1 : ℝ) ≤ (100000612368 : ℝ) := by exact_mod_cast (show x1 ≤ (100000612368 : ℕ) by omega)
            have h := PCover23b8b816P9735a5.w11b (↑x1 : ℝ) (by linarith) (by linarith)
            linarith [(abs_le.mp h).2]
          · have h := Conjectures.Cuts.Task9735a555a6e03c94a8c560af x1 (by omega) (by omega)
            linarith [(abs_le.mp h).2]
  have a2 : (↑x1 : ℝ) - Chebyshev.psi (↑x1 : ℝ) ≤ (2 : ℝ) * √(↑x1 : ℝ) := by
    by_cases c1 : x1 ≤ (10000000000 : ℕ)
    · have t1 : (8000000000 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (8000000000 : ℕ) ≤ x1 by omega)
      have t2 : (↑x1 : ℝ) ≤ (10000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (10000000000 : ℕ) by omega)
      have h := Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 (↑x1 : ℝ) (by linarith) (by linarith)
      linarith [(abs_le.mp h.1).1]
    · by_cases c2 : x1 ≤ (25000000000 : ℕ)
      · have t1 : (10000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (10000000001 : ℕ) ≤ x1 by omega)
        have t2 : (↑x1 : ℝ) ≤ (25000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (25000000000 : ℕ) by omega)
        have h := Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 (↑x1 : ℝ) (by linarith) (by linarith)
        linarith [(abs_le.mp h).1]
      · by_cases c3 : x1 ≤ (50000000000 : ℕ)
        · have t1 : (25000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (25000000001 : ℕ) ≤ x1 by omega)
          have t2 : (↑x1 : ℝ) ≤ (50000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (50000000000 : ℕ) by omega)
          have h := Conjectures.Cuts.Task37c554ff148b52930367d702 (↑x1 : ℝ) (by linarith) (by linarith)
          linarith [(abs_le.mp h).1]
        · by_cases c4 : x1 ≤ (100000612368 : ℕ)
          · have t1 : (50000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (50000000001 : ℕ) ≤ x1 by omega)
            have t2 : (↑x1 : ℝ) ≤ (100000612368 : ℝ) := by exact_mod_cast (show x1 ≤ (100000612368 : ℕ) by omega)
            have h := PCover23b8b816P9735a5.w11b (↑x1 : ℝ) (by linarith) (by linarith)
            linarith [(abs_le.mp h).1]
          · have h := Conjectures.Cuts.Task9735a555a6e03c94a8c560af x1 (by omega) (by omega)
            linarith [(abs_le.mp h).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
