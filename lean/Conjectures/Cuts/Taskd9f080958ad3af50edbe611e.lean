import Mathlib
import Conjectures.Cuts.Task875e5842896d193009aad8d8
import Conjectures.Cuts.Task9517ac57ee2129528abaeb93
import Conjectures.Cuts.Task67355b135a5a1ae0ca134930
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

open Finset

private theorem psiNatEq (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]

private theorem natBound : ∀ n : ℕ, (10 : ℕ) ^ (11 : ℕ) ≤ n → n ≤ (10 : ℕ) ^ (12 : ℕ) →
    |∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k - (n : ℝ)|
      ≤ (94 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
  intro n h1 h2
  by_cases h3 : n ≤ 300000000000
  · exact Conjectures.Cuts.Task875e5842896d193009aad8d8 n h1 (le_trans h3 (by norm_num)) h3
  · have h3' : (300000000000 : ℕ) ≤ n := by omega
    by_cases h4 : n ≤ 500000000000
    · exact Conjectures.Cuts.Task9517ac57ee2129528abaeb93 n h1 h4 h3'
    · have h4' : (500000000000 : ℕ) ≤ n := by omega
      by_cases h5 : n ≤ 750000000000
      · exact Conjectures.Cuts.Task67355b135a5a1ae0ca134930 n h4' h2 h5
      · exact Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838 n h4' h2 (by omega)

private theorem upperOfNat {a b : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, a ≤ n → n ≤ b →
      (∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) - (n : ℝ)
        ≤ c * Real.sqrt (n : ℝ)) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → Chebyshev.psi x - x ≤ c * Real.sqrt x := by
  intro x hxa hxb
  have hx0 : (0 : ℝ) ≤ x := le_trans (by exact_mod_cast a.zero_le) hxa
  set n : ℕ := ⌊x⌋₊ with hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have ha : a ≤ n := Nat.le_floor hxa
  have hb : n ≤ b := by
    have h1 : (n : ℝ) ≤ (b : ℝ) := le_trans hnx hxb
    exact_mod_cast h1
  have hpsi : Chebyshev.psi x = Chebyshev.psi (n : ℝ) := by
    rw [hn]
    exact Chebyshev.psi_eq_psi_coe_floor x
  have hstep : Chebyshev.psi (n : ℝ) - x ≤
      (∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) - (n : ℝ) := by
    rw [psiNatEq]
    linarith
  have hbound := h n ha hb
  have hmono : Real.sqrt (n : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
  calc Chebyshev.psi x - x = Chebyshev.psi (n : ℝ) - x := by rw [hpsi]
    _ ≤ (∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) - (n : ℝ) := hstep
    _ ≤ c * Real.sqrt (n : ℝ) := hbound
    _ ≤ c * Real.sqrt x := mul_le_mul_of_nonneg_left hmono hc

theorem Conjectures.Cuts.Taskd9f080958ad3af50edbe611e : (∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x h1 h2
  have e1 : (((10 : ℕ) ^ (11 : ℕ) : ℕ) : ℝ) = (10 : ℝ) ^ (11 : ℕ) := by norm_num
  have e2 : (((10 : ℕ) ^ (12 : ℕ) : ℕ) : ℝ) = (10 : ℝ) ^ (12 : ℕ) := by norm_num
  have hc := upperOfNat (a := (10 : ℕ) ^ (11 : ℕ)) (b := (10 : ℕ) ^ (12 : ℕ))
    (c := 94 / 100) (by norm_num)
    (fun n ha hb => (abs_le.mp (natBound n ha hb)).2) x (by rw [e1]; exact h1) (by rw [e2]; exact h2)
  simpa [show (94 : ℝ) / 100 = 0.94 by norm_num] using hc
