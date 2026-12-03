import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

private theorem natPsiHigh (n : ℕ) (hlo : 49863999504 ≤ n) (hhi : n ≤ 1000000000000) :
    |∑ j ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt j - (n : ℝ)| ≤ (94 / 100 : ℝ) * √(n : ℝ) := by
  rcases le_or_gt n 550132269072 with h2 | h2
  · have hsum : ∑ j ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt j = Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
    rw [hsum]
    have hlow : ((49863999504 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlo
    have hhigh : (n : ℝ) ≤ ((550132269072 : ℕ) : ℝ) := Nat.cast_le.mpr h2
    convert (W11bLeaf.both.comp (Psi12.range4.comp (Psi13.range4.comp Psi14.rangeA))) n hlow hhigh using 1
    norm_num
  rcases le_or_gt n 750000000000 with h3 | h3
  · exact Conjectures.Cuts.Task67355b135a5a1ae0ca134930 n (by omega) (by norm_num; omega) h3
  · exact Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838 n (by omega) (by norm_num; omega) h3.le

theorem Conjectures.Cuts.Task9735a555a6e03c94a8c560af : (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro n hlo hhi
  norm_num at hlo hhi
  exact natPsiHigh n (by omega) hhi
