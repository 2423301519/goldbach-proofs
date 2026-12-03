import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838
import Conjectures.Cuts.Task6f12aa5e951b69594961b022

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

theorem Conjectures.Cuts.Taskfc99b64fc4d76bb790caf42c : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hlo hhi
  by_cases h11 : x ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact (abs_le.mp (Conjectures.Cuts.Task6f12aa5e951b69594961b022 x h11 hlo hhi)).2
  by_cases h55 : x ≤ ((550132269072 : ℕ) : ℝ)
  · have hlow : ((49863999504 : ℕ) : ℝ) ≤ x := by push_cast; norm_num at h11; linarith
    exact (abs_le.mp ((W11bLeaf.both.comp (Psi12.range4.comp (Psi13.range4.comp Psi14.rangeA))) x hlow h55)).2
  have hx0 : (0 : ℝ) ≤ x := by norm_num at h11; linarith
  set n := ⌊x⌋₊ with hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hn55 : 550132269072 ≤ n := by
    rw [hn]; apply Nat.le_floor; push_cast at h55 ⊢; linarith
  have hn12 : n ≤ 1000000000000 := by
    rw [hn]; apply Nat.floor_le_of_le; push_cast; norm_num at hhi ⊢; linarith
  have hpsi : Chebyshev.psi x = Chebyshev.psi (n : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hsum : ∑ j ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt j = Chebyshev.psi n := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have hb := natPsiHigh n (by omega) hn12
  rw [hsum] at hb
  have hup := (abs_le.mp hb).2
  have hsq : √(n : ℝ) ≤ √x := Real.sqrt_le_sqrt hnx
  rw [hpsi]
  nlinarith [hsq, hup, hnx]
