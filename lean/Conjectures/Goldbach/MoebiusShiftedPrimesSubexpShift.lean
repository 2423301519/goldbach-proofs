import Mathlib
import New.Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

namespace GoldbachSubexp
open Complex Real Finset MeasureTheory
open scoped FourierTransform
theorem grh_half :
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ),
      χ.IsPrimitive → 0 < z.re → z.re < 1 →
      DirichletCharacter.LFunction χ z = 0 → z.re ≤ (1 / 2 : ℝ) := by
  intro Q _ χ z _ hpos hlt hzero
  exact (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
private lemma gaussian_decay_sum_bound {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, Real.exp (-((m : ℝ) * α) ^ 2)) ≤ 1 / α := by
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      α * Real.exp (-((m : ℝ) * α) ^ 2) ≤
        ∫ u in Set.Ioc (((m - 1 : ℕ) : ℝ) * α) ((m : ℝ) * α), Real.exp (-(u ^ 2)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hlo_le : ((m - 1 : ℕ) : ℝ) * α ≤ (m : ℝ) * α := by
      have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      exact mul_le_mul_of_nonneg_right this hα.le
    have hlen : (m : ℝ) * α - ((m - 1 : ℕ) : ℝ) * α = α := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1]; simp
      rw [this]; ring
    have hconst :
        ∫ _u in Set.Ioc (((m - 1 : ℕ) : ℝ) * α) ((m : ℝ) * α),
          Real.exp (-((m : ℝ) * α) ^ 2) =
        α * Real.exp (-((m : ℝ) * α) ^ 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hlo_le, hlen]
    rw [← hconst]
    refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
    · exact integrableOn_const (by simp)
    · exact (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).integrableOn_Ioc
    · intro u hu
      have hu_nonneg : 0 ≤ u := by
        have h0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * α := by positivity
        exact h0.trans hu.1.le
      have hsq : u ^ 2 ≤ ((m : ℝ) * α) ^ 2 := by
        exact pow_le_pow_left₀ hu_nonneg hu.2 2
      exact Real.exp_le_exp.mpr (neg_le_neg hsq)
  have hsum_int :
      (∑ m ∈ Finset.Icc 1 N,
        ∫ u in Set.Ioc (((m - 1 : ℕ) : ℝ) * α) ((m : ℝ) * α), Real.exp (-(u ^ 2))) =
      ∫ u in Set.Ioc (0 : ℝ) ((N : ℝ) * α), Real.exp (-(u ^ 2)) := by
    clear hterm
    induction N with
    | zero =>
      simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      have hsub : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by simp
      rw [hsub]
      have h0 : (0 : ℝ) ≤ (n : ℝ) * α := by positivity
      have h1 : (n : ℝ) * α ≤ ((n + 1 : ℕ) : ℝ) * α := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        exact mul_le_mul_of_nonneg_right this hα.le
      have hint1 : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2))) (Set.Ioc 0 ((n : ℝ) * α)) :=
        (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).integrableOn_Ioc
      have hint2 : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2)))
          (Set.Ioc ((n : ℝ) * α) (((n + 1 : ℕ) : ℝ) * α)) :=
        (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).integrableOn_Ioc
      rw [add_comm, ← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc hint1 hint2, Set.Ioc_union_Ioc_eq_Ioc h0 h1]
  have hint_full :
      ∫ u in Set.Ioc (0 : ℝ) ((N : ℝ) * α), Real.exp (-(u ^ 2)) ≤ 1 := by
    have hIoi :
        ∫ u in Set.Ioc (0 : ℝ) ((N : ℝ) * α), Real.exp (-(u ^ 2)) ≤
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2)) := by
      refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
      · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn.congr_fun
          (fun u _ => by simp) measurableSet_Ioi
      · exact Filter.Eventually.of_forall fun u => (Real.exp_pos _).le
      · exact Filter.Eventually.of_forall fun u hu => hu.1
    have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2)) = Real.sqrt Real.pi / 2 := by
      have h := integral_gaussian_Ioi (1 : ℝ)
      simpa using h
    have hsqrt_le : Real.sqrt Real.pi / 2 ≤ 1 := by
      have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      have hsq : Real.sqrt Real.pi ≤ 2 := by
        calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hpi
          _ = 2 := by norm_num
      linarith
    exact hIoi.trans (hval.le.trans hsqrt_le)
  have hmul : α * ∑ m ∈ Finset.Icc 1 N, Real.exp (-((m : ℝ) * α) ^ 2) ≤ 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans (hsum_int.le.trans hint_full)
  rw [le_div_iff₀ hα]
  linarith
private lemma gaussian_row_sum_bound
    (Q X : ℕ) (hQ : 1 ≤ Q) (hX : 1 ≤ X) (T : ℝ) (hT : 0 < T)
    (k1 : ℕ) (hk1 : k1 ∈ Finset.Ioc X (4 * X)) :
    (∑ k2 ∈ (Finset.Ioc X (4 * X)).filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
      Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) ≤
      1 + 16 * (X : ℝ) / (T * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hk1_lo : X < k1 := (Finset.mem_Ioc.mp hk1).1
  have hk1_hi : k1 ≤ 4 * X := (Finset.mem_Ioc.mp hk1).2
  let S : Finset ℕ := (Finset.Ioc X (4 * X)).filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q))
  let S_eq := S.filter (fun k2 => k2 = k1)
  let S_gt := S.filter (fun k2 => k1 < k2)
  let S_lt := S.filter (fun k2 => k2 < k1)
  have hpart :
      (∑ k2 ∈ S, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) =
      (∑ k2 ∈ S_eq, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) +
      (∑ k2 ∈ S_gt, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) +
      (∑ k2 ∈ S_lt, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) := by
    have hdisj1 : Disjoint S_eq S_gt := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hdisj2 : Disjoint (S_eq ∪ S_gt) S_lt := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have hlt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    have hunion : S = (S_eq ∪ S_gt) ∪ S_lt := by
      ext k; simp only [S_eq, S_gt, S_lt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk
        rcases lt_trichotomy k k1 with h | h | h
        · exact Or.inr ⟨hk, h⟩
        · exact Or.inl (Or.inl ⟨hk, h⟩)
        · exact Or.inl (Or.inr ⟨hk, h⟩)
      · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hSeq : (∑ k2 ∈ S_eq, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) ≤ 1 := by
    have hsub : S_eq ⊆ {k1} := by
      intro k hk; simp [(Finset.mem_filter.mp hk).2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans ?_
    have hk1_ne : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
    simp [div_self hk1_ne]
  let α : ℝ := T * (Q : ℝ) / (8 * (X : ℝ))
  have hα : 0 < α := by dsimp [α]; positivity
  have hSgt :
      (∑ k2 ∈ S_gt, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) ≤ 1 / α := by
    let f : ℕ → ℕ := fun k2 => (k2 - k1) / Q
    have hmaps : ∀ k2 ∈ S_gt, f k2 ∈ Finset.Icc 1 (4 * X) := by
      intro k2 hk2
      have hS := (Finset.mem_filter.mp hk2).1
      have hgt : k1 < k2 := (Finset.mem_filter.mp hk2).2
      have hIoc := (Finset.mem_filter.mp hS).1
      have hmod : (k2 : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp hS).2
      have hdvd : Q ∣ (k2 - k1) := by
        have hsub : ((k2 - k1 : ℕ) : ZMod Q) = 0 := by
          rw [Nat.cast_sub hgt.le, hmod, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
      have hpos : 1 ≤ (k2 - k1) / Q := by
        rcases hdvd with ⟨m, hm⟩
        have hmpos : 1 ≤ m := by
          by_contra h0; push_neg at h0
          have : m = 0 := by omega
          rw [this, mul_zero] at hm; omega
        rw [hm, Nat.mul_div_cancel_left _ (by omega : 0 < Q)]
        exact hmpos
      have hle : (k2 - k1) / Q ≤ 4 * X := by
        have hk2_hi : k2 ≤ 4 * X := (Finset.mem_Ioc.mp hIoc).2
        exact (Nat.div_le_self _ _).trans (by omega)
      exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
    have hinj : Set.InjOn f S_gt := by
      intro a ha b hb hab
      have hgtA : k1 < a := (Finset.mem_filter.mp ha).2
      have hgtB : k1 < b := (Finset.mem_filter.mp hb).2
      have hmodA : (a : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hmodB : (b : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hdvdA : Q ∣ (a - k1) := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hgtA.le, hmodA, sub_self])
      have hdvdB : Q ∣ (b - k1) := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hgtB.le, hmodB, sub_self])
      have ha_eq : a - k1 = Q * f a := (Nat.mul_div_cancel' hdvdA).symm
      have hb_eq : b - k1 = Q * f b := (Nat.mul_div_cancel' hdvdB).symm
      have : a - k1 = b - k1 := by rw [ha_eq, hb_eq, hab]
      omega
    have hterm_le : ∀ k2 ∈ S_gt,
        Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) ≤
          Real.exp (-((f k2 : ℝ) * α) ^ 2) := by
      intro k2 hk2
      have hS := (Finset.mem_filter.mp hk2).1
      have hgt : k1 < k2 := (Finset.mem_filter.mp hk2).2
      have hIoc := (Finset.mem_filter.mp hS).1
      have hk2_hi : k2 ≤ 4 * X := (Finset.mem_Ioc.mp hIoc).2
      have hmod : (k2 : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp hS).2
      have hdvd : Q ∣ (k2 - k1) := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hgt.le, hmod, sub_self])
      have hdiff : ((k2 : ℝ) - (k1 : ℝ)) = (f k2 : ℝ) * (Q : ℝ) := by
        have hnat : k2 - k1 = f k2 * Q := by
          rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
        have hcast : ((k2 - k1 : ℕ) : ℝ) = (k2 : ℝ) - (k1 : ℝ) := Nat.cast_sub hgt.le
        rw [← hcast, hnat]; push_cast; ring
      have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast (by omega : 0 < k1)
      have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast (by omega : 0 < k2)
      have hlog_ge : (f k2 : ℝ) * (Q : ℝ) / (4 * (X : ℝ)) ≤ Real.log ((k2 : ℝ) / (k1 : ℝ)) := by
        have h1 : 1 - ((k2 : ℝ) / (k1 : ℝ))⁻¹ ≤ Real.log ((k2 : ℝ) / (k1 : ℝ)) :=
          Real.one_sub_inv_le_log_of_pos (by positivity)
        have h2 : 1 - ((k2 : ℝ) / (k1 : ℝ))⁻¹ = ((k2 : ℝ) - (k1 : ℝ)) / (k2 : ℝ) := by
          field_simp [hk1_pos.ne', hk2_pos.ne']
        rw [h2, hdiff] at h1
        have h3 : (f k2 : ℝ) * (Q : ℝ) / (4 * (X : ℝ)) ≤ (f k2 : ℝ) * (Q : ℝ) / (k2 : ℝ) := by
          refine div_le_div_of_nonneg_left (by positivity) hk2_pos ?_
          exact_mod_cast hk2_hi
        exact h3.trans h1
      have hlog_abs : (f k2 : ℝ) * α ≤ |T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2| := by
        have hneg : Real.log ((k1 : ℝ) / (k2 : ℝ)) = -Real.log ((k2 : ℝ) / (k1 : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        have hpos_log : 0 ≤ Real.log ((k2 : ℝ) / (k1 : ℝ)) :=
          Real.log_nonneg ((one_le_div hk1_pos).mpr (by exact_mod_cast hgt.le))
        rw [show T * -Real.log ((k2 : ℝ) / (k1 : ℝ)) / 2 = -(T * Real.log ((k2 : ℝ) / (k1 : ℝ)) / 2) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
        calc (f k2 : ℝ) * α = T * ((f k2 : ℝ) * (Q : ℝ) / (4 * (X : ℝ))) / 2 := by
              dsimp [α]; ring
          _ ≤ T * Real.log ((k2 : ℝ) / (k1 : ℝ)) / 2 := by
              gcongr
      have hsq : ((f k2 : ℝ) * α) ^ 2 ≤ (T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2 := by
        rw [← sq_abs (T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2)]
        exact pow_le_pow_left₀ (by positivity) hlog_abs 2
      exact Real.exp_le_exp.mpr (neg_le_neg hsq)
    calc (∑ k2 ∈ S_gt, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2))
        ≤ ∑ k2 ∈ S_gt, Real.exp (-((f k2 : ℝ) * α) ^ 2) := Finset.sum_le_sum hterm_le
      _ = ∑ m ∈ S_gt.image f, Real.exp (-((m : ℝ) * α) ^ 2) :=
          (Finset.sum_image (f := fun m : ℕ => Real.exp (-((m : ℝ) * α) ^ 2)) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 (4 * X), Real.exp (-((m : ℝ) * α) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ 1 / α := gaussian_decay_sum_bound hα (4 * X)
  have hSlt :
      (∑ k2 ∈ S_lt, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) ≤ 1 / α := by
    let f : ℕ → ℕ := fun k2 => (k1 - k2) / Q
    have hmaps : ∀ k2 ∈ S_lt, f k2 ∈ Finset.Icc 1 (4 * X) := by
      intro k2 hk2
      have hS := (Finset.mem_filter.mp hk2).1
      have hlt : k2 < k1 := (Finset.mem_filter.mp hk2).2
      have hmod : (k2 : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp hS).2
      have hdvd : Q ∣ (k1 - k2) := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hlt.le, hmod, sub_self])
      have hpos : 1 ≤ (k1 - k2) / Q := by
        rcases hdvd with ⟨m, hm⟩
        have hmpos : 1 ≤ m := by
          by_contra h0; push_neg at h0
          have : m = 0 := by omega
          rw [this, mul_zero] at hm; omega
        rw [hm, Nat.mul_div_cancel_left _ (by omega : 0 < Q)]
        exact hmpos
      have hle : (k1 - k2) / Q ≤ 4 * X := (Nat.div_le_self _ _).trans (by omega)
      exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
    have hinj : Set.InjOn f S_lt := by
      intro a ha b hb hab
      have hltA : a < k1 := (Finset.mem_filter.mp ha).2
      have hltB : b < k1 := (Finset.mem_filter.mp hb).2
      have hmodA : (a : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hmodB : (b : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hdvdA : Q ∣ (k1 - a) := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hltA.le, hmodA, sub_self])
      have hdvdB : Q ∣ (k1 - b) := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hltB.le, hmodB, sub_self])
      have ha_eq : k1 - a = Q * f a := (Nat.mul_div_cancel' hdvdA).symm
      have hb_eq : k1 - b = Q * f b := (Nat.mul_div_cancel' hdvdB).symm
      have : k1 - a = k1 - b := by rw [ha_eq, hb_eq, hab]
      omega
    have hterm_le : ∀ k2 ∈ S_lt,
        Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) ≤
          Real.exp (-((f k2 : ℝ) * α) ^ 2) := by
      intro k2 hk2
      have hS := (Finset.mem_filter.mp hk2).1
      have hlt : k2 < k1 := (Finset.mem_filter.mp hk2).2
      have hIoc := (Finset.mem_filter.mp hS).1
      have hk2_lo : X < k2 := (Finset.mem_Ioc.mp hIoc).1
      have hmod : (k2 : ZMod Q) = (k1 : ZMod Q) := (Finset.mem_filter.mp hS).2
      have hdvd : Q ∣ (k1 - k2) := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hlt.le, hmod, sub_self])
      have hdiff : ((k1 : ℝ) - (k2 : ℝ)) = (f k2 : ℝ) * (Q : ℝ) := by
        have hnat : k1 - k2 = f k2 * Q := by
          rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
        have hcast : ((k1 - k2 : ℕ) : ℝ) = (k1 : ℝ) - (k2 : ℝ) := Nat.cast_sub hlt.le
        rw [← hcast, hnat]; push_cast; ring
      have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast (by omega : 0 < k1)
      have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast (by omega : 0 < k2)
      have hlog_ge : (f k2 : ℝ) * (Q : ℝ) / (4 * (X : ℝ)) ≤ Real.log ((k1 : ℝ) / (k2 : ℝ)) := by
        have h1 : 1 - ((k1 : ℝ) / (k2 : ℝ))⁻¹ ≤ Real.log ((k1 : ℝ) / (k2 : ℝ)) :=
          Real.one_sub_inv_le_log_of_pos (by positivity)
        have h2 : 1 - ((k1 : ℝ) / (k2 : ℝ))⁻¹ = ((k1 : ℝ) - (k2 : ℝ)) / (k1 : ℝ) := by
          field_simp [hk1_pos.ne', hk2_pos.ne']
        rw [h2, hdiff] at h1
        have h3 : (f k2 : ℝ) * (Q : ℝ) / (4 * (X : ℝ)) ≤ (f k2 : ℝ) * (Q : ℝ) / (k1 : ℝ) := by
          refine div_le_div_of_nonneg_left (by positivity) hk1_pos ?_
          exact_mod_cast hk1_hi
        exact h3.trans h1
      have hmul_le : (f k2 : ℝ) * α ≤ T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2 := by
        calc (f k2 : ℝ) * α = T * ((f k2 : ℝ) * (Q : ℝ) / (4 * (X : ℝ))) / 2 := by
              dsimp [α]; ring
          _ ≤ T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2 := by gcongr
      have hsq : ((f k2 : ℝ) * α) ^ 2 ≤ (T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmul_le 2
      exact Real.exp_le_exp.mpr (neg_le_neg hsq)
    calc (∑ k2 ∈ S_lt, Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2))
        ≤ ∑ k2 ∈ S_lt, Real.exp (-((f k2 : ℝ) * α) ^ 2) := Finset.sum_le_sum hterm_le
      _ = ∑ m ∈ S_lt.image f, Real.exp (-((m : ℝ) * α) ^ 2) :=
          (Finset.sum_image (f := fun m : ℕ => Real.exp (-((m : ℝ) * α) ^ 2)) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 (4 * X), Real.exp (-((m : ℝ) * α) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ 1 / α := gaussian_decay_sum_bound hα (4 * X)
  have htwo : 1 / α + 1 / α = 16 * (X : ℝ) / (T * (Q : ℝ)) := by
    dsimp [α]; field_simp [hT.ne', hQpos.ne', hXpos.ne']; ring
  linarith [hpart, hSeq, hSgt, hSlt, htwo]
private lemma gaussian_fourier_real (T ξ : ℝ) (hT : 0 < T) :
    ∫ t : ℝ, (Real.exp (-(t / T) ^ 2) : ℂ) * Complex.exp ((t * ξ : ℝ) * Complex.I) =
      ((T * Real.sqrt Real.pi * Real.exp (-(T * ξ / 2) ^ 2) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < (((1 / T ^ 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian (b := ((1 / T ^ 2 : ℝ) : ℂ)) hb (ξ : ℂ)
  have hfun : (fun t : ℝ => (Real.exp (-(t / T) ^ 2) : ℂ) * Complex.exp ((t * ξ : ℝ) * Complex.I)) =
      fun t : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    funext t
    rw [Complex.ofReal_exp, mul_comm]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; field_simp [hT.ne']
  rw [hfun, h]
  have harg1 : (Real.pi : ℂ) / ((1 / T ^ 2 : ℝ) : ℂ) = ((T ^ 2 * Real.pi : ℝ) : ℂ) := by
    push_cast; field_simp [hT.ne']
  have harg2 : -((ξ : ℂ) ^ 2) / (4 * ((1 / T ^ 2 : ℝ) : ℂ)) =
      ((-(T * ξ / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hT.ne']; ring
  rw [harg1, harg2, ← Complex.ofReal_exp]
  have hcpow : (((T ^ 2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((T * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ T ^ 2 * Real.pi)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]
  rw [hcpow]
  push_cast; ring
theorem hybrid_large_sieve_dirichlet
    (Q : ℕ) [NeZero Q] (X : ℕ) (hX : 1 ≤ X)
    (T : ℝ) (hT : 0 < T) (c : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ Q,
      ∫ t in Set.Icc (-T) T,
        ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) *
        (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2 := by
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  let I := Finset.Ioc X (4 * X)
  let F : DirichletCharacter ℂ Q → ℝ → ℂ := fun χ t =>
    ∑ k ∈ I, c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)
  have hF_cont : ∀ χ, Continuous (F χ) := by
    intro χ
    have hsum_cont : ∀ (s : Finset ℕ),
        (∀ k ∈ s, Continuous (fun t : ℝ => c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I))) →
        Continuous (fun t : ℝ => ∑ k ∈ s, c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
    refine hsum_cont I fun k hk => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have := (Finset.mem_Ioc.mp hk).1
      exact_mod_cast (by omega : 0 < k)
    have hcpow : Continuous (fun t : ℝ => (k : ℂ) ^ ((t : ℂ) * Complex.I)) := by
      have hfun : (fun t : ℝ => (k : ℂ) ^ ((t : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (Complex.log (k : ℂ) * ((t : ℂ) * Complex.I)) := by
        funext t; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hk_pos.ne') _
      rw [hfun]
      exact Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal).mul continuous_const))
    exact continuous_const.mul hcpow
  have hF_bdd : ∀ χ t, ‖F χ t‖ ≤ ∑ k ∈ I, ‖c k‖ := by
    intro χ t
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hk_pos]
    simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one]
    have hχ : ‖χ (k : ZMod Q)‖ ≤ 1 := by
      by_cases hu : IsUnit (k : ZMod Q)
      · exact χ.norm_le_one _
      · rw [MulChar.map_nonunit χ hu, norm_zero]; exact zero_le_one
    exact mul_le_of_le_one_right (norm_nonneg _) hχ
  have hg_int : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2)) volume := by
    have h := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / T ^ 2)
    have hfun : (fun t : ℝ => Real.exp (-(1 / T ^ 2) * t ^ 2)) =
        (fun t : ℝ => Real.exp (-(t / T) ^ 2)) := by
      funext t; congr 1; ring
    rwa [hfun] at h
  have hstep1 : ∀ χ,
      (∫ t in Set.Icc (-T) T, ‖F χ t‖ ^ 2) ≤
        Real.exp 1 * ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2 := by
    intro χ
    have hint_gF : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2) volume := by
      refine (hg_int.mul_const ((∑ k ∈ I, ‖c k‖) ^ 2)).mono'
        ((Real.continuous_exp.comp (continuous_neg.comp ((continuous_id.div_const T).pow 2))).mul
          ((hF_cont χ).norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_bdd χ t) 2)
        (Real.exp_pos _).le
    have hle1 : (∫ t in Set.Icc (-T) T, ‖F χ t‖ ^ 2) ≤
        ∫ t in Set.Icc (-T) T, Real.exp 1 * (Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2) := by
      refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
      · exact ((hF_cont χ).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      · exact (hint_gF.const_mul (Real.exp 1)).integrableOn
      · intro t ht
        have htsq : (t / T) ^ 2 ≤ 1 := by
          have habs : |t| ≤ T := abs_le.mpr ht
          have hdiv : |t / T| ≤ 1 := by
            rw [abs_div, abs_of_pos hT, div_le_one hT]; exact habs
          rw [← sq_abs (t / T)]
          nlinarith [abs_nonneg (t / T)]
        have hexp : 1 ≤ Real.exp 1 * Real.exp (-(t / T) ^ 2) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        nlinarith [sq_nonneg ‖F χ t‖]
    have hle2 : (∫ t in Set.Icc (-T) T, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2) ≤
        ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2 :=
      MeasureTheory.setIntegral_le_integral hint_gF (Filter.Eventually.of_forall fun _ => by positivity)
    rw [MeasureTheory.integral_const_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (Real.exp_pos 1).le)
  have hexpand : ∀ χ,
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2) =
        T * Real.sqrt Real.pi *
          ∑ k1 ∈ I, ∑ k2 ∈ I,
            (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))).re *
              Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) := by
    intro χ
    have hnorm_sq : ∀ t : ℝ,
        ((Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2 : ℝ) : ℂ) =
          ∑ k1 ∈ I, ∑ k2 ∈ I,
            (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))) *
              ((Real.exp (-(t / T) ^ 2) : ℂ) *
                Complex.exp ((t * Real.log ((k1 : ℝ) / (k2 : ℝ)) : ℝ) * Complex.I)) := by
      intro t
      have hsq : ((‖F χ t‖ ^ 2 : ℝ) : ℂ) = F χ t * starRingEnd ℂ (F χ t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hsq]
      dsimp only [F]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 hk1 => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 hk2 => ?_
      have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by
        have := (Finset.mem_Ioc.mp hk1).1; exact_mod_cast (by omega : 0 < k1)
      have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by
        have := (Finset.mem_Ioc.mp hk2).1; exact_mod_cast (by omega : 0 < k2)
      have hpow : (k1 : ℂ) ^ ((t : ℂ) * Complex.I) * starRingEnd ℂ ((k2 : ℂ) ^ ((t : ℂ) * Complex.I)) =
          Complex.exp ((t * Real.log ((k1 : ℝ) / (k2 : ℝ)) : ℝ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk1_pos.ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hk2_pos.ne'),
          ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        rw [← Complex.ofReal_natCast k1, ← Complex.ofReal_natCast k2,
          ← Complex.ofReal_log hk1_pos.le, ← Complex.ofReal_log hk2_pos.le,
          Real.log_div hk1_pos.ne' hk2_pos.ne']
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [map_mul, map_mul]
      calc (Real.exp (-(t / T) ^ 2) : ℂ) *
            (c k1 * χ (k1 : ZMod Q) * (k1 : ℂ) ^ ((t : ℂ) * Complex.I) *
              (starRingEnd ℂ (c k2) * starRingEnd ℂ (χ (k2 : ZMod Q)) *
                starRingEnd ℂ ((k2 : ℂ) ^ ((t : ℂ) * Complex.I))))
          = (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))) *
              ((Real.exp (-(t / T) ^ 2) : ℂ) *
                ((k1 : ℂ) ^ ((t : ℂ) * Complex.I) *
                  starRingEnd ℂ ((k2 : ℂ) ^ ((t : ℂ) * Complex.I)))) := by ring
        _ = _ := by rw [hpow]
    have hint_pair : ∀ k1 ∈ I, ∀ k2 ∈ I,
        Integrable (fun t : ℝ =>
          (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))) *
            ((Real.exp (-(t / T) ^ 2) : ℂ) *
              Complex.exp ((t * Real.log ((k1 : ℝ) / (k2 : ℝ)) : ℝ) * Complex.I))) volume := by
      intro k1 _ k2 _
      refine Integrable.const_mul ?_ _
      refine hg_int.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_neg.comp ((continuous_id.div_const T).pow 2)))).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
              continuous_const))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hC :
        ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2 : ℝ) : ℂ) =
          ∑ k1 ∈ I, ∑ k2 ∈ I,
            (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))) *
              ((T * Real.sqrt Real.pi * Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) : ℝ) : ℂ) := by
      have hofR : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2 : ℝ) : ℂ) =
          ∫ t : ℝ, ((Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2 : ℝ) : ℂ) :=
        (integral_ofReal (f := fun t : ℝ => Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2)).symm
      rw [hofR]
      simp_rw [hnorm_sq]
      have hint_fin : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℂ),
          (∀ a ∈ s, Integrable (g a) volume) →
          Integrable (fun t => ∑ a ∈ s, g a t) volume ∧
          (∫ t : ℝ, ∑ a ∈ s, g a t) = ∑ a ∈ s, ∫ t : ℝ, g a t := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => exact ⟨by simpa using integrable_zero ℝ ℂ volume, by simp⟩
        | insert a s ha ih =>
          have hga := hg a (Finset.mem_insert_self a s)
          obtain ⟨hgs_int, hgs_eq⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
          simp_rw [Finset.sum_insert ha]
          exact ⟨hga.add hgs_int, by rw [integral_add hga hgs_int, hgs_eq]⟩
      rw [(hint_fin I _ fun k1 hk1 => (hint_fin I _ fun k2 hk2 => hint_pair k1 hk1 k2 hk2).1).2]
      refine Finset.sum_congr rfl fun k1 hk1 => ?_
      rw [(hint_fin I _ fun k2 hk2 => hint_pair k1 hk1 k2 hk2).2]
      refine Finset.sum_congr rfl fun k2 hk2 => ?_
      rw [MeasureTheory.integral_const_mul, gaussian_fourier_real T _ hT]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    simp_rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    have hre' : (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2) =
        ∑ k1 ∈ I, ∑ k2 ∈ I,
          (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))).re *
            (T * Real.sqrt Real.pi * Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) := by
      have h1 := congrArg Complex.re hC
      rw [Complex.ofReal_re, Complex.re_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      exact Complex.re_mul_ofReal _ _
    rw [hre', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => by ring
  have horth : ∀ k1 k2 : ℕ,
      (∑ χ : DirichletCharacter ℂ Q, χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q))) =
        if IsUnit (k1 : ZMod Q) ∧ (k2 : ZMod Q) = (k1 : ZMod Q) then (Q.totient : ℂ) else 0 := by
    intro k1 k2
    by_cases h1 : IsUnit (k1 : ZMod Q)
    · by_cases h2 : IsUnit (k2 : ZMod Q)
      · have hstar : ∀ χ : DirichletCharacter ℂ Q,
            starRingEnd ℂ (χ (k2 : ZMod Q)) = χ ((k2 : ZMod Q)⁻¹) := by
          intro χ
          obtain ⟨u2, hu2⟩ := h2
          have hnorm1 : ‖χ (k2 : ZMod Q)‖ = 1 := by
            rw [← hu2]
            exact Complex.norm_eq_one_of_pow_eq_one (by
              rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one])
              (Fintype.card_pos.ne')
          have hmul1 : χ (k2 : ZMod Q) * χ ((k2 : ZMod Q)⁻¹) = 1 := by
            rw [← map_mul, mul_comm, ← hu2, ZMod.inv_mul_of_unit (u2 : ZMod Q) u2.isUnit, map_one]
          have hinv : χ ((k2 : ZMod Q)⁻¹) = (χ (k2 : ZMod Q))⁻¹ :=
            eq_inv_of_mul_eq_one_right hmul1
          simp [hinv, Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm1]
        simp_rw [hstar]
        have hsum := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) h2 (k1 : ZMod Q)
        have hrew : (∑ χ : DirichletCharacter ℂ Q, χ (k1 : ZMod Q) * χ ((k2 : ZMod Q)⁻¹)) =
            ∑ χ : DirichletCharacter ℂ Q, χ ((k2 : ZMod Q)⁻¹) * χ (k1 : ZMod Q) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hrew, hsum]
        by_cases h : (k2 : ZMod Q) = (k1 : ZMod Q)
        · rw [if_pos h, if_pos ⟨h1, h⟩]
        · rw [if_neg h, if_neg (by tauto)]
      · have hne : ¬ (IsUnit (k1 : ZMod Q) ∧ (k2 : ZMod Q) = (k1 : ZMod Q)) := by
          rintro ⟨hu1, heq⟩; rw [← heq] at hu1; exact h2 hu1
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun χ _ => ?_
        rw [MulChar.map_nonunit χ h2, map_zero, mul_zero]
    · rw [if_neg (by tauto)]
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [MulChar.map_nonunit χ h1, zero_mul]
  have hsum_step :
      (∑ χ : DirichletCharacter ℂ Q, ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2) =
        T * Real.sqrt Real.pi * (Q.totient : ℝ) *
          ∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
            (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) *
              Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) := by
    simp_rw [hexpand, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k1 ∈ I,
        (∑ χ : DirichletCharacter ℂ Q, ∑ k2 ∈ I,
          (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))).re *
            Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) =
        (Q.totient : ℝ) * ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
          (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) *
            Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) := by
      intro k1 _
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [← Finset.sum_mul, ← Complex.re_sum, ← Finset.mul_sum, horth k1 k2]
      by_cases hu : IsUnit (k1 : ZMod Q)
      · by_cases heq : (k2 : ZMod Q) = (k1 : ZMod Q)
        · simp only [hu, heq, and_self, ↓reduceIte, Complex.mul_re, Complex.natCast_re,
            Complex.natCast_im, mul_zero, sub_zero]; ring
        · simp [hu, heq]
      · simp [hu]
    calc T * Real.sqrt Real.pi * ∑ k1 ∈ I, ∑ χ : DirichletCharacter ℂ Q, ∑ k2 ∈ I,
            (c k1 * starRingEnd ℂ (c k2) * (χ (k1 : ZMod Q) * starRingEnd ℂ (χ (k2 : ZMod Q)))).re *
              Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)
        = T * Real.sqrt Real.pi * ∑ k1 ∈ I, (Q.totient : ℝ) *
            ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
              (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) *
                Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) := by
            congr 1; exact Finset.sum_congr rfl hinner
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hmain_bound :
      (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
        (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) *
          Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) ≤
      (1 + 16 * (X : ℝ) / (T * (Q : ℝ))) * ∑ k ∈ I, ‖c k‖ ^ 2 := by
    have hre_le : ∀ k1 k2 : ℕ,
        (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) ≤
          (‖c k1‖ ^ 2 + ‖c k2‖ ^ 2) / 2 := by
      intro k1 k2
      split_ifs
      · have h1 : (c k1 * starRingEnd ℂ (c k2)).re ≤ ‖c k1‖ * ‖c k2‖ := by
          calc (c k1 * starRingEnd ℂ (c k2)).re
              ≤ ‖c k1 * starRingEnd ℂ (c k2)‖ := Complex.re_le_norm _
            _ = ‖c k1‖ * ‖c k2‖ := by rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖c k1‖ - ‖c k2‖)]
      · positivity
    have hsymm :
        (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
          ‖c k2‖ ^ 2 * Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) =
        (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
          ‖c k1‖ ^ 2 * Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k1 _ => ?_
      have heq_comm : ((k1 : ZMod Q) = (k2 : ZMod Q)) ↔ ((k2 : ZMod Q) = (k1 : ZMod Q)) := eq_comm
      have hlog_sq : (T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2 =
          (T * Real.log ((k2 : ℝ) / (k1 : ℝ)) / 2) ^ 2 := by
        have : Real.log ((k1 : ℝ) / (k2 : ℝ)) = -Real.log ((k2 : ℝ) / (k1 : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [this]; ring
      by_cases h : (k1 : ZMod Q) = (k2 : ZMod Q)
      · rw [if_pos h, if_pos h.symm, hlog_sq]
      · rw [if_neg h, if_neg (Ne.symm h)]
    have hsplit :
        (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
          (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) *
            Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) ≤
        ∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
          ‖c k1‖ ^ 2 * Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) := by
      have h1 :
          (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
            (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) *
              Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) ≤
          ∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
            ((‖c k1‖ ^ 2 + ‖c k2‖ ^ 2) / 2) *
              Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2) :=
        Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
          mul_le_mul_of_nonneg_right (hre_le k1 k2) (Real.exp_pos _).le
      have h2 :
          (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
            ((‖c k1‖ ^ 2 + ‖c k2‖ ^ 2) / 2) *
              Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) =
          (1 / 2 : ℝ) * (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
            ‖c k1‖ ^ 2 * Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) +
          (1 / 2 : ℝ) * (∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
            ‖c k2‖ ^ 2 * Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2, hsymm] at h1
      linarith
    refine hsplit.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k1 hk1 => ?_
    rw [← Finset.mul_sum, mul_comm (1 + 16 * (X : ℝ) / (T * (Q : ℝ)))]
    exact mul_le_mul_of_nonneg_left (gaussian_row_sum_bound Q X hQ1 hX T hT k1 hk1) (sq_nonneg _)
  calc (∑ χ : DirichletCharacter ℂ Q, ∫ t in Set.Icc (-T) T, ‖F χ t‖ ^ 2)
      ≤ ∑ χ : DirichletCharacter ℂ Q,
          Real.exp 1 * ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2 :=
        Finset.sum_le_sum fun χ _ => hstep1 χ
    _ = Real.exp 1 * (∑ χ : DirichletCharacter ℂ Q,
          ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖F χ t‖ ^ 2) := (Finset.mul_sum _ _ _).symm
    _ = Real.exp 1 * (T * Real.sqrt Real.pi * (Q.totient : ℝ) *
          ∑ k1 ∈ I, ∑ k2 ∈ I.filter (fun k2 : ℕ => (k2 : ZMod Q) = (k1 : ZMod Q)),
            (if IsUnit (k1 : ZMod Q) then (c k1 * starRingEnd ℂ (c k2)).re else 0) *
              Real.exp (-(T * Real.log ((k1 : ℝ) / (k2 : ℝ)) / 2) ^ 2)) := by
        rw [hsum_step]
    _ ≤ Real.exp 1 * (T * Real.sqrt Real.pi * (Q.totient : ℝ) *
          ((1 + 16 * (X : ℝ) / (T * (Q : ℝ))) * ∑ k ∈ I, ‖c k‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmain_bound (by positivity)) (Real.exp_pos 1).le
    _ = Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) *
          (T + 16 * (X : ℝ) / (Q : ℝ)) * ∑ k ∈ I, ‖c k‖ ^ 2 := by
        field_simp [hT.ne', hQpos.ne']
end GoldbachSubexp

namespace GoldbachSubexp
open Complex Real MeasureTheory
open scoped FourierTransform
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  dsimp [eC]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  dsimp [eC]; rw [← Complex.exp_add]; congr 1; push_cast; ring
noncomputable def logBump : ContDiffBump (3 / 2 : ℝ) :=
  { rIn := 5 / 2
    rOut := 7 / 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }
lemma logBump_eq_one {y : ℝ} (hlo : -1 ≤ y) (hhi : y ≤ 4) : logBump y = 1 := by
  apply logBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |y - 3 / 2| ≤ 5 / 2
  rw [abs_le]; constructor <;> linarith
lemma logBump_eq_zero {y : ℝ} (h : y ≤ -2 ∨ 5 ≤ y) : logBump y = 0 := by
  apply logBump.zero_of_le_dist
  rw [Real.dist_eq]
  change 7 / 2 ≤ |y - 3 / 2|
  rcases h with h1 | h2
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
private lemma hasDerivAt_comp_4
    {F : ℝ → ℂ} {g : ℝ → ℝ} {x : ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    iteratedDeriv 1 (fun t => F (g t)) x = deriv F (g x) * ((deriv g x : ℝ) : ℂ) ∧
    iteratedDeriv 2 (fun t => F (g t)) x =
      iteratedDeriv 2 F (g x) * (((deriv g x : ℝ) : ℂ) ^ 2) +
        deriv F (g x) * ((iteratedDeriv 2 g x : ℝ) : ℂ) ∧
    iteratedDeriv 3 (fun t => F (g t)) x =
      iteratedDeriv 3 F (g x) * (((deriv g x : ℝ) : ℂ) ^ 3) +
        3 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 2 g x : ℝ) : ℂ) +
        deriv F (g x) * ((iteratedDeriv 3 g x : ℝ) : ℂ) ∧
    iteratedDeriv 4 (fun t => F (g t)) x =
      iteratedDeriv 4 F (g x) * (((deriv g x : ℝ) : ℂ) ^ 4) +
        6 * iteratedDeriv 3 F (g x) * (((deriv g x : ℝ) : ℂ) ^ 2) * ((iteratedDeriv 2 g x : ℝ) : ℂ) +
        3 * iteratedDeriv 2 F (g x) * (((iteratedDeriv 2 g x : ℝ) : ℂ) ^ 2) +
        4 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 3 g x : ℝ) : ℂ) +
        deriv F (g x) * ((iteratedDeriv 4 g x : ℝ) : ℂ) := by
  have hF_d : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k F) := fun k =>
    (hF.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv k
      (by exact_mod_cast Nat.lt_succ_self k)
  have hg_d : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k g) := fun k =>
    (hg.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv k
      (by exact_mod_cast Nat.lt_succ_self k)
  have hcast_d : ∀ (f : ℝ → ℝ) (y : ℝ), DifferentiableAt ℝ f y →
      HasDerivAt (fun t => (f t : ℂ)) ((deriv f y : ℝ) : ℂ) y := fun f y hf =>
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hf.hasDerivAt
  have hcomp_d : ∀ (H : ℝ → ℂ) (y : ℝ), Differentiable ℝ H →
      HasDerivAt (fun t => H (g t)) (deriv H (g y) * ((deriv g y : ℝ) : ℂ)) y := by
    intro H y hH
    have hg0 : DifferentiableAt ℝ g y := by simpa [iteratedDeriv_zero] using hg_d 0 y
    have h1 := (hH (g y)).hasDerivAt.scomp y hg0.hasDerivAt
    exact h1.congr_deriv (by rw [Complex.real_smul, mul_comm])
  have h1_fun : iteratedDeriv 1 (fun t => F (g t)) = fun t => deriv F (g t) * ((deriv g t : ℝ) : ℂ) := by
    funext t
    rw [iteratedDeriv_one]
    exact (hcomp_d F t (by simpa [iteratedDeriv_zero] using hF_d 0)).deriv
  have h2_fun : iteratedDeriv 2 (fun t => F (g t)) = fun t =>
      iteratedDeriv 2 F (g t) * (((deriv g t : ℝ) : ℂ) ^ 2) +
        deriv F (g t) * ((iteratedDeriv 2 g t : ℝ) : ℂ) := by
    funext t
    rw [iteratedDeriv_succ, h1_fun]
    have hd1 := hcomp_d (deriv F) t (by simpa [iteratedDeriv_one] using hF_d 1)
    have hd2 := hcast_d (deriv g) t (by simpa [iteratedDeriv_one] using hg_d 1 t)
    have hmul := hd1.mul hd2
    have hmul' : HasDerivAt (fun s => deriv F (g s) * ((deriv g s : ℝ) : ℂ))
        (deriv (deriv F) (g t) * ((deriv g t : ℝ) : ℂ) * ((deriv g t : ℝ) : ℂ) +
          deriv F (g t) * ((deriv (deriv g) t : ℝ) : ℂ)) t := hmul
    rw [hmul'.deriv]
    simp only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero]
    ring
  have h3_fun : iteratedDeriv 3 (fun t => F (g t)) = fun t =>
      iteratedDeriv 3 F (g t) * (((deriv g t : ℝ) : ℂ) ^ 3) +
        3 * iteratedDeriv 2 F (g t) * ((deriv g t : ℝ) : ℂ) * ((iteratedDeriv 2 g t : ℝ) : ℂ) +
        deriv F (g t) * ((iteratedDeriv 3 g t : ℝ) : ℂ) := by
    funext t
    rw [iteratedDeriv_succ, h2_fun]
    have hdF2 := hcomp_d (iteratedDeriv 2 F) t (hF_d 2)
    have hdF1 := hcomp_d (deriv F) t (by simpa [iteratedDeriv_one] using hF_d 1)
    have hdg1 := hcast_d (deriv g) t (by simpa [iteratedDeriv_one] using hg_d 1 t)
    have hdg2 := hcast_d (iteratedDeriv 2 g) t (hg_d 2 t)
    have hterm1 := hdF2.mul (hdg1.pow 2)
    have hterm2 := hdF1.mul hdg2
    have hadd : HasDerivAt (fun s => iteratedDeriv 2 F (g s) * ((deriv g s : ℝ) : ℂ) ^ 2 +
        deriv F (g s) * ((iteratedDeriv 2 g s : ℝ) : ℂ)) _ t := hterm1.add hterm2
    rw [hadd.deriv]
    simp only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have h4_val : iteratedDeriv 4 (fun t => F (g t)) x =
      iteratedDeriv 4 F (g x) * (((deriv g x : ℝ) : ℂ) ^ 4) +
        6 * iteratedDeriv 3 F (g x) * (((deriv g x : ℝ) : ℂ) ^ 2) * ((iteratedDeriv 2 g x : ℝ) : ℂ) +
        3 * iteratedDeriv 2 F (g x) * (((iteratedDeriv 2 g x : ℝ) : ℂ) ^ 2) +
        4 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 3 g x : ℝ) : ℂ) +
        deriv F (g x) * ((iteratedDeriv 4 g x : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ, h3_fun]
    have hdF3 := hcomp_d (iteratedDeriv 3 F) x (hF_d 3)
    have hdF2 := hcomp_d (iteratedDeriv 2 F) x (hF_d 2)
    have hdF1 := hcomp_d (deriv F) x (by simpa [iteratedDeriv_one] using hF_d 1)
    have hdg1 := hcast_d (deriv g) x (by simpa [iteratedDeriv_one] using hg_d 1 x)
    have hdg2 := hcast_d (iteratedDeriv 2 g) x (hg_d 2 x)
    have hdg3 := hcast_d (iteratedDeriv 3 g) x (hg_d 3 x)
    have hterm1 := hdF3.mul (hdg1.pow 3)
    have hterm2 := (((hdF2.const_mul 3).mul hdg1).mul hdg2)
    have hterm3 := hdF1.mul hdg3
    have hadd : HasDerivAt (fun s => iteratedDeriv 3 F (g s) * ((deriv g s : ℝ) : ℂ) ^ 3 +
        3 * iteratedDeriv 2 F (g s) * ((deriv g s : ℝ) : ℂ) * ((iteratedDeriv 2 g s : ℝ) : ℂ) +
        deriv F (g s) * ((iteratedDeriv 3 g s : ℝ) : ℂ)) _ x := (hterm1.add hterm2).add hterm3
    rw [hadd.deriv]
    simp only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
    ring
  exact ⟨congrFun h1_fun x, congrFun h2_fun x, congrFun h3_fun x, h4_val⟩
private lemma norm_iteratedDeriv_4_comp_le
    {F : ℝ → ℂ} {g : ℝ → ℝ} {x MF Mg : ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hMF : 0 ≤ MF) (hMg : 1 ≤ Mg)
    (hbF : ∀ k ≤ 4, ‖iteratedDeriv k F (g x)‖ ≤ MF)
    (hbg : ∀ k, 1 ≤ k → k ≤ 4 → |iteratedDeriv k g x| ≤ Mg) :
    ‖iteratedDeriv 4 (fun t => F (g t)) x‖ ≤ 15 * MF * Mg ^ 4 := by
  have h4 := (hasDerivAt_comp_4 (x := x) hF hg).2.2.2
  rw [h4]
  have hf1 : ‖deriv F (g x)‖ ≤ MF := by simpa [iteratedDeriv_one] using hbF 1 (by omega)
  have hf2 : ‖iteratedDeriv 2 F (g x)‖ ≤ MF := hbF 2 (by omega)
  have hf3 : ‖iteratedDeriv 3 F (g x)‖ ≤ MF := hbF 3 (by omega)
  have hf4 : ‖iteratedDeriv 4 F (g x)‖ ≤ MF := hbF 4 (by omega)
  have hg1 : ‖((deriv g x : ℝ) : ℂ)‖ ≤ Mg := by
    rw [Complex.norm_real, Real.norm_eq_abs]; simpa [iteratedDeriv_one] using hbg 1 (by omega) (by omega)
  have hg2 : ‖((iteratedDeriv 2 g x : ℝ) : ℂ)‖ ≤ Mg := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hbg 2 (by omega) (by omega)
  have hg3 : ‖((iteratedDeriv 3 g x : ℝ) : ℂ)‖ ≤ Mg := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hbg 3 (by omega) (by omega)
  have hg4 : ‖((iteratedDeriv 4 g x : ℝ) : ℂ)‖ ≤ Mg := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hbg 4 (by omega) (by omega)
  have hMg_nn : 0 ≤ Mg := by linarith
  have hMg1 : Mg ≤ Mg ^ 4 := by
    calc Mg = Mg ^ 1 := (pow_one Mg).symm
      _ ≤ Mg ^ 4 := pow_le_pow_right₀ hMg (by omega)
  have hMg2 : Mg ^ 2 ≤ Mg ^ 4 := pow_le_pow_right₀ hMg (by omega)
  have hMg3 : Mg ^ 3 ≤ Mg ^ 4 := pow_le_pow_right₀ hMg (by omega)
  have t1 : ‖iteratedDeriv 4 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 4‖ ≤ MF * Mg ^ 4 := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul hf4 (pow_le_pow_left₀ (norm_nonneg _) hg1 4) (by positivity) hMF
  have t2 : ‖6 * iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 2 * ((iteratedDeriv 2 g x : ℝ) : ℂ)‖ ≤ 6 * MF * Mg ^ 4 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : ‖iteratedDeriv 3 F (g x)‖ * ‖((deriv g x : ℝ) : ℂ)‖ ^ 2 ≤ MF * Mg ^ 2 :=
      mul_le_mul hf3 (pow_le_pow_left₀ (norm_nonneg _) hg1 2) (by positivity) hMF
    have h2 : ‖iteratedDeriv 3 F (g x)‖ * ‖((deriv g x : ℝ) : ℂ)‖ ^ 2 * ‖((iteratedDeriv 2 g x : ℝ) : ℂ)‖ ≤ MF * Mg ^ 3 := by
      calc _ ≤ (MF * Mg ^ 2) * Mg := mul_le_mul h1 hg2 (norm_nonneg _) (by positivity)
        _ = MF * Mg ^ 3 := by ring
    nlinarith
  have t3 : ‖3 * iteratedDeriv 2 F (g x) * ((iteratedDeriv 2 g x : ℝ) : ℂ) ^ 2‖ ≤ 3 * MF * Mg ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : ‖iteratedDeriv 2 F (g x)‖ * ‖((iteratedDeriv 2 g x : ℝ) : ℂ)‖ ^ 2 ≤ MF * Mg ^ 2 :=
      mul_le_mul hf2 (pow_le_pow_left₀ (norm_nonneg _) hg2 2) (by positivity) hMF
    nlinarith
  have t4 : ‖4 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ ≤ 4 * MF * Mg ^ 4 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have h1 : ‖iteratedDeriv 2 F (g x)‖ * ‖((deriv g x : ℝ) : ℂ)‖ * ‖((iteratedDeriv 3 g x : ℝ) : ℂ)‖ ≤ MF * Mg ^ 2 := by
      calc _ ≤ (MF * Mg) * Mg := mul_le_mul (mul_le_mul hf2 hg1 (norm_nonneg _) hMF) hg3 (norm_nonneg _) (by positivity)
        _ = MF * Mg ^ 2 := by ring
    nlinarith
  have t5 : ‖deriv F (g x) * ((iteratedDeriv 4 g x : ℝ) : ℂ)‖ ≤ MF * Mg ^ 4 := by
    rw [norm_mul]
    have h1 : ‖deriv F (g x)‖ * ‖((iteratedDeriv 4 g x : ℝ) : ℂ)‖ ≤ MF * Mg :=
      mul_le_mul hf1 hg4 (norm_nonneg _) hMF
    nlinarith
  calc ‖_‖ ≤ ‖iteratedDeriv 4 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 4 +
              6 * iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 2 * ((iteratedDeriv 2 g x : ℝ) : ℂ) +
              3 * iteratedDeriv 2 F (g x) * ((iteratedDeriv 2 g x : ℝ) : ℂ) ^ 2 +
              4 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ +
            ‖deriv F (g x) * ((iteratedDeriv 4 g x : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖iteratedDeriv 4 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 4 +
          6 * iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 2 * ((iteratedDeriv 2 g x : ℝ) : ℂ) +
          3 * iteratedDeriv 2 F (g x) * ((iteratedDeriv 2 g x : ℝ) : ℂ) ^ 2‖ +
        ‖4 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ +
        ‖deriv F (g x) * ((iteratedDeriv 4 g x : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖iteratedDeriv 4 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 4 +
          6 * iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 2 * ((iteratedDeriv 2 g x : ℝ) : ℂ)‖ +
        ‖3 * iteratedDeriv 2 F (g x) * ((iteratedDeriv 2 g x : ℝ) : ℂ) ^ 2‖ +
        ‖4 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ +
        ‖deriv F (g x) * ((iteratedDeriv 4 g x : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖iteratedDeriv 4 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 4‖ +
        ‖6 * iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 2 * ((iteratedDeriv 2 g x : ℝ) : ℂ)‖ +
        ‖3 * iteratedDeriv 2 F (g x) * ((iteratedDeriv 2 g x : ℝ) : ℂ) ^ 2‖ +
        ‖4 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ +
        ‖deriv F (g x) * ((iteratedDeriv 4 g x : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 15 * MF * Mg ^ 4 := by linarith
private lemma norm_iteratedDeriv_mul_le_4
    {f g : ℝ → ℂ} {x Mf Mg : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hbf : ∀ j ≤ 4, ‖iteratedDeriv j f x‖ ≤ Mf)
    (hbg : ∀ j ≤ 4, ‖iteratedDeriv j g x‖ ≤ Mg)
    {k : ℕ} (hk : k ≤ 4) :
    ‖iteratedDeriv k (fun t => f t * g t) x‖ ≤ 16 * Mf * Mg := by
  have hleib : iteratedDeriv k (fun t => f t * g t) x =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x := by
    change iteratedDeriv k (f * g) x = _
    simpa [mul_assoc] using iteratedDeriv_mul (x := x) (n := k)
      (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
  rw [hleib]
  have hsum : ‖∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Mf * Mg) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 : ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (k - i) g x‖ ≤ Mf * Mg :=
      mul_le_mul (hbf i (by omega)) (hbg (k - i) (by omega)) (norm_nonneg _) hMf
    calc (k.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (k - i) g x‖
        = (k.choose i : ℝ) * (‖iteratedDeriv i f x‖ * ‖iteratedDeriv (k - i) g x‖) := by ring
      _ ≤ (k.choose i : ℝ) * (Mf * Mg) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hpow : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
    have h := Nat.sum_range_choose k
    exact_mod_cast h
  have h2k : (2 : ℝ) ^ k ≤ 16 := by
    calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
      _ = 16 := by norm_num
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Mf * Mg) := hsum
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (Mf * Mg) := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ k * (Mf * Mg) := by rw [hpow]
    _ ≤ 16 * (Mf * Mg) := mul_le_mul_of_nonneg_right h2k (mul_nonneg hMf hMg)
    _ = 16 * Mf * Mg := by ring
noncomputable def H2D (ψ : ℝ → ℝ) (r_xh ω y z : ℝ) : ℂ :=
  (logBump y : ℂ) * (logBump (y + z / r_xh) : ℂ) *
    (ψ (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1))) : ℂ) *
    eC (-ω * (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1))))
lemma H2D_eq_zero_of_y (ψ : ℝ → ℝ) (r_xh ω y z : ℝ) (hy : y ≤ -2 ∨ 5 ≤ y) :
    H2D ψ r_xh ω y z = 0 := by
  dsimp [H2D]; rw [logBump_eq_zero hy]; simp
lemma H2D_eq_zero_of_z {ψ : ℝ → ℝ} (hψ : ∀ x, 5 ≤ |x| → ψ x = 0)
    {r_xh : ℝ} (hr : 1 ≤ r_xh) (ω y z : ℝ) (hz : z ≤ -400 ∨ 400 ≤ z) :
    H2D ψ r_xh ω y z = 0 := by
  by_cases hy : y ≤ -2 ∨ 5 ≤ y
  · exact H2D_eq_zero_of_y ψ r_xh ω y z hy
  push Not at hy
  have hr0 : 0 < r_xh := by linarith
  have hey : (1 / 8 : ℝ) ≤ Real.exp y := by
    have h1 : Real.exp (-2 : ℝ) ≤ Real.exp y := Real.exp_le_exp.mpr hy.1.le
    have h2 : (1 / 8 : ℝ) ≤ Real.exp (-2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (Real.exp_pos 2) ?_
      have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [he2]; nlinarith [Real.exp_pos 1]
    exact h2.trans h1
  rcases hz with hzlo | hzhi
  · by_cases hshift : y + z / r_xh ≤ -2
    · dsimp [H2D]; rw [logBump_eq_zero (Or.inl hshift)]; simp
    push Not at hshift
    have hu_lo : -7 < z / r_xh := by linarith
    have hu_neg : z / r_xh < 0 := div_neg_of_neg_of_pos (by linarith) hr0
    have hexp_le : Real.exp (z / r_xh) ≤ 1 + (z / r_xh) / 8 := by
      have hconv : Real.exp (z / r_xh) ≤
          (1 + (z / r_xh) / 7) * Real.exp 0 + (-(z / r_xh) / 7) * Real.exp (-7) := by
        let t : ℝ := -(z / r_xh) / 7
        have ht0 : 0 ≤ t := by dsimp [t]; linarith
        have ht1 : t ≤ 1 := by dsimp [t]; linarith
        have h1mt : 1 - t = 1 + (z / r_xh) / 7 := by dsimp [t]; ring
        have hcomb : (1 - t) * (0 : ℝ) + t * (-7 : ℝ) = z / r_xh := by dsimp [t]; ring
        have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-7 : ℝ))
          (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
        have hcvx' : Real.exp ((1 - t) * (0 : ℝ) + t * (-7 : ℝ)) ≤
            (1 - t) * Real.exp 0 + t * Real.exp (-7) := by
          simpa [smul_eq_mul] using hcvx
        rwa [hcomb, h1mt] at hcvx'
      have he7 : Real.exp (-7 : ℝ) ≤ 1 / 8 := by
        rw [Real.exp_neg]
        refine (inv_le_comm₀ (by norm_num : (0 : ℝ) < 1 / 8) (Real.exp_pos 7)).mp ?_
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h7]
        have : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
        norm_num at this; linarith
      rw [Real.exp_zero, mul_one] at hconv
      have hnonneg : 0 ≤ -(z / r_xh) / 7 := by linarith
      have hmul := mul_le_mul_of_nonneg_left he7 hnonneg
      linarith
    have hdiff : r_xh * (Real.exp (z / r_xh) - 1) ≤ z / 8 := by
      have h1 : Real.exp (z / r_xh) - 1 ≤ (z / r_xh) / 8 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
      have h3 : r_xh * ((z / r_xh) / 8) = z / 8 := by field_simp [hr0.ne']
      linarith
    have hval : Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1)) ≤ -5 := by
      have h1 : r_xh * (Real.exp (z / r_xh) - 1) ≤ -50 := by linarith
      nlinarith
    have habs : 5 ≤ |Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1))| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    dsimp [H2D]; rw [hψ _ habs]; simp
  · have hdiff : z ≤ r_xh * (Real.exp (z / r_xh) - 1) := by
      have h1 : z / r_xh ≤ Real.exp (z / r_xh) - 1 := by linarith [Real.add_one_le_exp (z / r_xh)]
      have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
      rwa [mul_div_cancel₀ _ hr0.ne'] at h2
    have hval : 5 ≤ Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1)) := by nlinarith
    have habs : 5 ≤ |Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1))| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    dsimp [H2D]; rw [hψ _ habs]; simp
lemma H2D_eval_at_log {ψ : ℝ → ℝ} {r_xh ω Y X u1 u2 : ℝ}
    (hr : 1 ≤ r_xh) (hY : 0 < Y) (hX : 0 < X)
    (hu1_lo : Y * X ≤ u1) (hu1_hi : u1 ≤ 16 * (Y * X))
    (hu2_lo : Y * X ≤ u2) (hu2_hi : u2 ≤ 16 * (Y * X)) :
    let y1 := Real.log (u1 / (Y * X))
    let y2 := Real.log (u2 / (Y * X))
    H2D ψ r_xh ω y2 (r_xh * (y1 - y2)) =
      (ψ ((u1 - u2) / (Y * X / r_xh)) : ℂ) * eC (-ω * ((u1 - u2) / (Y * X / r_xh))) := by
  intro y1 y2
  have hYX : 0 < Y * X := mul_pos hY hX
  have hr0 : 0 < r_xh := by linarith
  have hlog16 : Real.log 16 ≤ 4 := by
    have h1 : (16 : ℝ) ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he4]
      have : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
      norm_num at this; linarith
    rw [← Real.log_exp 4]; exact Real.log_le_log (by norm_num) h1
  have hy1_lo : 0 ≤ y1 := Real.log_nonneg ((one_le_div hYX).mpr hu1_lo)
  have hy1_hi : y1 ≤ 4 :=
    (Real.log_le_log (div_pos (hYX.trans_le hu1_lo) hYX) ((div_le_iff₀ hYX).mpr hu1_hi)).trans hlog16
  have hy2_lo : 0 ≤ y2 := Real.log_nonneg ((one_le_div hYX).mpr hu2_lo)
  have hy2_hi : y2 ≤ 4 :=
    (Real.log_le_log (div_pos (hYX.trans_le hu2_lo) hYX) ((div_le_iff₀ hYX).mpr hu2_hi)).trans hlog16
  have hdiv : r_xh * (y1 - y2) / r_xh = y1 - y2 := mul_div_cancel_left₀ _ hr0.ne'
  have hadd : y2 + r_xh * (y1 - y2) / r_xh = y1 := by rw [hdiv]; ring
  have harg : Real.exp y2 * (r_xh * (Real.exp (r_xh * (y1 - y2) / r_xh) - 1)) =
      (u1 - u2) / (Y * X / r_xh) := by
    rw [hdiv]
    calc Real.exp y2 * (r_xh * (Real.exp (y1 - y2) - 1))
        = r_xh * (Real.exp (y2 + (y1 - y2)) - Real.exp y2) := by rw [Real.exp_add]; ring
      _ = r_xh * (Real.exp y1 - Real.exp y2) := by congr 2; ring
      _ = r_xh * (u1 / (Y * X) - u2 / (Y * X)) := by
          rw [Real.exp_log (div_pos (hYX.trans_le hu1_lo) hYX),
            Real.exp_log (div_pos (hYX.trans_le hu2_lo) hYX)]
      _ = (u1 - u2) / (Y * X / r_xh) := by field_simp [hYX.ne', hr0.ne']
  dsimp [H2D]
  rw [hadd, logBump_eq_one (by linarith) hy2_hi, logBump_eq_one (by linarith) hy1_hi, harg]
  simp only [Complex.ofReal_one, one_mul]
noncomputable def H2D_hat (ψ : ℝ → ℝ) (r_xh ω ξ η : ℝ) : ℂ :=
  ∫ y : ℝ, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)
noncomputable def G2D_hat (ψ : ℝ → ℝ) (r_xh ω t u : ℝ) : ℂ :=
  (((2 * Real.pi) ^ 2 * r_xh : ℝ) : ℂ)⁻¹ *
    H2D_hat ψ r_xh ω (t / (2 * Real.pi * r_xh)) (u / (2 * Real.pi))
private lemma iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hfun : iteratedDeriv k (fun t : ℝ => (f t : ℂ)) = fun t => ((iteratedDeriv k f t : ℝ) : ℂ) :=
      funext ih
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    have hd : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      ((hf.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv k
        (by exact_mod_cast Nat.lt_succ_self k)) x
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
private lemma fourier_eq_eC (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ v : ℝ, eC (-ξ * v) * f v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  dsimp [eC]; congr 2; push_cast; ring
private lemma fourierInv_eq_eC (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ ξ : ℝ, eC (ξ * x) * f ξ := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_eq_eC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  exact congrArg (· * f ξ) (congrArg eC (by ring))
private lemma H2D_continuous_uncurry {ψ : ℝ → ℝ} (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (r_xh ω : ℝ) :
    Continuous (fun p : ℝ × ℝ => H2D ψ r_xh ω p.1 p.2) := by
  dsimp [H2D, eC]
  have h1 : Continuous (fun p : ℝ × ℝ => (logBump p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (logBump.continuous.comp continuous_fst)
  have h2 : Continuous (fun p : ℝ × ℝ => (logBump (p.1 + p.2 / r_xh) : ℂ)) :=
    Complex.continuous_ofReal.comp (logBump.continuous.comp (continuous_fst.add (continuous_snd.div_const r_xh)))
  have harg : Continuous (fun p : ℝ × ℝ => Real.exp p.1 * (r_xh * (Real.exp (p.2 / r_xh) - 1))) :=
    (Real.continuous_exp.comp continuous_fst).mul
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_snd.div_const r_xh)).sub continuous_const))
  have h3 : Continuous (fun p : ℝ × ℝ => (ψ (Real.exp p.1 * (r_xh * (Real.exp (p.2 / r_xh) - 1))) : ℂ)) :=
    Complex.continuous_ofReal.comp (hψ_sm.continuous.comp harg)
  have h4 : Continuous (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I *
      ((-ω * (Real.exp p.1 * (r_xh * (Real.exp (p.2 / r_xh) - 1))) : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul harg)))
  exact ((h1.mul h2).mul h3).mul h4
private lemma exists_deriv_bound_4 {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {R : ℝ} (hsupp : ∀ x, R ≤ |x| → f x = 0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k ≤ 4, ∀ x : ℝ, |iteratedDeriv k f x| ≤ M := by
  have hbd : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x : ℝ, |iteratedDeriv k f x| ≤ Mk := by
    intro k
    have hcont : Continuous (fun x => |iteratedDeriv k f x|) :=
      ((hf.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_iteratedDeriv k
        (by exact_mod_cast Nat.le_succ k)).abs
    have hK : IsCompact (Set.Icc (-(max R 1 + 1)) (max R 1 + 1)) := isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (-(max R 1 + 1)) (max R 1 + 1)
    · have h1 := hM x hx
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hzero : iteratedDeriv k f x = 0 := by
        have hloc : f =ᶠ[nhds x] (0 : ℝ → ℝ) := by
          have hfar : max R 1 + 1 < |x| := by
            by_contra hle; push Not at hle
            exact hx (abs_le.mp hle)
          have hball : Metric.ball x (1 / 2) ⊆ {y : ℝ | R ≤ |y|} := by
            intro y hy
            rw [Metric.mem_ball, Real.dist_eq] at hy
            have h1 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
            have h2 : |x - y| = |y - x| := abs_sub_comm x y
            have hR : R ≤ max R 1 := le_max_left _ _
            change R ≤ |y|
            linarith
          exact Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num)) fun y hy =>
            hsupp y (hball hy)
        rw [hloc.iteratedDeriv_eq]
        simp
      rw [hzero, abs_zero]
      exact le_max_right _ _
  choose Mk hMk_nn hMk using hbd
  refine ⟨max 1 (max (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) (Mk 4))))), le_max_left _ _, fun k hk x => ?_⟩
  interval_cases k
  · exact (hMk 0 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hMk 1 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hMk 2 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hMk 3 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  · exact (hMk 4 x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
private lemma exists_g_omega_deriv_bound {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ω : ℝ, ∀ k ≤ 4, ∀ v : ℝ,
      ‖iteratedDeriv k (fun t : ℝ => (ψ t : ℂ) * eC (-ω * t)) v‖ ≤ C * (1 + |ω|) ^ 4 := by
  obtain ⟨Mψ, hMψ1, hMψ⟩ := exists_deriv_bound_4 hψ_sm hψ_supp
  refine ⟨16 * Mψ * (2 * Real.pi) ^ 4, by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 := one_le_pow₀ hpi
    nlinarith, ?_⟩
  intro ω k hk v
  let f1 : ℝ → ℂ := fun t => (ψ t : ℂ)
  let f2 : ℝ → ℂ := fun t => eC (-ω * t)
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) f1 := Complex.ofRealCLM.contDiff.comp hψ_sm
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) f2 := by
    have heq : f2 = fun t : ℝ => Complex.exp (((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
      funext t; dsimp [f2, eC]; congr 1; push_cast; ring
    rw [heq]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hbf1 : ∀ j ≤ 4, ‖iteratedDeriv j f1 v‖ ≤ Mψ := by
    intro j hj
    rw [iteratedDeriv_ofReal hψ_sm j v, Complex.norm_real, Real.norm_eq_abs]
    exact hMψ j hj v
  have hbf2 : ∀ j ≤ 4, ‖iteratedDeriv j f2 v‖ ≤ (2 * Real.pi) ^ 4 * (1 + |ω|) ^ 4 := by
    intro j hj
    let c : ℂ := ((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I
    have heq : f2 = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      funext t; dsimp [f2, eC, c]; congr 1; push_cast; ring
    have hderiv_j : ∀ n : ℕ, iteratedDeriv n (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
        fun t : ℝ => c ^ n * Complex.exp (c * (t : ℂ)) := by
      intro n
      induction n with
      | zero => simp [iteratedDeriv_zero]
      | succ n ih =>
        funext t
        rw [iteratedDeriv_succ, ih]
        have hd : HasDerivAt (fun s : ℝ => c ^ n * Complex.exp (c * (s : ℂ)))
            (c ^ n * (Complex.exp (c * (t : ℂ)) * (c * 1))) t := by
          refine HasDerivAt.const_mul (c ^ n) ?_
          have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) (c * 1) t :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul c
          exact hlin.cexp
        rw [hd.deriv]; ring
    rw [heq, hderiv_j j, norm_mul, norm_pow]
    have hnorm_e : ‖Complex.exp (c * (v : ℂ))‖ = 1 := by
      have : c * (v : ℂ) = ((-(2 * Real.pi * ω * v) : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_c : ‖c‖ = 2 * Real.pi * |ω| := by
      dsimp [c]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [hnorm_e, mul_one, hnorm_c]
    have h1 : 2 * Real.pi * |ω| ≤ 2 * Real.pi * (1 + |ω|) := by
      have hpi : 0 < 2 * Real.pi := by positivity
      nlinarith
    have h2 : (1 : ℝ) ≤ 2 * Real.pi * (1 + |ω|) := by
      have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [abs_nonneg ω]
    calc (2 * Real.pi * |ω|) ^ j ≤ (2 * Real.pi * (1 + |ω|)) ^ j :=
          pow_le_pow_left₀ (by positivity) h1 j
      _ ≤ (2 * Real.pi * (1 + |ω|)) ^ 4 := pow_le_pow_right₀ h2 hj
      _ = (2 * Real.pi) ^ 4 * (1 + |ω|) ^ 4 := mul_pow _ _ 4
  have hmul := norm_iteratedDeriv_mul_le_4 hf1 hf2 (by linarith) (by positivity) hbf1 hbf2 hk
  calc ‖iteratedDeriv k (fun t : ℝ => (ψ t : ℂ) * eC (-ω * t)) v‖
      ≤ 16 * Mψ * ((2 * Real.pi) ^ 4 * (1 + |ω|) ^ 4) := hmul
    _ = 16 * Mψ * (2 * Real.pi) ^ 4 * (1 + |ω|) ^ 4 := by ring
private lemma norm_iteratedDeriv_le_4_comp
    {F : ℝ → ℂ} {g : ℝ → ℝ} {x MF Mg : ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hMF : 0 ≤ MF) (hMg : 1 ≤ Mg)
    (hbF : ∀ k ≤ 4, ‖iteratedDeriv k F (g x)‖ ≤ MF)
    (hbg : ∀ k, 1 ≤ k → k ≤ 4 → |iteratedDeriv k g x| ≤ Mg)
    {j : ℕ} (hj : j ≤ 4) :
    ‖iteratedDeriv j (fun t => F (g t)) x‖ ≤ 15 * MF * Mg ^ 4 := by
  have hcomp := hasDerivAt_comp_4 (x := x) hF hg
  have hMg_nn : 0 ≤ Mg := by linarith
  have hMg0 : 1 ≤ Mg ^ 4 := one_le_pow₀ hMg
  have hMg1 : Mg ≤ Mg ^ 4 := by
    calc Mg = Mg ^ 1 := (pow_one Mg).symm
      _ ≤ Mg ^ 4 := pow_le_pow_right₀ hMg (by omega)
  have hMg2 : Mg ^ 2 ≤ Mg ^ 4 := pow_le_pow_right₀ hMg (by omega)
  have hMg3 : Mg ^ 3 ≤ Mg ^ 4 := pow_le_pow_right₀ hMg (by omega)
  have hf1 : ‖deriv F (g x)‖ ≤ MF := by simpa [iteratedDeriv_one] using hbF 1 (by omega)
  have hf2 : ‖iteratedDeriv 2 F (g x)‖ ≤ MF := hbF 2 (by omega)
  have hf3 : ‖iteratedDeriv 3 F (g x)‖ ≤ MF := hbF 3 (by omega)
  have hg1 : ‖((deriv g x : ℝ) : ℂ)‖ ≤ Mg := by
    rw [Complex.norm_real, Real.norm_eq_abs]; simpa [iteratedDeriv_one] using hbg 1 (by omega) (by omega)
  have hg2 : ‖((iteratedDeriv 2 g x : ℝ) : ℂ)‖ ≤ Mg := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hbg 2 (by omega) (by omega)
  have hg3 : ‖((iteratedDeriv 3 g x : ℝ) : ℂ)‖ ≤ Mg := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hbg 3 (by omega) (by omega)
  interval_cases j
  · have hf0 : ‖F (g x)‖ ≤ MF := by simpa [iteratedDeriv_zero] using hbF 0 (by omega)
    rw [iteratedDeriv_zero]
    have h1 : MF ≤ MF * Mg ^ 4 := by nlinarith
    nlinarith
  · rw [hcomp.1, norm_mul]
    have h1 := mul_le_mul hf1 hg1 (norm_nonneg _) hMF
    nlinarith
  · rw [hcomp.2.1]
    have t1 : ‖iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 2‖ ≤ MF * Mg ^ 4 := by
      rw [norm_mul, norm_pow]
      have := mul_le_mul hf2 (pow_le_pow_left₀ (norm_nonneg _) hg1 2) (by positivity) hMF
      nlinarith
    have t2 : ‖deriv F (g x) * ((iteratedDeriv 2 g x : ℝ) : ℂ)‖ ≤ MF * Mg ^ 4 := by
      rw [norm_mul]
      have := mul_le_mul hf1 hg2 (norm_nonneg _) hMF
      nlinarith
    exact (norm_add_le _ _).trans (by nlinarith)
  · rw [hcomp.2.2.1]
    have t1 : ‖iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 3‖ ≤ MF * Mg ^ 4 := by
      rw [norm_mul, norm_pow]
      have := mul_le_mul hf3 (pow_le_pow_left₀ (norm_nonneg _) hg1 3) (by positivity) hMF
      nlinarith
    have t2 : ‖3 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 2 g x : ℝ) : ℂ)‖ ≤ 3 * MF * Mg ^ 4 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      have h1 := mul_le_mul (mul_le_mul hf2 hg1 (norm_nonneg _) hMF) hg2 (norm_nonneg _) (by positivity)
      nlinarith
    have t3 : ‖deriv F (g x) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ ≤ MF * Mg ^ 4 := by
      rw [norm_mul]
      have := mul_le_mul hf1 hg3 (norm_nonneg _) hMF
      nlinarith
    calc ‖_‖ ≤ ‖iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 3 +
            3 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 2 g x : ℝ) : ℂ)‖ +
            ‖deriv F (g x) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖iteratedDeriv 3 F (g x) * ((deriv g x : ℝ) : ℂ) ^ 3‖ +
          ‖3 * iteratedDeriv 2 F (g x) * ((deriv g x : ℝ) : ℂ) * ((iteratedDeriv 2 g x : ℝ) : ℂ)‖ +
          ‖deriv F (g x) * ((iteratedDeriv 3 g x : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 15 * MF * Mg ^ 4 := by nlinarith [mul_nonneg hMF (pow_nonneg hMg_nn 4)]
  · exact norm_iteratedDeriv_4_comp_le hF hg hMF hMg hbF hbg
private lemma H2D_deriv_bounds {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω y z : ℝ),
      ‖H2D ψ r_xh ω y z‖ ≤ C ∧
      ‖iteratedDeriv 4 (fun z' : ℝ => H2D ψ r_xh ω y z') z‖ ≤ C * (1 + |ω|) ^ 4 ∧
      ‖iteratedDeriv 4 (fun y' : ℝ => H2D ψ r_xh ω y' z) y‖ ≤ C * (1 + |ω|) ^ 4 := by
  obtain ⟨Cg, hCg1, hCg⟩ := exists_g_omega_deriv_bound hψ_sm hψ_supp
  obtain ⟨Mb, hMb1, hMb⟩ := exists_deriv_bound_4 (logBump.contDiff) (R := 5)
    (fun x hx => logBump_eq_zero (by
      rcases le_abs.mp hx with h | h
      · exact Or.inr h
      · exact Or.inl (by linarith)))
  let M_inner : ℝ := Real.exp 6 * (400 * Real.exp 402)
  have hM_inner_ge1 : 1 ≤ M_inner := by
    have h1 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ Real.exp 402 := Real.one_le_exp (by norm_num)
    dsimp [M_inner]; nlinarith
  let Ctot : ℝ := 4096 * Mb ^ 2 * Cg * M_inner ^ 4
  have hCtot1 : 1 ≤ Ctot := by
    have h1 : 1 ≤ Mb ^ 2 := one_le_pow₀ hMb1
    have h2 : 1 ≤ M_inner ^ 4 := one_le_pow₀ hM_inner_ge1
    have h3 : 1 ≤ Mb ^ 2 * Cg := by nlinarith
    dsimp [Ctot]; nlinarith
  refine ⟨Ctot, hCtot1, ?_⟩
  intro r_xh hr ω y z
  have hr0 : 0 < r_xh := by linarith
  have h0 : ‖H2D ψ r_xh ω y z‖ ≤ Ctot := by
    dsimp [H2D]
    rw [norm_mul, norm_mul, norm_mul, norm_eC, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hb1 : |logBump y| ≤ Mb := by simpa [iteratedDeriv_zero] using hMb 0 (by omega) y
    have hb2 : |logBump (y + z / r_xh)| ≤ Mb := by simpa [iteratedDeriv_zero] using hMb 0 (by omega) (y + z / r_xh)
    have hψ0 : |ψ (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1)))| ≤ Cg := by
      have h := hCg 0 0 (by omega) (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1)))
      simp only [iteratedDeriv_zero, neg_zero, zero_mul, eC, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_zero, add_zero, one_pow] at h
      exact h
    have h1 : |logBump y| * |logBump (y + z / r_xh)| * |ψ (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1)))| ≤
        Mb ^ 2 * Cg := by
      calc _ ≤ Mb * Mb * Cg := mul_le_mul (mul_le_mul hb1 hb2 (abs_nonneg _) (by linarith))
              hψ0 (abs_nonneg _) (by positivity)
        _ = Mb ^ 2 * Cg := by ring
    have hM4 : 1 ≤ M_inner ^ 4 := one_le_pow₀ hM_inner_ge1
    dsimp [Ctot]
    nlinarith [sq_nonneg Mb, hCg1]
  let g_ω : ℝ → ℂ := fun v => (ψ v : ℂ) * eC (-ω * v)
  have hg_ω_sm : ContDiff ℝ (⊤ : ℕ∞) g_ω := by
    refine (Complex.ofRealCLM.contDiff.comp hψ_sm).mul ?_
    have heq : (fun v : ℝ => eC (-ω * v)) = fun v : ℝ => Complex.exp (((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I * (v : ℂ)) := by
      funext v; dsimp [eC]; congr 1; push_cast; ring
    rw [heq]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hz_bound : ‖iteratedDeriv 4 (fun z' : ℝ => H2D ψ r_xh ω y z') z‖ ≤ Ctot * (1 + |ω|) ^ 4 := by
    by_cases hsupp : y ≤ -2 ∨ 5 ≤ y ∨ z ≤ -401 ∨ 401 ≤ z
    · have hloc : (fun z' : ℝ => H2D ψ r_xh ω y z') =ᶠ[nhds z] (0 : ℝ → ℂ) := by
        rcases hsupp with hy | hy | hzlo | hzhi
        · exact Filter.Eventually.of_forall fun z' => H2D_eq_zero_of_y ψ r_xh ω y z' (Or.inl hy)
        · exact Filter.Eventually.of_forall fun z' => H2D_eq_zero_of_y ψ r_xh ω y z' (Or.inr hy)
        · refine Filter.eventually_of_mem (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)) fun z' hz' => ?_
          rw [Metric.mem_ball, Real.dist_eq] at hz'
          exact H2D_eq_zero_of_z hψ_supp hr ω y z' (Or.inl (by linarith [(abs_le.mp hz'.le).2]))
        · refine Filter.eventually_of_mem (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)) fun z' hz' => ?_
          rw [Metric.mem_ball, Real.dist_eq] at hz'
          exact H2D_eq_zero_of_z hψ_supp hr ω y z' (Or.inr (by linarith [(abs_le.mp hz'.le).1]))
      rw [hloc.iteratedDeriv_eq]
      simp only [iteratedDeriv_const_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (by linarith) (by positivity)
    push Not at hsupp
    obtain ⟨hy1, hy2, hz1, hz2⟩ := hsupp
    let f1 : ℝ → ℂ := fun z' => (logBump y : ℂ) * (logBump (y + z' / r_xh) : ℂ)
    let argz : ℝ → ℝ := fun z' => Real.exp y * (r_xh * (Real.exp (z' / r_xh) - 1))
    let f2 : ℝ → ℂ := fun z' => g_ω (argz z')
    have hHeq : (fun z' : ℝ => H2D ψ r_xh ω y z') = fun z' => f1 z' * f2 z' := by
      funext z'; dsimp [H2D, f1, f2, g_ω, argz]; ring
    have hf1_sm : ContDiff ℝ (⊤ : ℕ∞) f1 :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (logBump.contDiff.comp
        (contDiff_const.add (contDiff_id.div_const r_xh))))
    have hargz_sm : ContDiff ℝ (⊤ : ℕ∞) argz :=
      contDiff_const.mul (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_id.div_const r_xh)).sub contDiff_const))
    have hf2_sm : ContDiff ℝ (⊤ : ℕ∞) f2 := hg_ω_sm.comp hargz_sm
    have hbf1 : ∀ j ≤ 4, ‖iteratedDeriv j f1 z‖ ≤ Mb ^ 2 := by
      intro j hj
      have hconst : iteratedDeriv j f1 z = (logBump y : ℂ) *
          iteratedDeriv j (fun z' : ℝ => (logBump (y + z' / r_xh) : ℂ)) z := by
        simpa [f1] using iteratedDeriv_const_mul (n := j) (c := (logBump y : ℂ))
          (f := fun z' : ℝ => (logBump (y + z' / r_xh) : ℂ))
          ((Complex.ofRealCLM.contDiff.comp (logBump.contDiff.comp
            (contDiff_const.add (contDiff_id.div_const r_xh)))).contDiffAt.of_le (by simp))
      have hcomp_lin : ∀ k : ℕ, iteratedDeriv k (fun z' : ℝ => logBump (y + z' / r_xh)) =
          fun z' : ℝ => r_xh⁻¹ ^ k * iteratedDeriv k logBump (y + z' / r_xh) := by
        intro k
        induction k with
        | zero => simp [iteratedDeriv_zero]
        | succ k ih =>
          funext z'
          rw [iteratedDeriv_succ, ih]
          have hd : HasDerivAt (fun s : ℝ => r_xh⁻¹ ^ k * iteratedDeriv k logBump (y + s / r_xh))
              (r_xh⁻¹ ^ k * (deriv (iteratedDeriv k logBump) (y + z' / r_xh) * (1 / r_xh))) z' := by
            refine HasDerivAt.const_mul _ ?_
            have hlin : HasDerivAt (fun s : ℝ => y + s / r_xh) (1 / r_xh) z' :=
              HasDerivAt.const_add y ((hasDerivAt_id z').div_const r_xh)
            have hdb : DifferentiableAt ℝ (iteratedDeriv k logBump) (y + z' / r_xh) :=
              ((logBump.contDiff.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv k
                (by exact_mod_cast Nat.lt_succ_self k)) _
            exact hdb.hasDerivAt.comp z' hlin
          rw [hd.deriv, iteratedDeriv_succ, pow_succ]
          field_simp [hr0.ne']
      have hcast : iteratedDeriv j (fun z' : ℝ => (logBump (y + z' / r_xh) : ℂ)) z =
          ((iteratedDeriv j (fun z' : ℝ => logBump (y + z' / r_xh)) z : ℝ) : ℂ) :=
        iteratedDeriv_ofReal (logBump.contDiff.comp (contDiff_const.add (contDiff_id.div_const r_xh))) j z
      rw [hconst, hcast, hcomp_lin j, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hr0)]
      have hinv_le : (r_xh⁻¹) ^ j ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hr0.le) (inv_le_one_of_one_le₀ hr)
      have hb1 : |logBump y| ≤ Mb := by simpa [iteratedDeriv_zero] using hMb 0 (by omega) y
      have hb2 : |iteratedDeriv j logBump (y + z / r_xh)| ≤ Mb := hMb j hj (y + z / r_xh)
      calc |logBump y| * (r_xh⁻¹ ^ j * |iteratedDeriv j logBump (y + z / r_xh)|)
          ≤ Mb * (1 * Mb) := mul_le_mul hb1 (mul_le_mul hinv_le hb2 (abs_nonneg _) zero_le_one) (by positivity) (by linarith)
        _ = Mb ^ 2 := by ring
    have hargz_d : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k argz =
        fun z' : ℝ => Real.exp y * r_xh⁻¹ ^ (k - 1) * Real.exp (z' / r_xh) := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        induction m with
        | zero =>
          funext z'
          rw [iteratedDeriv_one]
          have hd : HasDerivAt argz (Real.exp y * (r_xh * (Real.exp (z' / r_xh) * (1 / r_xh)))) z' := by
            refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
            have hlin : HasDerivAt (fun s : ℝ => s / r_xh) (1 / r_xh) z' := (hasDerivAt_id z').div_const r_xh
            simpa using (hlin.exp).sub_const 1
          rw [hd.deriv]; simp only [Nat.add_sub_cancel, pow_zero, mul_one]; field_simp [hr0.ne']
        | succ m ih =>
          funext z'
          rw [iteratedDeriv_succ, ih (by omega)]
          simp only [Nat.add_sub_cancel]
          have hd : HasDerivAt (fun s : ℝ => Real.exp y * r_xh⁻¹ ^ m * Real.exp (s / r_xh))
              (Real.exp y * r_xh⁻¹ ^ m * (Real.exp (z' / r_xh) * (1 / r_xh))) z' := by
            refine HasDerivAt.const_mul _ ?_
            exact ((hasDerivAt_id z').div_const r_xh).exp
          rw [hd.deriv, pow_succ]
          field_simp [hr0.ne']
    have hbg_argz : ∀ k, 1 ≤ k → k ≤ 4 → |iteratedDeriv k argz z| ≤ M_inner := by
      intro k hk1 _
      rw [hargz_d k hk1, abs_of_pos (by positivity)]
      have hinv_le : (r_xh⁻¹) ^ (k - 1) ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hr0.le) (inv_le_one_of_one_le₀ hr)
      have hey : Real.exp y ≤ Real.exp 6 := Real.exp_le_exp.mpr (by linarith)
      have hez : Real.exp (z / r_xh) ≤ Real.exp 402 := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : z / r_xh ≤ |z / r_xh| := le_abs_self _
        have h2 : |z / r_xh| = |z| / r_xh := by rw [abs_div, abs_of_pos hr0]
        have h3 : |z| / r_xh ≤ |z| := div_le_self (abs_nonneg z) hr
        have h4 : |z| ≤ 401 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      calc Real.exp y * r_xh⁻¹ ^ (k - 1) * Real.exp (z / r_xh)
          ≤ Real.exp 6 * 1 * Real.exp 402 := by
            exact mul_le_mul (mul_le_mul hey hinv_le (by positivity) (by positivity)) hez (by positivity) (by positivity)
        _ ≤ M_inner := by dsimp [M_inner]; nlinarith [Real.exp_pos 6, Real.exp_pos 402]
    have hbf2 : ∀ j ≤ 4, ‖iteratedDeriv j f2 z‖ ≤ 15 * (Cg * (1 + |ω|) ^ 4) * M_inner ^ 4 := fun j hj =>
      norm_iteratedDeriv_le_4_comp hg_ω_sm hargz_sm (by positivity) hM_inner_ge1
        (fun k hk => hCg ω k hk (argz z)) hbg_argz hj
    rw [hHeq]
    have hmul := norm_iteratedDeriv_mul_le_4 hf1_sm hf2_sm (by positivity) (by positivity) hbf1 hbf2 le_rfl
    refine hmul.trans ?_
    dsimp [Ctot]
    nlinarith [sq_nonneg Mb, hCg1, pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |ω|) 4, pow_nonneg (by linarith : (0 : ℝ) ≤ M_inner) 4]
  have hy_bound : ‖iteratedDeriv 4 (fun y' : ℝ => H2D ψ r_xh ω y' z) y‖ ≤ Ctot * (1 + |ω|) ^ 4 := by
    by_cases hsupp : y ≤ -3 ∨ 6 ≤ y ∨ z ≤ -400 ∨ 400 ≤ z
    · have hloc : (fun y' : ℝ => H2D ψ r_xh ω y' z) =ᶠ[nhds y] (0 : ℝ → ℂ) := by
        rcases hsupp with hylo | hyhi | hzlo | hzhi
        · refine Filter.eventually_of_mem (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2)) fun y' hy' => ?_
          rw [Metric.mem_ball, Real.dist_eq] at hy'
          exact H2D_eq_zero_of_y ψ r_xh ω y' z (Or.inl (by linarith [(abs_le.mp hy'.le).2]))
        · refine Filter.eventually_of_mem (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2)) fun y' hy' => ?_
          rw [Metric.mem_ball, Real.dist_eq] at hy'
          exact H2D_eq_zero_of_y ψ r_xh ω y' z (Or.inr (by linarith [(abs_le.mp hy'.le).1]))
        · exact Filter.Eventually.of_forall fun y' => H2D_eq_zero_of_z hψ_supp hr ω y' z (Or.inl hzlo)
        · exact Filter.Eventually.of_forall fun y' => H2D_eq_zero_of_z hψ_supp hr ω y' z (Or.inr hzhi)
      rw [hloc.iteratedDeriv_eq]
      simp only [iteratedDeriv_const_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (by linarith) (by positivity)
    push Not at hsupp
    obtain ⟨hy1, hy2, hz1, hz2⟩ := hsupp
    let f1 : ℝ → ℂ := fun y' => (logBump y' : ℂ) * (logBump (y' + z / r_xh) : ℂ)
    let c_z : ℝ := r_xh * (Real.exp (z / r_xh) - 1)
    let argy : ℝ → ℝ := fun y' => Real.exp y' * c_z
    let f2 : ℝ → ℂ := fun y' => g_ω (argy y')
    have hHeq : (fun y' : ℝ => H2D ψ r_xh ω y' z) = fun y' => f1 y' * f2 y' := by
      funext y'; dsimp [H2D, f1, f2, g_ω, argy, c_z]; ring
    have hf1_a : ContDiff ℝ (⊤ : ℕ∞) (fun y' : ℝ => (logBump y' : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp logBump.contDiff
    have hf1_b : ContDiff ℝ (⊤ : ℕ∞) (fun y' : ℝ => (logBump (y' + z / r_xh) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (logBump.contDiff.comp (contDiff_id.add contDiff_const))
    have hf1_sm : ContDiff ℝ (⊤ : ℕ∞) f1 := hf1_a.mul hf1_b
    have hargy_sm : ContDiff ℝ (⊤ : ℕ∞) argy := Real.contDiff_exp.mul contDiff_const
    have hf2_sm : ContDiff ℝ (⊤ : ℕ∞) f2 := hg_ω_sm.comp hargy_sm
    have hbf1 : ∀ j ≤ 4, ‖iteratedDeriv j f1 y‖ ≤ 16 * Mb ^ 2 := by
      intro j hj
      have hba : ∀ k ≤ 4, ‖iteratedDeriv k (fun y' : ℝ => (logBump y' : ℂ)) y‖ ≤ Mb := by
        intro k hk
        rw [iteratedDeriv_ofReal logBump.contDiff k y, Complex.norm_real, Real.norm_eq_abs]; exact hMb k hk y
      have hbb : ∀ k ≤ 4, ‖iteratedDeriv k (fun y' : ℝ => (logBump (y' + z / r_xh) : ℂ)) y‖ ≤ Mb := by
        intro k hk
        have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y' : ℝ => logBump (y' + z / r_xh)) :=
          logBump.contDiff.comp (contDiff_id.add contDiff_const)
        rw [iteratedDeriv_ofReal hsm k y]
        have hshift : ∀ n : ℕ, iteratedDeriv n (fun y' : ℝ => logBump (y' + z / r_xh)) =
            fun y' : ℝ => iteratedDeriv n logBump (y' + z / r_xh) := by
          intro n
          induction n with
          | zero => simp [iteratedDeriv_zero]
          | succ n ih =>
            funext y'
            rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
            have hdb : DifferentiableAt ℝ (iteratedDeriv n logBump) (y' + z / r_xh) :=
              ((logBump.contDiff.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv n
                (by exact_mod_cast Nat.lt_succ_self n)) _
            have hlin : HasDerivAt (fun s : ℝ => s + z / r_xh) 1 y' := by
              simpa using (hasDerivAt_id y').add_const (z / r_xh)
            have hcomp : HasDerivAt (iteratedDeriv n logBump ∘ fun s : ℝ => s + z / r_xh)
                (deriv (iteratedDeriv n logBump) (y' + z / r_xh) * 1) y' :=
              hdb.hasDerivAt.comp y' hlin
            simpa [Function.comp_def] using hcomp.deriv
        rw [hshift k, Complex.norm_real, Real.norm_eq_abs]; exact hMb k hk (y + z / r_xh)
      exact (norm_iteratedDeriv_mul_le_4 hf1_a hf1_b (by linarith) (by linarith) hba hbb hj).trans_eq (by ring)
    have hargy_d : ∀ k : ℕ, iteratedDeriv k argy = fun y' : ℝ => Real.exp y' * c_z := by
      intro k
      induction k with
      | zero => simp [iteratedDeriv_zero, argy]
      | succ k ih =>
        funext y'
        rw [iteratedDeriv_succ, ih]
        exact ((Real.hasDerivAt_exp y').mul_const c_z).deriv
    have hcz_abs : |c_z| ≤ 400 * Real.exp 400 := by
      dsimp [c_z]
      have habs_z : |z / r_xh| ≤ 400 := by
        rw [abs_div, abs_of_pos hr0]
        exact (div_le_self (abs_nonneg z) hr).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hmvt : |Real.exp (z / r_xh) - 1| ≤ Real.exp 400 * |z / r_xh| := by
        by_cases hu : 0 ≤ z / r_xh
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
          have h1 : 1 - Real.exp (-(z / r_xh)) ≤ z / r_xh := by linarith [Real.add_one_le_exp (-(z / r_xh))]
          have h2 : Real.exp (z / r_xh) - 1 = Real.exp (z / r_xh) * (1 - Real.exp (-(z / r_xh))) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h3 : Real.exp (z / r_xh) ≤ Real.exp 400 := Real.exp_le_exp.mpr ((abs_le.mp habs_z).2)
          rw [h2]
          exact mul_le_mul h3 h1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_pos 400).le
        · push Not at hu
          rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu.le)), abs_of_neg hu]
          have h1 : 1 - Real.exp (z / r_xh) ≤ -(z / r_xh) := by linarith [Real.add_one_le_exp (z / r_xh)]
          have h2 : 1 ≤ Real.exp 400 := Real.one_le_exp (by norm_num)
          nlinarith
      rw [abs_mul, abs_of_pos hr0]
      calc r_xh * |Real.exp (z / r_xh) - 1|
          ≤ r_xh * (Real.exp 400 * |z / r_xh|) := mul_le_mul_of_nonneg_left hmvt hr0.le
        _ = Real.exp 400 * |z| := by rw [abs_div, abs_of_pos hr0]; field_simp [hr0.ne']
        _ ≤ Real.exp 400 * 400 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (Real.exp_pos _).le
        _ = 400 * Real.exp 400 := by ring
    have hbg_argy : ∀ k, 1 ≤ k → k ≤ 4 → |iteratedDeriv k argy y| ≤ M_inner := by
      intro k _ _
      rw [hargy_d k, abs_mul, abs_of_pos (Real.exp_pos y)]
      have hey : Real.exp y ≤ Real.exp 6 := Real.exp_le_exp.mpr hy2.le
      have he400 : 400 * Real.exp 400 ≤ 400 * Real.exp 402 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
      calc Real.exp y * |c_z| ≤ Real.exp 6 * (400 * Real.exp 400) :=
            mul_le_mul hey hcz_abs (abs_nonneg _) (Real.exp_pos 6).le
        _ ≤ Real.exp 6 * (400 * Real.exp 402) := mul_le_mul_of_nonneg_left he400 (Real.exp_pos 6).le
        _ = M_inner := rfl
    have hbf2 : ∀ j ≤ 4, ‖iteratedDeriv j f2 y‖ ≤ 15 * (Cg * (1 + |ω|) ^ 4) * M_inner ^ 4 := fun j hj =>
      norm_iteratedDeriv_le_4_comp hg_ω_sm hargy_sm (by positivity) hM_inner_ge1
        (fun k hk => hCg ω k hk (argy y)) hbg_argy hj
    rw [hHeq]
    have hmul := norm_iteratedDeriv_mul_le_4 hf1_sm hf2_sm (by positivity) (by positivity) hbf1 hbf2 le_rfl
    refine hmul.trans ?_
    dsimp [Ctot]
    nlinarith [sq_nonneg Mb, hCg1, pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |ω|) 4, pow_nonneg (by linarith : (0 : ℝ) ≤ M_inner) 4]
  exact ⟨h0, hz_bound, hy_bound⟩
private lemma fourier_decay_4 {f : ℝ → ℂ} {R M0 M4 : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hR : 0 < R) (hM0 : 0 ≤ M0) (hM4 : 0 ≤ M4)
    (hsupp : ∀ x, R ≤ |x| → f x = 0)
    (hbd0 : ∀ x, ‖f x‖ ≤ M0) (hbd4 : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ M4) (ξ : ℝ) :
    ‖∫ x : ℝ, eC (-ξ * x) * f x‖ ≤ 2 * R * M0 ∧
    |ξ| ^ 4 * ‖∫ x : ℝ, eC (-ξ * x) * f x‖ ≤ (2 * R / (2 * Real.pi) ^ 4) * M4 := by
  have hint_k : ∀ k : ℕ, Integrable (iteratedDeriv k f) volume := by
    intro k
    have hcont : Continuous (iteratedDeriv k f) :=
      (hf.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_iteratedDeriv k
        (by exact_mod_cast Nat.le_succ k)
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) ?_
    intro x hx
    by_contra hnot
    apply hx
    have hfar : R + 1 < |x| := by
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    have hloc : f =ᶠ[nhds x] (0 : ℝ → ℂ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) fun y hy => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have h1 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
      have h2 : |x - y| = |y - x| := abs_sub_comm x y
      exact hsupp y (by linarith)
    rw [hloc.iteratedDeriv_eq]
    simp
  have hF_eq : (∫ x : ℝ, eC (-ξ * x) * f x) = 𝓕 f ξ := (fourier_eq_eC f ξ).symm
  have h1 : ‖∫ x : ℝ, eC (-ξ * x) * f x‖ ≤ 2 * R * M0 := by
    have hsupp_int : (∫ x : ℝ, eC (-ξ * x) * f x) = ∫ x in Set.Icc (-R) R, eC (-ξ * x) * f x := by
      symm
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hge : R ≤ |x| := by
          by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)
        dsimp only; rw [hsupp x hge, mul_zero]
    rw [hsupp_int]
    have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-R) R)
      (hs := isCompact_Icc.measure_lt_top) (f := fun x => eC (-ξ * x) * f x) (C := M0)
      (fun x _ => by rw [norm_mul, norm_eC, one_mul]; exact hbd0 x)
    rw [Real.volume_real_Icc_of_le (by linarith)] at hle
    exact hle.trans_eq (by ring)
  have h2 : |ξ| ^ 4 * ‖∫ x : ℝ, eC (-ξ * x) * f x‖ ≤ (2 * R / (2 * Real.pi) ^ 4) * M4 := by
    rw [hF_eq]
    have h4 := congrFun (Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) hf (fun k _ => hint_k k) (n := 4) (by simp)) ξ
    have hnorm4 : ‖𝓕 (iteratedDeriv 4 f) ξ‖ ≤ 2 * R * M4 := by
      have hF4 : 𝓕 (iteratedDeriv 4 f) ξ = ∫ x in Set.Icc (-R) R, eC (-ξ * x) * iteratedDeriv 4 f x := by
        rw [fourier_eq_eC, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hfar : R < |x| := by
            by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
          have hloc : f =ᶠ[nhds x] (0 : ℝ → ℂ) := by
            refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (by linarith : 0 < |x| - R)) fun y hy => ?_
            rw [Metric.mem_ball, Real.dist_eq] at hy
            have h1 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
            have h2 : |x - y| = |y - x| := abs_sub_comm x y
            exact hsupp y (by linarith)
          dsimp only
          rw [hloc.iteratedDeriv_eq]
          simp
      rw [hF4]
      have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-R) R)
        (hs := isCompact_Icc.measure_lt_top) (f := fun x => eC (-ξ * x) * iteratedDeriv 4 f x) (C := M4)
        (fun x _ => by rw [norm_mul, norm_eC, one_mul]; exact hbd4 x)
      rw [Real.volume_real_Icc_of_le (by linarith)] at hle
      exact hle.trans_eq (by ring)
    rw [h4, norm_smul, norm_pow] at hnorm4
    have hcoeff : ‖(2 : ℂ) * Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rw [hcoeff, mul_pow] at hnorm4
    have hpi4 : 0 < (2 * Real.pi) ^ 4 := by positivity
    calc |ξ| ^ 4 * ‖𝓕 f ξ‖ = ((2 * Real.pi) ^ 4)⁻¹ * ((2 * Real.pi) ^ 4 * |ξ| ^ 4 * ‖𝓕 f ξ‖) := by
          field_simp [hpi4.ne']
      _ ≤ ((2 * Real.pi) ^ 4)⁻¹ * (2 * R * M4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * R / (2 * Real.pi) ^ 4) * M4 := by ring
  exact ⟨h1, h2⟩
theorem H2D_hat_decay {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω ξ η : ℝ),
      ‖H2D_hat ψ r_xh ω ξ η‖ ≤
        C * (1 + |ω|) ^ 4 * (1 + |ξ|) ^ (-(2 : ℝ)) * (1 + |η|) ^ (-(2 : ℝ)) := by
  obtain ⟨C0, hC0_ge1, hC0⟩ := H2D_deriv_bounds hψ_sm hψ_supp
  refine ⟨200000 * C0, by positivity, ?_⟩
  intro r_xh hr ω ξ η
  have h1_nn : 0 ≤ (1 + |ω|) ^ 4 := by positivity
  have h1_ge1 : 1 ≤ (1 + |ω|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg ω])
  have hB0 : ‖H2D_hat ψ r_xh ω ξ η‖ ≤ 8000 * C0 := by
    dsimp [H2D_hat]
    have hsupp_y : (∫ y : ℝ, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)) =
        ∫ y in Set.Icc (-5 : ℝ) 5, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z) := by
      symm; rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Set.Icc (-5 : ℝ) 5
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have hzero : ∀ z, H2D ψ r_xh ω y z = 0 := fun z => H2D_eq_zero_of_y ψ r_xh ω y z (by
          by_contra hnot; push Not at hnot; exact hy ⟨by linarith, by linarith⟩)
        simp [hzero]
    rw [hsupp_y]
    have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-5 : ℝ) 5)
      (hs := isCompact_Icc.measure_lt_top)
      (f := fun y => eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)) (C := 800 * C0)
      (fun y _ => by
        rw [norm_mul, norm_eC, one_mul]
        have hz_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z => H2D ψ r_xh ω y z) := by
          dsimp [H2D]
          refine (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (logBump.contDiff.comp
            (contDiff_const.add (contDiff_id.div_const r_xh))))).mul
            (Complex.ofRealCLM.contDiff.comp (hψ_sm.comp (contDiff_const.mul (contDiff_const.mul
              ((Real.contDiff_exp.comp (contDiff_id.div_const r_xh)).sub contDiff_const)))))).mul ?_)
          have heq : (fun z : ℝ => eC (-ω * (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1))))) =
              fun z : ℝ => Complex.exp (((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I *
                ((Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1)) : ℝ) : ℂ)) := by
            funext z; dsimp [eC]; congr 1; push_cast; ring
          rw [heq]
          exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.mul (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_id.div_const r_xh)).sub contDiff_const)))))
        have hdec := fourier_decay_4 (R := 400) (M0 := C0) (M4 := C0 * (1 + |ω|) ^ 4)
          hz_sm (by norm_num) (by linarith) (by positivity)
          (fun z hz => H2D_eq_zero_of_z hψ_supp hr ω y z (by
            rcases le_abs.mp hz with h | h; exact Or.inr h; exact Or.inl (by linarith)))
          (fun z => (hC0 hr ω y z).1) (fun z => (hC0 hr ω y z).2.1) ξ
        exact hdec.1.trans_eq (by ring))
    rw [Real.volume_real_Icc_of_le (by norm_num)] at hle
    exact hle.trans_eq (by ring)
  have hBξ : |ξ| ^ 4 * ‖H2D_hat ψ r_xh ω ξ η‖ ≤ 8000 * C0 * (1 + |ω|) ^ 4 := by
    dsimp [H2D_hat]
    have hsupp_y : (∫ y : ℝ, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)) =
        ∫ y in Set.Icc (-5 : ℝ) 5, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z) := by
      symm; rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Set.Icc (-5 : ℝ) 5
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have hzero : ∀ z, H2D ψ r_xh ω y z = 0 := fun z => H2D_eq_zero_of_y ψ r_xh ω y z (by
          by_contra hnot; push Not at hnot; exact hy ⟨by linarith, by linarith⟩)
        simp [hzero]
    rw [hsupp_y]
    have hpi4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hmul_in : |ξ| ^ 4 * ‖∫ y in Set.Icc (-5 : ℝ) 5, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)‖ =
        ‖∫ y in Set.Icc (-5 : ℝ) 5, ((|ξ| ^ 4 : ℝ) : ℂ) * (eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z))‖ := by
      rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hmul_in]
    have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-5 : ℝ) 5)
      (hs := isCompact_Icc.measure_lt_top)
      (f := fun y => ((|ξ| ^ 4 : ℝ) : ℂ) * (eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)))
      (C := 800 * C0 * (1 + |ω|) ^ 4)
      (fun y _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_eC, one_mul]
        have hz_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z => H2D ψ r_xh ω y z) := by
          dsimp [H2D]
          refine (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (logBump.contDiff.comp
            (contDiff_const.add (contDiff_id.div_const r_xh))))).mul
            (Complex.ofRealCLM.contDiff.comp (hψ_sm.comp (contDiff_const.mul (contDiff_const.mul
              ((Real.contDiff_exp.comp (contDiff_id.div_const r_xh)).sub contDiff_const)))))).mul ?_)
          have heq : (fun z : ℝ => eC (-ω * (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1))))) =
              fun z : ℝ => Complex.exp (((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I *
                ((Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1)) : ℝ) : ℂ)) := by
            funext z; dsimp [eC]; congr 1; push_cast; ring
          rw [heq]
          exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.mul (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_id.div_const r_xh)).sub contDiff_const)))))
        have hdec := fourier_decay_4 (R := 400) (M0 := C0) (M4 := C0 * (1 + |ω|) ^ 4)
          hz_sm (by norm_num) (by linarith) (by positivity)
          (fun z hz => H2D_eq_zero_of_z hψ_supp hr ω y z (by
            rcases le_abs.mp hz with h | h; exact Or.inr h; exact Or.inl (by linarith)))
          (fun z => (hC0 hr ω y z).1) (fun z => (hC0 hr ω y z).2.1) ξ
        have hdiv : 2 * (400 : ℝ) / (2 * Real.pi) ^ 4 ≤ 800 := by
          exact (div_le_self (by norm_num) hpi4).trans_eq (by norm_num)
        exact hdec.2.trans (by nlinarith [hdiv, mul_nonneg (by linarith : 0 ≤ C0) h1_nn]))
    rw [Real.volume_real_Icc_of_le (by norm_num)] at hle
    exact hle.trans_eq (by ring)
  have hBη : |η| ^ 4 * ‖H2D_hat ψ r_xh ω ξ η‖ ≤ 8000 * C0 * (1 + |ω|) ^ 4 := by
    have hfub : H2D_hat ψ r_xh ω ξ η =
        ∫ z in Set.Icc (-400 : ℝ) 400, eC (-ξ * z) * (∫ y : ℝ, eC (-η * y) * H2D ψ r_xh ω y z) := by
      dsimp [H2D_hat]
      have hcont2 : Continuous (Function.uncurry (fun y z : ℝ => eC (-η * y) * (eC (-ξ * z) * H2D ψ r_xh ω y z))) := by
        have hHcont := H2D_continuous_uncurry hψ_sm r_xh ω
        have he1 : Continuous (fun p : ℝ × ℝ => eC (-η * p.1)) := by dsimp [eC]; fun_prop
        have he2 : Continuous (fun p : ℝ × ℝ => eC (-ξ * p.2)) := by dsimp [eC]; fun_prop
        exact he1.mul (he2.mul hHcont)
      have hint2 : Integrable (Function.uncurry (fun y z : ℝ => eC (-η * y) * (eC (-ξ * z) * H2D ψ r_xh ω y z)))
          (volume.prod volume) := by
        refine hcont2.integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := (-5 : ℝ)) (b := 5)).prod (isCompact_Icc (a := (-400 : ℝ)) (b := 400))) ?_
        rintro ⟨y, z⟩ hne
        simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hne
        refine ⟨?_, ?_⟩
        · by_contra hy; apply hne
          have h0 := H2D_eq_zero_of_y ψ r_xh ω y z (by by_contra h; push Not at h; exact hy ⟨by linarith, by linarith⟩)
          simp [h0]
        · by_contra hz; apply hne
          have h0 := H2D_eq_zero_of_z hψ_supp hr ω y z (by by_contra h; push Not at h; exact hz ⟨by linarith, by linarith⟩)
          simp [h0]
      have hpull1 : (∫ y : ℝ, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)) =
          ∫ y : ℝ, ∫ z : ℝ, eC (-η * y) * (eC (-ξ * z) * H2D ψ r_xh ω y z) :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => (integral_const_mul _ _).symm)
      rw [hpull1, integral_integral_swap hint2]
      have hpull2 : (∫ z : ℝ, ∫ y : ℝ, eC (-η * y) * (eC (-ξ * z) * H2D ψ r_xh ω y z)) =
          ∫ z : ℝ, eC (-ξ * z) * (∫ y : ℝ, eC (-η * y) * H2D ψ r_xh ω y z) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      rw [hpull2, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Set.Icc (-400 : ℝ) 400
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have hzero : ∀ y, H2D ψ r_xh ω y z = 0 := fun y => H2D_eq_zero_of_z hψ_supp hr ω y z (by
          by_contra h; push Not at h; exact hz ⟨by linarith, by linarith⟩)
        simp [hzero]
    rw [hfub]
    have hpi4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hmul_in : |η| ^ 4 * ‖∫ z in Set.Icc (-400 : ℝ) 400, eC (-ξ * z) * (∫ y : ℝ, eC (-η * y) * H2D ψ r_xh ω y z)‖ =
        ‖∫ z in Set.Icc (-400 : ℝ) 400, ((|η| ^ 4 : ℝ) : ℂ) * (eC (-ξ * z) * (∫ y : ℝ, eC (-η * y) * H2D ψ r_xh ω y z))‖ := by
      rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hmul_in]
    have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-400 : ℝ) 400)
      (hs := isCompact_Icc.measure_lt_top)
      (f := fun z => ((|η| ^ 4 : ℝ) : ℂ) * (eC (-ξ * z) * (∫ y : ℝ, eC (-η * y) * H2D ψ r_xh ω y z)))
      (C := 10 * C0 * (1 + |ω|) ^ 4)
      (fun z _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_eC, one_mul]
        have hy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun y => H2D ψ r_xh ω y z) := by
          dsimp [H2D]
          refine ((((Complex.ofRealCLM.contDiff.comp logBump.contDiff).mul
            (Complex.ofRealCLM.contDiff.comp (logBump.contDiff.comp (contDiff_id.add contDiff_const)))).mul
            (Complex.ofRealCLM.contDiff.comp (hψ_sm.comp (Real.contDiff_exp.mul contDiff_const)))).mul ?_)
          have heq : (fun y : ℝ => eC (-ω * (Real.exp y * (r_xh * (Real.exp (z / r_xh) - 1))))) =
              fun y : ℝ => Complex.exp (((-(2 * Real.pi * ω * (r_xh * (Real.exp (z / r_xh) - 1))) : ℝ) : ℂ) *
                Complex.I * ((Real.exp y : ℝ) : ℂ)) := by
            funext y; dsimp [eC]; congr 1; push_cast; ring
          rw [heq]
          exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp))
        have hdec := fourier_decay_4 (R := 5) (M0 := C0) (M4 := C0 * (1 + |ω|) ^ 4)
          hy_sm (by norm_num) (by linarith) (by positivity)
          (fun y hy => H2D_eq_zero_of_y ψ r_xh ω y z (by
            rcases le_abs.mp hy with h | h; exact Or.inr h; exact Or.inl (by linarith)))
          (fun y => (hC0 hr ω y z).1) (fun y => (hC0 hr ω y z).2.2) η
        have hdiv : 2 * (5 : ℝ) / (2 * Real.pi) ^ 4 ≤ 10 := by
          exact (div_le_self (by norm_num) hpi4).trans_eq (by norm_num)
        exact hdec.2.trans (by nlinarith [hdiv, mul_nonneg (by linarith : 0 ≤ C0) h1_nn]))
    rw [Real.volume_real_Icc_of_le (by norm_num)] at hle
    exact hle.trans_eq (by ring)
  have halg : (1 + |ξ|) ^ 2 * (1 + |η|) ^ 2 ≤ 8 * (1 + |ξ| ^ 4 + |η| ^ 4) := by
    have h1 : (1 + |ξ|) ^ 2 ≤ 2 * (1 + |ξ| ^ 2) := by nlinarith [sq_nonneg (1 - |ξ|)]
    have h2 : (1 + |η|) ^ 2 ≤ 2 * (1 + |η| ^ 2) := by nlinarith [sq_nonneg (1 - |η|)]
    have h3 : (1 + |ξ| ^ 2) * (1 + |η| ^ 2) ≤ 2 * (1 + |ξ| ^ 4 + |η| ^ 4) := by
      nlinarith [sq_nonneg (|ξ| ^ 2 - 1), sq_nonneg (|η| ^ 2 - 1), sq_nonneg (|ξ| ^ 2 - |η| ^ 2)]
    calc (1 + |ξ|) ^ 2 * (1 + |η|) ^ 2 ≤ (2 * (1 + |ξ| ^ 2)) * (2 * (1 + |η| ^ 2)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 4 * ((1 + |ξ| ^ 2) * (1 + |η| ^ 2)) := by ring
      _ ≤ 4 * (2 * (1 + |ξ| ^ 4 + |η| ^ 4)) := by linarith
      _ = 8 * (1 + |ξ| ^ 4 + |η| ^ 4) := by ring
  have hprod : (1 + |ξ|) ^ 2 * (1 + |η|) ^ 2 * ‖H2D_hat ψ r_xh ω ξ η‖ ≤
      200000 * C0 * (1 + |ω|) ^ 4 := by
    have hsum : (1 + |ξ| ^ 4 + |η| ^ 4) * ‖H2D_hat ψ r_xh ω ξ η‖ ≤ 24000 * C0 * (1 + |ω|) ^ 4 := by
      have hB0' : ‖H2D_hat ψ r_xh ω ξ η‖ ≤ 8000 * C0 * (1 + |ω|) ^ 4 := by
        nlinarith [hB0, h1_ge1, hC0_ge1]
      linarith [hB0', hBξ, hBη]
    calc (1 + |ξ|) ^ 2 * (1 + |η|) ^ 2 * ‖H2D_hat ψ r_xh ω ξ η‖
        ≤ 8 * (1 + |ξ| ^ 4 + |η| ^ 4) * ‖H2D_hat ψ r_xh ω ξ η‖ :=
          mul_le_mul_of_nonneg_right halg (norm_nonneg _)
      _ = 8 * ((1 + |ξ| ^ 4 + |η| ^ 4) * ‖H2D_hat ψ r_xh ω ξ η‖) := by ring
      _ ≤ 8 * (24000 * C0 * (1 + |ω|) ^ 4) := by linarith
      _ ≤ 200000 * C0 * (1 + |ω|) ^ 4 := by nlinarith [hC0_ge1, h1_nn]
  have hp1 : 0 < (1 + |ξ|) ^ 2 := by positivity
  have hp2 : 0 < (1 + |η|) ^ 2 := by positivity
  have hr1 : (1 + |ξ|) ^ (-(2 : ℝ)) = ((1 + |ξ|) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr2 : (1 + |η|) ^ (-(2 : ℝ)) = ((1 + |η|) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr1, hr2, mul_assoc (200000 * C0 * (1 + |ω|) ^ 4), ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (mul_pos hp1 hp2)]
  linarith
theorem G2D_hat_decay {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω t u : ℝ),
      ‖G2D_hat ψ r_xh ω t u‖ ≤
        C * (1 / r_xh) * (1 + |ω|) ^ 4 *
          (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) *
          (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC, hdec⟩ := H2D_hat_decay hψ_sm hψ_supp
  refine ⟨C, hC, ?_⟩
  intro r_xh hr ω t u
  have hr0 : 0 < r_xh := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi_ge1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  dsimp [G2D_hat]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := hdec hr ω (t / (2 * Real.pi * r_xh)) (u / (2 * Real.pi))
  rw [abs_div, abs_of_pos (mul_pos hpi hr0), abs_div, abs_of_pos hpi] at h1
  have hinv_le : ((2 * Real.pi) ^ 2 * r_xh)⁻¹ ≤ 1 / r_xh := by
    rw [one_div]; exact inv_anti₀ hr0 (by nlinarith)
  calc ((2 * Real.pi) ^ 2 * r_xh)⁻¹ * ‖H2D_hat ψ r_xh ω (t / (2 * Real.pi * r_xh)) (u / (2 * Real.pi))‖
      ≤ (1 / r_xh) * (C * (1 + |ω|) ^ 4 * (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) *
          (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) :=
        mul_le_mul hinv_le h1 (norm_nonneg _) (by positivity)
    _ = C * (1 / r_xh) * (1 + |ω|) ^ 4 * (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) *
          (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)) := by ring
private lemma gy_continuous {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0)
    {r_xh : ℝ} (hr : 1 ≤ r_xh) (ω ξ : ℝ) :
    Continuous (fun y : ℝ => ∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z) := by
  obtain ⟨C0, _, hC0⟩ := H2D_deriv_bounds hψ_sm hψ_supp
  have hH1 : Continuous (fun p : ℝ × ℝ => H2D ψ r_xh ω p.1 p.2) := H2D_continuous_uncurry hψ_sm r_xh ω
  have hH2 : Continuous (fun p : ℝ × ℝ => eC (-ξ * p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))
  have hHcont : Continuous (fun p : ℝ × ℝ => eC (-ξ * p.2) * H2D ψ r_xh ω p.1 p.2) := hH2.mul hH1
  let B : ℝ → ℝ := Set.indicator (Set.Icc (-400 : ℝ) 400) (fun _ => C0)
  have hbd : ∀ y : ℝ, ∀ᵐ z ∂volume, ‖eC (-ξ * z) * H2D ψ r_xh ω y z‖ ≤ B z := by
    intro y
    refine ae_of_all volume fun z => ?_
    dsimp only [B]
    by_cases hz : z ∈ Set.Icc (-400 : ℝ) 400
    · rw [Set.indicator_of_mem hz, norm_mul, norm_eC, one_mul]; exact (hC0 hr ω y z).1
    · rw [Set.indicator_of_notMem hz]
      have h0 := H2D_eq_zero_of_z hψ_supp hr ω y z (by by_contra h; push Not at h; exact hz ⟨by linarith, by linarith⟩)
      simp [h0]
  have hdom : Integrable B volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hcy : ∀ y : ℝ, AEStronglyMeasurable (fun z : ℝ => eC (-ξ * z) * H2D ψ r_xh ω y z) volume := by
    intro y
    have he : Continuous (fun z : ℝ => eC (-ξ * z)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have h2 : Continuous (fun z : ℝ => H2D ψ r_xh ω y z) := by
      have hp : Continuous (fun z : ℝ => (y, z)) := continuous_const.prodMk continuous_id
      convert hH1.comp hp using 1
      ext z; rfl
    exact (he.mul h2).aestronglyMeasurable
  have hcz : ∀ᵐ z ∂volume, Continuous (fun y : ℝ => eC (-ξ * z) * H2D ψ r_xh ω y z) := by
    refine ae_of_all volume fun z => ?_
    have hc : Continuous (fun y : ℝ => H2D ψ r_xh ω y z) := by
      have hp : Continuous (fun y : ℝ => (y, z)) := continuous_id.prodMk continuous_const
      convert hH1.comp hp using 1
      ext y; rfl
    exact continuous_const.mul hc
  exact MeasureTheory.continuous_of_dominated hcy hbd hdom hcz
lemma H2D_hat_continuous {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0)
    {r_xh : ℝ} (hr : 1 ≤ r_xh) (ω : ℝ) :
    Continuous (Function.uncurry (fun ξ η : ℝ => H2D_hat ψ r_xh ω ξ η)) := by
  obtain ⟨C0, _, hC0⟩ := H2D_deriv_bounds hψ_sm hψ_supp
  have hH1 : Continuous (fun q : ℝ × ℝ => H2D ψ r_xh ω q.1 q.2) := H2D_continuous_uncurry hψ_sm r_xh ω
  have hrew : Function.uncurry (fun ξ η : ℝ => H2D_hat ψ r_xh ω ξ η) =
      fun p : ℝ × ℝ => ∫ q : ℝ × ℝ, eC (-p.2 * q.1) * (eC (-p.1 * q.2) * H2D ψ r_xh ω q.1 q.2) := by
    funext ⟨ξ, η⟩
    dsimp [H2D_hat]
    have hpull : (∫ y : ℝ, eC (-η * y) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z)) =
        ∫ y : ℝ, ∫ z : ℝ, eC (-η * y) * (eC (-ξ * z) * H2D ψ r_xh ω y z) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => (integral_const_mul _ _).symm)
    rw [hpull]
    have hcont_q : Continuous (fun q : ℝ × ℝ => eC (-η * q.1) * (eC (-ξ * q.2) * H2D ψ r_xh ω q.1 q.2)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).mul hH1)
    have hint2 : Integrable (fun q : ℝ × ℝ => eC (-η * q.1) * (eC (-ξ * q.2) * H2D ψ r_xh ω q.1 q.2))
        (volume.prod volume) := by
      refine hcont_q.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := (-5 : ℝ)) (b := 5)).prod (isCompact_Icc (a := (-400 : ℝ)) (b := 400))) ?_
      rintro ⟨y, z⟩ hne
      simp only [Function.mem_support, ne_eq] at hne
      refine ⟨?_, ?_⟩
      · by_contra hy; apply hne
        simp [H2D_eq_zero_of_y ψ r_xh ω y z (by by_contra h; push Not at h; exact hy ⟨by linarith, by linarith⟩)]
      · by_contra hz; apply hne
        simp [H2D_eq_zero_of_z hψ_supp hr ω y z (by by_contra h; push Not at h; exact hz ⟨by linarith, by linarith⟩)]
    exact (integral_prod _ hint2).symm
  rw [hrew]
  let B : ℝ × ℝ → ℝ := Set.indicator ((Set.Icc (-5 : ℝ) 5) ×ˢ (Set.Icc (-400 : ℝ) 400)) (fun _ => C0)
  have hdom : Integrable B (volume.prod volume) :=
    (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  have hcp : ∀ p : ℝ × ℝ, AEStronglyMeasurable
      (fun q : ℝ × ℝ => eC (-p.2 * q.1) * (eC (-p.1 * q.2) * H2D ψ r_xh ω q.1 q.2)) (volume.prod volume) := by
    intro p
    have hc : Continuous (fun q : ℝ × ℝ => eC (-p.2 * q.1) * (eC (-p.1 * q.2) * H2D ψ r_xh ω q.1 q.2)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).mul hH1)
    exact hc.aestronglyMeasurable
  have hbd : ∀ p : ℝ × ℝ, ∀ᵐ q ∂(volume.prod volume),
      ‖eC (-p.2 * q.1) * (eC (-p.1 * q.2) * H2D ψ r_xh ω q.1 q.2)‖ ≤ B q := by
    intro p
    refine ae_of_all (volume.prod volume) fun q => ?_
    dsimp only [B]
    by_cases hq : q ∈ (Set.Icc (-5 : ℝ) 5) ×ˢ (Set.Icc (-400 : ℝ) 400)
    · rw [Set.indicator_of_mem hq, norm_mul, norm_eC, one_mul, norm_mul, norm_eC, one_mul]
      exact (hC0 hr ω q.1 q.2).1
    · rw [Set.indicator_of_notMem hq]
      by_cases hy : q.1 ∈ Set.Icc (-5 : ℝ) 5
      · have hz : q.2 ∉ Set.Icc (-400 : ℝ) 400 := fun hz => hq ⟨hy, hz⟩
        simp [H2D_eq_zero_of_z hψ_supp hr ω q.1 q.2 (by by_contra h; push Not at h; exact hz ⟨by linarith, by linarith⟩)]
      · simp [H2D_eq_zero_of_y ψ r_xh ω q.1 q.2 (by by_contra h; push Not at h; exact hy ⟨by linarith, by linarith⟩)]
  have hcq : ∀ᵐ q ∂(volume.prod volume), Continuous
      (fun p : ℝ × ℝ => eC (-p.2 * q.1) * (eC (-p.1 * q.2) * H2D ψ r_xh ω q.1 q.2)) :=
    ae_of_all (volume.prod volume) fun q =>
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_snd.neg).mul continuous_const)))).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_fst.neg).mul continuous_const)))).mul continuous_const)
  exact MeasureTheory.continuous_of_dominated hcp hbd hdom hcq
theorem G2D_hat_separation {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0)
    {r_xh ω Y X u1 u2 : ℝ}
    (hr : 1 ≤ r_xh) (hY : 0 < Y) (hX : 0 < X)
    (hu1_lo : Y * X ≤ u1) (hu1_hi : u1 ≤ 16 * (Y * X))
    (hu2_lo : Y * X ≤ u2) (hu2_hi : u2 ≤ 16 * (Y * X)) :
    (ψ ((u1 - u2) / (Y * X / r_xh)) : ℂ) * eC (-ω * ((u1 - u2) / (Y * X / r_xh))) =
      ∫ u : ℝ, ∫ t : ℝ, G2D_hat ψ r_xh ω t u *
        (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
        ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
        ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) := by
  have hr0 : 0 < r_xh := by linarith
  have hYX : 0 < Y * X := mul_pos hY hX
  have hu1_pos : 0 < u1 := hYX.trans_le hu1_lo
  have hu2_pos : 0 < u2 := hYX.trans_le hu2_lo
  have hpi : 0 < 2 * Real.pi := by positivity
  let y1 : ℝ := Real.log (u1 / (Y * X))
  let y2 : ℝ := Real.log (u2 / (Y * X))
  let z0 : ℝ := r_xh * (y1 - y2)
  rw [← H2D_eval_at_log hr hY hX hu1_lo hu1_hi hu2_lo hu2_hi]
  change H2D ψ r_xh ω y2 z0 = _
  obtain ⟨Cdec, hCdec_pos, hCdec⟩ := H2D_hat_decay hψ_sm hψ_supp
  obtain ⟨C0, hC0_ge1, hC0⟩ := H2D_deriv_bounds hψ_sm hψ_supp
  have hinv_z : H2D ψ r_xh ω y2 z0 =
      ∫ ξ : ℝ, eC (ξ * z0) * (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y2 z) := by
    let fz : ℝ → ℂ := fun z => H2D ψ r_xh ω y2 z
    have hfz_sm : ContDiff ℝ (⊤ : ℕ∞) fz := by
      dsimp [fz, H2D]
      refine (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (logBump.contDiff.comp
        (contDiff_const.add (contDiff_id.div_const r_xh))))).mul
        (Complex.ofRealCLM.contDiff.comp (hψ_sm.comp (contDiff_const.mul (contDiff_const.mul
          ((Real.contDiff_exp.comp (contDiff_id.div_const r_xh)).sub contDiff_const)))))).mul ?_)
      have heq : (fun z : ℝ => eC (-ω * (Real.exp y2 * (r_xh * (Real.exp (z / r_xh) - 1))))) =
          fun z : ℝ => Complex.exp (((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I *
            ((Real.exp y2 * (r_xh * (Real.exp (z / r_xh) - 1)) : ℝ) : ℂ)) := by
        funext z; dsimp [eC]; congr 1; push_cast; ring
      rw [heq]
      exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_id.div_const r_xh)).sub contDiff_const)))))
    have hfz_int : Integrable fz volume := by
      refine hfz_sm.continuous.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-400 : ℝ)) (b := 400)) ?_
      intro z hz; by_contra hnot; apply hz
      exact H2D_eq_zero_of_z hψ_supp hr ω y2 z (by by_contra h; push Not at h; exact hnot ⟨by linarith, by linarith⟩)
    have hF_int : Integrable (𝓕 fz) volume := by
      have hcont : Continuous (𝓕 fz) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfz_int
      have hdom : Integrable (fun ξ : ℝ => (8000 * C0 * (1 + |ω|) ^ 4) * (1 + |ξ|) ^ (-(2 : ℝ))) volume := by
        have hint2 : Integrable (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-(2 : ℝ))) volume := by
          simpa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖(_ : ℝ)‖)] using
            (integrable_one_add_norm (E := ℝ) (r := (2 : ℝ)) (by norm_num))
        exact (hint2.congr (Filter.Eventually.of_forall fun ξ => by simp [Real.norm_eq_abs])).const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
      rw [fourier_eq_eC]
      have hdec := fourier_decay_4 (R := 400) (M0 := C0) (M4 := C0 * (1 + |ω|) ^ 4)
        hfz_sm (by norm_num) (by linarith) (by positivity)
        (fun z hz => H2D_eq_zero_of_z hψ_supp hr ω y2 z (by
          rcases le_abs.mp hz with h | h; exact Or.inr h; exact Or.inl (by linarith)))
        (fun z => (hC0 hr ω y2 z).1) (fun z => (hC0 hr ω y2 z).2.1) ξ
      have hpi4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      have h1_ge1 : 1 ≤ (1 + |ω|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg ω])
      have halg : (1 + |ξ|) ^ 2 ≤ 4 * (1 + |ξ| ^ 4) := by
        nlinarith [sq_nonneg (1 - |ξ|), sq_nonneg (|ξ| ^ 2 - 1)]
      have hsum : (1 + |ξ| ^ 4) * ‖∫ z : ℝ, eC (-ξ * z) * fz z‖ ≤ 1600 * C0 * (1 + |ω|) ^ 4 := by
        have ha : ‖∫ z : ℝ, eC (-ξ * z) * fz z‖ ≤ 800 * C0 * (1 + |ω|) ^ 4 := by nlinarith [hdec.1, h1_ge1, hC0_ge1]
        have hb : |ξ| ^ 4 * ‖∫ z : ℝ, eC (-ξ * z) * fz z‖ ≤ 800 * C0 * (1 + |ω|) ^ 4 := by
          have hdiv : 2 * (400 : ℝ) / (2 * Real.pi) ^ 4 ≤ 800 := (div_le_self (by norm_num) hpi4).trans_eq (by norm_num)
          exact hdec.2.trans (by nlinarith [hdiv, mul_nonneg (by linarith : 0 ≤ C0) (by positivity : 0 ≤ (1 + |ω|) ^ 4)])
        linarith
      have hprod : (1 + |ξ|) ^ 2 * ‖∫ z : ℝ, eC (-ξ * z) * fz z‖ ≤ 8000 * C0 * (1 + |ω|) ^ 4 := by
        calc _ ≤ 4 * (1 + |ξ| ^ 4) * ‖∫ z : ℝ, eC (-ξ * z) * fz z‖ := mul_le_mul_of_nonneg_right halg (norm_nonneg _)
          _ = 4 * ((1 + |ξ| ^ 4) * ‖∫ z : ℝ, eC (-ξ * z) * fz z‖) := by ring
          _ ≤ 4 * (1600 * C0 * (1 + |ω|) ^ 4) := by linarith
          _ ≤ 8000 * C0 * (1 + |ω|) ^ 4 := by nlinarith [hC0_ge1, show (0 : ℝ) ≤ (1 + |ω|) ^ 4 by positivity]
      have hr2 : (1 + |ξ|) ^ (-(2 : ℝ)) = ((1 + |ξ|) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hr2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have hinv := congrFun (hfz_sm.continuous.fourierInv_fourier_eq hfz_int hF_int) z0
    change fz z0 = _
    rw [← hinv, fourierInv_eq_eC]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [fourier_eq_eC]
  have hinv_y : ∀ ξ : ℝ, (∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y2 z) =
      ∫ η : ℝ, eC (η * y2) * H2D_hat ψ r_xh ω ξ η := by
    intro ξ
    let gy : ℝ → ℂ := fun y => ∫ z : ℝ, eC (-ξ * z) * H2D ψ r_xh ω y z
    have hgy_cont : Continuous gy := gy_continuous hψ_sm hψ_supp hr ω ξ
    have hgy_int : Integrable gy volume := by
      refine hgy_cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-5 : ℝ)) (b := 5)) ?_
      intro y hy; by_contra hnot; apply hy
      have hzero : ∀ z, H2D ψ r_xh ω y z = 0 := fun z =>
        H2D_eq_zero_of_y ψ r_xh ω y z (by by_contra h; push Not at h; exact hnot ⟨by linarith, by linarith⟩)
      simp [gy, hzero]
    have hFgy_eq : ∀ η : ℝ, 𝓕 gy η = H2D_hat ψ r_xh ω ξ η := fun η => fourier_eq_eC gy η
    have hFgy_int : Integrable (𝓕 gy) volume := by
      have hcont : Continuous (𝓕 gy) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hgy_int
      have hdom : Integrable (fun η : ℝ => (Cdec * (1 + |ω|) ^ 4 * (1 + |ξ|) ^ (-(2 : ℝ))) * (1 + |η|) ^ (-(2 : ℝ))) volume := by
        have hint2 : Integrable (fun η : ℝ => (1 + ‖η‖) ^ (-(2 : ℝ))) volume := by
          simpa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖(_ : ℝ)‖)] using
            (integrable_one_add_norm (E := ℝ) (r := (2 : ℝ)) (by norm_num))
        exact (hint2.congr (Filter.Eventually.of_forall fun η => by simp [Real.norm_eq_abs])).const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)
      rw [hFgy_eq η]; exact hCdec hr ω ξ η
    have hinv := congrFun (hgy_cont.fourierInv_fourier_eq hgy_int hFgy_int) y2
    change gy y2 = _
    rw [← hinv, fourierInv_eq_eC]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    rw [hFgy_eq η]
  have hcont_hat : Continuous (Function.uncurry (fun ξ η : ℝ => H2D_hat ψ r_xh ω ξ η)) :=
    H2D_hat_continuous hψ_sm hψ_supp hr ω
  have hint_prod : Integrable (Function.uncurry (fun ξ η : ℝ =>
      eC (ξ * z0) * (eC (η * y2) * H2D_hat ψ r_xh ω ξ η))) (volume.prod volume) := by
    have h1 : Integrable (fun ξ : ℝ => (1 + |ξ|) ^ (-(2 : ℝ))) volume := by
      have hint2 : Integrable (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-(2 : ℝ))) volume := by
        simpa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖(_ : ℝ)‖)] using
          (integrable_one_add_norm (E := ℝ) (r := (2 : ℝ)) (by norm_num))
      exact hint2.congr (Filter.Eventually.of_forall fun ξ => by simp [Real.norm_eq_abs])
    have hdom : Integrable (fun p : ℝ × ℝ => (Cdec * (1 + |ω|) ^ 4) *
        ((1 + |p.1|) ^ (-(2 : ℝ)) * (1 + |p.2|) ^ (-(2 : ℝ)))) (volume.prod volume) :=
      (h1.mul_prod h1).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨ξ, η⟩ => ?_)
    · have hc1 : Continuous (fun p : ℝ × ℝ => eC (p.1 * z0)) := by dsimp [eC]; fun_prop
      have hc2 : Continuous (fun p : ℝ × ℝ => eC (p.2 * y2)) := by dsimp [eC]; fun_prop
      exact (hc1.mul (hc2.mul hcont_hat)).aestronglyMeasurable
    · simp only [Function.uncurry_apply_pair, norm_mul, norm_eC, one_mul]
      exact (hCdec hr ω ξ η).trans_eq (by ring)
  rw [hinv_z]
  simp_rw [hinv_y, ← integral_const_mul]
  rw [integral_integral_swap hint_prod]
  have houter := Measure.integral_comp_mul_left
    (fun η : ℝ => ∫ ξ : ℝ, eC (ξ * z0) * (eC (η * y2) * H2D_hat ψ r_xh ω ξ η)) (2 * Real.pi)⁻¹
  rw [inv_inv, abs_of_pos hpi, Complex.real_smul] at houter
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  rw [← inv_mul_cancel_left₀ hpi_ne (∫ η : ℝ, _), ← houter, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have hinner := Measure.integral_comp_mul_left
    (fun ξ : ℝ => eC (ξ * z0) * (eC ((2 * Real.pi)⁻¹ * u * y2) * H2D_hat ψ r_xh ω ξ ((2 * Real.pi)⁻¹ * u)))
    (2 * Real.pi * r_xh)⁻¹
  rw [inv_inv, abs_of_pos (mul_pos hpi hr0), Complex.real_smul] at hinner
  have hpir_ne : ((2 * Real.pi * r_xh : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hpi hr0).ne'
  rw [← inv_mul_cancel_left₀ hpir_ne (∫ ξ : ℝ, _), ← hinner, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hphase : eC ((2 * Real.pi * r_xh)⁻¹ * t * z0) * eC ((2 * Real.pi)⁻¹ * u * y2) =
      (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
        ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
        ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) := by
    rw [← eC_add]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hYX.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hu1_pos.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hu2_pos.ne'),
      ← Complex.exp_add, ← Complex.exp_add]
    dsimp [eC]
    congr 1
    rw [← Complex.ofReal_log hYX.le, ← Complex.ofReal_log hu1_pos.le, ← Complex.ofReal_log hu2_pos.le]
    have hy1_eq : y1 = Real.log u1 - Real.log (Y * X) := Real.log_div hu1_pos.ne' hYX.ne'
    have hy2_eq : y2 = Real.log u2 - Real.log (Y * X) := Real.log_div hu2_pos.ne' hYX.ne'
    dsimp only [z0]
    rw [hy1_eq, hy2_eq]
    push_cast
    field_simp [hpi.ne', hr0.ne']
    ring
  dsimp only [G2D_hat]
  rw [show t / (2 * Real.pi * r_xh) = (2 * Real.pi * r_xh)⁻¹ * t by ring,
    show u / (2 * Real.pi) = (2 * Real.pi)⁻¹ * u by ring]
  have hinv_eq : (((2 * Real.pi) ^ 2 * r_xh : ℝ) : ℂ)⁻¹ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((2 * Real.pi * r_xh : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp [hpi_ne, hr0.ne']
  rw [hinv_eq]
  linear_combination (H2D_hat ψ r_xh ω ((2 * Real.pi * r_xh)⁻¹ * t) ((2 * Real.pi)⁻¹ * u)) *
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((2 * Real.pi * r_xh : ℝ) : ℂ)⁻¹ * hphase
end GoldbachSubexp

namespace GoldbachSubexp
open Complex Real Finset MeasureTheory Filter Topology
theorem grh_goldbach : Goldbach.GRH :=
  fun q _ χ s hpos hlt hzero => New.zeros_on_line New.grh q χ s hpos hlt hzero
noncomputable def twistedArchCoeff {Q : ℕ} (χ : DirichletCharacter ℂ Q) (u : ℝ) (n : ℕ) : ℂ :=
  GoldbachSmoothing.twistedCoefficient χ n * (n : ℂ) ^ ((u : ℂ) * Complex.I)
private lemma twistedArchCoeff_zero {Q : ℕ} (χ : DirichletCharacter ℂ Q) (u : ℝ) :
    twistedArchCoeff χ u 0 = 0 := by
  simp [twistedArchCoeff, GoldbachSmoothing.twistedCoefficient_zero]
private lemma norm_twistedArchCoeff_le {Q : ℕ} (χ : DirichletCharacter ℂ Q) (u : ℝ) (n : ℕ) :
    ‖twistedArchCoeff χ u n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n = 0
  · subst hn; simp [twistedArchCoeff_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    dsimp [twistedArchCoeff, GoldbachSmoothing.twistedCoefficient]
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos,
      Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one]
    have hχ : ‖χ (n : ZMod Q)‖ ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod Q)
      · exact χ.norm_le_one _
      · rw [MulChar.map_nonunit χ hu, norm_zero]; exact zero_le_one
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hχ
private lemma LSeries_twistedArchCoeff_eq {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistedArchCoeff χ u) s = -logDeriv (DirichletCharacter.LFunction χ) (s - (u : ℂ) * Complex.I) := by
  have hs' : 1 < (s - (u : ℂ) * Complex.I).re := by simp [hs]
  rw [← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hs']
  unfold LSeries
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [LSeries.term, hn, ↓reduceIte, twistedArchCoeff]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg,
      mul_assoc, ← Complex.cpow_add _ _ hn_ne]
    congr 2; ring
private lemma summable_norm_twistedArchCoeff {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (u : ℝ) :
    Summable fun n => ‖LSeries.term (twistedArchCoeff χ u) (2 : ℂ) n‖ := by
  have hbase : Summable fun n => ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  refine hbase.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [LSeries.term, hn, ↓reduceIte, twistedArchCoeff, norm_div, norm_mul,
      Complex.norm_natCast_cpow_of_pos hn_pos, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, Real.rpow_zero, mul_one]
private lemma log_shift_bound {Q : ℕ} (hQ : 1 ≤ Q) (u t : ℝ) :
    Real.log (2 * (Q : ℝ) * (2 + |t|)) ≤
      Real.log (2 * (Q : ℝ) * (2 + |u|)) + Real.log (1 + |t + u|) := by
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have h1 : 2 + |t| ≤ (2 + |u|) * (1 + |t + u|) := by
    have htri : |t| ≤ |t + u| + |u| := by
      have := abs_add_le (t + u) (-u)
      simpa [add_neg_cancel_right, abs_neg] using this
    nlinarith [abs_nonneg u, abs_nonneg (t + u)]
  have h2 : 2 * (Q : ℝ) * (2 + |t|) ≤ (2 * (Q : ℝ) * (2 + |u|)) * (1 + |t + u|) := by
    nlinarith [abs_nonneg t, abs_nonneg u, abs_nonneg (t + u)]
  have hpos1 : 0 < 2 * (Q : ℝ) * (2 + |t|) := by positivity
  have hpos2 : 0 < 2 * (Q : ℝ) * (2 + |u|) := by positivity
  have hpos3 : 0 < 1 + |t + u| := by positivity
  calc Real.log (2 * (Q : ℝ) * (2 + |t|))
      ≤ Real.log ((2 * (Q : ℝ) * (2 + |u|)) * (1 + |t + u|)) := Real.log_le_log hpos1 h2
    _ = Real.log (2 * (Q : ℝ) * (2 + |u|)) + Real.log (1 + |t + u|) :=
        Real.log_mul hpos2.ne' hpos3.ne'
private lemma log_one_add_le_two_rpow {v : ℝ} (hv : 0 ≤ v) :
    Real.log (1 + v) ≤ 2 * (1 + v) ^ (1 / 2 : ℝ) := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + v) (by norm_num : (0 : ℝ) < 1 / 2)
  linarith
set_option maxHeartbeats 800000 in
theorem grh_twisted_vonMangoldt_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (X : ℕ) (_hX : 16 ≤ X) (u : ℝ),
      ‖∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n‖ ≤
        C * ((if χ = 1 then (X : ℝ) / (1 + |u|) else 0) +
          (X : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (Q : ℝ) * (2 + |u| + (X : ℝ))) ^ 2) := by
  obtain ⟨Cld, hCld_pos, hCld⟩ := Goldbach.norm_logDeriv_regularizedL_le
  let A : ℝ := 5 * Cld + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  refine ⟨100 * A + 100, by positivity, ?_⟩
  intro Q _ χ X hX u
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  let h : ℝ := (X : ℝ) ^ (3 / 4 : ℝ)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hXpos _
  have hh_le_X : h ≤ (X : ℝ) := by
    calc h = (X : ℝ) ^ (3 / 4 : ℝ) := rfl
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hXh_le : (X : ℝ) + h ≤ 2 * (X : ℝ) := by linarith
  have hsmooth : ‖(∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) -
      ∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n‖ ≤ h * Real.log (2 * (X : ℝ)) := by
    refine GoldbachSmoothing.norm_cutoff_sub_sharp (twistedArchCoeff χ u) X hh_pos
      (Real.log_nonneg (by linarith)) fun n hn => ?_
    refine (norm_twistedArchCoeff_le χ u n).trans ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (X : ℝ))]
    · exact (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (hn.trans hXh_le))
  have hAbs := summable_norm_twistedArchCoeff χ u
  have hvert0 := GoldbachSmoothing.cutoff_tsum_eq_vertical (twistedArchCoeff χ u)
    (twistedArchCoeff_zero χ u) hXpos hh_pos (σ := 2) (by norm_num) hAbs
  have hint0 := GoldbachSmoothing.integrable_LSeries_mul_kernel (twistedArchCoeff χ u)
    hXpos hh_pos (σ := 2) (by norm_num) hAbs
  let K : ℂ → ℂ := fun s => GoldbachSmoothing.kernel (X : ℝ) h (s + (u : ℂ) * Complex.I)
  let F : ℂ → ℂ := Goldbach.regularizedL χ
  let δ : ℂ := Goldbach.principalFlag χ
  let G : ℂ → ℂ := fun s => (-logDeriv F s + δ / (s - 1)) * K s
  let right : ℝ → ℂ := fun t =>
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) * K (2 + (t : ℂ) * Complex.I)
  have hshift_eq : (fun t : ℝ => LSeries (twistedArchCoeff χ u) (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      GoldbachSmoothing.kernel (X : ℝ) h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => right (t - u) := by
    funext t
    have hs : 1 < (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by simp
    rw [LSeries_twistedArchCoeff_eq χ u hs]
    dsimp only [right, K]
    have h1 : ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - (u : ℂ) * Complex.I =
        2 + ((t - u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I =
        2 + ((t - u : ℝ) : ℂ) * Complex.I + (u : ℂ) * Complex.I := by push_cast; ring
    exact congrArg₂ (· * ·)
      (congrArg (fun z => -logDeriv (DirichletCharacter.LFunction χ) z) h1)
      (congrArg (GoldbachSmoothing.kernel (X : ℝ) h) h2)
  have hRint : Integrable right volume := by
    rw [hshift_eq] at hint0
    have h := hint0.comp_add_right u
    simpa only [Function.comp_def, add_sub_cancel_right] using h
  have hAsum_eq : (∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, right t := by
    rw [hvert0]
    exact congrArg ((1 / (2 * Real.pi)) • ·)
      ((congrArg (fun f : ℝ → ℂ => ∫ t : ℝ, f t) hshift_eq).trans (integral_sub_right_eq_self right u))
  have hF_no_zero : ∀ s : ℂ, 3 / 4 ≤ s.re → F s ≠ 0 := by
    intro s hs hzero
    have hline := Goldbach.regularizedL_zero_line χ grh_goldbach (by linarith : 0 < s.re) hzero
    linarith
  have hlog_bound : ∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 2 →
      ‖-logDeriv F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        5 * Cld * Real.log (2 * (Q : ℝ) * (2 + |t|)) := by
    intro σ t hσlo hσhi
    have hsep : ∀ ρ : ℂ, 0 < ρ.re → F ρ = 0 → (1 / 4 : ℝ) ≤ ‖(⟨σ, t⟩ : ℂ) - ρ‖ := by
      intro ρ hρ hFz
      have hre := Goldbach.regularizedL_zero_line χ grh_goldbach hρ hFz
      have h1 : 1 / 4 ≤ ((⟨σ, t⟩ : ℂ) - ρ).re := by simp [hre]; linarith
      exact h1.trans (Complex.re_le_norm _)
    have h1 := hCld Q χ t σ (1 / 4) (by linarith) hσhi (by norm_num) hsep
    have hmk : (⟨σ, t⟩ : ℂ) = (σ : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hmk] at h1
    rw [norm_neg]
    calc ‖logDeriv F ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ Cld * Real.log (2 * (Q : ℝ) * (2 + |t|)) * (1 + (1 / 4 : ℝ)⁻¹) := h1
      _ = 5 * Cld * Real.log (2 * (Q : ℝ) * (2 + |t|)) := by ring
  have hG_pole_bound : ∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → (σ = 3 / 4 ∨ 1 ≤ |t|) →
      ‖-logDeriv F ((σ : ℂ) + (t : ℂ) * Complex.I) + δ / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤
        A * Real.log (2 * (Q : ℝ) * (2 + |t|)) := by
    intro σ t hσlo hσhi hdist
    have hδ : ‖δ‖ ≤ 1 := by
      dsimp [δ, Goldbach.principalFlag]; split_ifs <;> simp
    have hden : (1 / 4 : ℝ) ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
      rcases hdist with rfl | ht1
      · have h1 : (1 / 4 : ℝ) ≤ |((((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1).re| := by
          simp; norm_num
        exact h1.trans (Complex.abs_re_le_norm _)
      · have h1 : 1 ≤ |(((σ : ℂ) + (t : ℂ) * Complex.I) - 1).im| := by simpa using ht1
        exact (by linarith : (1 / 4 : ℝ) ≤ 1).trans (h1.trans (Complex.abs_im_le_norm _))
    have hpole : ‖δ / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ 4 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      linarith
    have hlog1 : (1 : ℝ) ≤ Real.log (2 * (Q : ℝ) * (2 + |t|)) := by
      have h4 : Real.exp 1 ≤ 2 * (Q : ℝ) * (2 + |t|) := by
        have he := Real.exp_one_lt_d9
        have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        nlinarith [abs_nonneg t]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h4
    calc ‖-logDeriv F ((σ : ℂ) + (t : ℂ) * Complex.I) + δ / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖
        ≤ ‖-logDeriv F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖δ / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ := norm_add_le _ _
      _ ≤ 5 * Cld * Real.log (2 * (Q : ℝ) * (2 + |t|)) + 4 := add_le_add (hlog_bound σ t hσlo hσhi) hpole
      _ ≤ 5 * Cld * Real.log (2 * (Q : ℝ) * (2 + |t|)) + 4 * Real.log (2 * (Q : ℝ) * (2 + |t|)) := by
          linarith
      _ = A * Real.log (2 * (Q : ℝ) * (2 + |t|)) := by dsimp [A]; ring
  let lo : ℕ → ℝ := fun n => -((n : ℝ) + |u| + 2)
  let up : ℕ → ℝ := fun n => (n : ℝ) + |u| + 2
  have hLoLim : Tendsto lo atTop atBot := by
    simpa only [lo, Function.comp_def] using tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hUpLim : Tendsto up atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  have hRight : ∀ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) = right t := by
    intro t
    let s : ℂ := 2 + (t : ℂ) * Complex.I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hsr; norm_num at hsr
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne) (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s = (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [Goldbach.logDeriv_regularizedL_eq χ hne hLne]; ring
  let Llog : ℝ := Real.log (2 * (Q : ℝ) * (2 + |u| + (X : ℝ)))
  have hLlog_ge1 : (1 : ℝ) ≤ Llog := by
    have h4 : Real.exp 1 ≤ 2 * (Q : ℝ) * (2 + |u| + (X : ℝ)) := by
      have he := Real.exp_one_lt_d9
      have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      nlinarith [abs_nonneg u]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h4
  have hLlog_pos : 0 < Llog := by linarith
  let w : ℝ → ℝ := fun v =>
    if |v| ≤ (X : ℝ) then 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|)
    else 8 * (X : ℝ) * (Llog + 2 * (1 + |v|) ^ (1 / 2 : ℝ)) / v ^ 2
  have hLeftPoint : ∀ t : ℝ, ‖G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ A * w (t + u) := by
    intro t
    have hG1 := hG_pole_bound (3 / 4) t le_rfl (by norm_num) (Or.inl rfl)
    have hsre : (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I).re = 3 / 4 := by simp
    have hsim : (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I).im = t + u := by simp
    dsimp only [G, K]
    rw [norm_mul]
    by_cases htu : |t + u| ≤ (X : ℝ)
    · have hK := GoldbachSmoothing.norm_kernel_le hXpos hh_pos (by rw [hsre]; norm_num)
      rw [hsre] at hK
      have hnorm_s : (3 / 4 + |t + u|) / 2 ≤ ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I‖ := by
        have h1 : (3 / 4 : ℝ) ≤ ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I‖ := by
          have := Complex.re_le_norm (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)
          rwa [hsre] at this
        have h2 : |t + u| ≤ ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)
          rwa [hsim] at this
        linarith
      have h2pow : ((X : ℝ) + h) ^ (3 / 4 : ℝ) ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
        calc ((X : ℝ) + h) ^ (3 / 4 : ℝ) ≤ (2 * (X : ℝ)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hXh_le (by norm_num)
          _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hXpos.le
          _ ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
              have h2le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              rw [Real.rpow_one] at h2le
              exact mul_le_mul_of_nonneg_right h2le (by positivity)
      have hK_le : ‖GoldbachSmoothing.kernel (X : ℝ) h (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤
          4 * (X : ℝ) ^ (3 / 4 : ℝ) / (3 / 4 + |t + u|) := by
        refine hK.trans ?_
        calc ((X : ℝ) + h) ^ (3 / 4 : ℝ) / ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I‖
            ≤ (2 * (X : ℝ) ^ (3 / 4 : ℝ)) / ((3 / 4 + |t + u|) / 2) :=
              div_le_div₀ (by positivity) h2pow (by positivity) hnorm_s
          _ = 4 * (X : ℝ) ^ (3 / 4 : ℝ) / (3 / 4 + |t + u|) := by
              field_simp; ring
      have hlog_le : Real.log (2 * (Q : ℝ) * (2 + |t|)) ≤ Llog := by
        refine Real.log_le_log (by positivity) ?_
        have htri : |t| ≤ |t + u| + |u| := by
          have := abs_add_le (t + u) (-u); simpa [add_neg_cancel_right, abs_neg] using this
        nlinarith [hQpos]
      dsimp only [w]
      rw [if_pos htu]
      calc ‖-logDeriv F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
              δ / (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)‖ *
            ‖GoldbachSmoothing.kernel (X : ℝ) h (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖
          ≤ (A * Llog) * (4 * (X : ℝ) ^ (3 / 4 : ℝ) / (3 / 4 + |t + u|)) :=
            mul_le_mul (hG1.trans (mul_le_mul_of_nonneg_left hlog_le hA_pos.le)) hK_le (norm_nonneg _) (by positivity)
        _ = A * (4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |t + u|)) := by ring
    · push Not at htu
      have hK := GoldbachSmoothing.norm_kernel_le_tail hXpos hh_pos
        (s := ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)
      rw [hsre] at hK
      have hnum : ((X : ℝ) + h) ^ ((3 / 4 : ℝ) + 1) + (X : ℝ) ^ ((3 / 4 : ℝ) + 1) ≤
          8 * (X : ℝ) * h := by
        have h1 : ((X : ℝ) + h) ^ (7 / 4 : ℝ) ≤ (2 * (X : ℝ)) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hXh_le (by norm_num)
        have h2 : (2 * (X : ℝ)) ^ (7 / 4 : ℝ) = (2 : ℝ) ^ (7 / 4 : ℝ) * ((X : ℝ) * h) := by
          rw [Real.mul_rpow (by norm_num) hXpos.le]
          congr 1
          dsimp [h]
          rw [← Real.rpow_one_add' hXpos.le (by norm_num : (1 : ℝ) + 3 / 4 ≠ 0)]
          norm_num
        have h2pow : (2 : ℝ) ^ (7 / 4 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (7 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        have hX74 : (X : ℝ) ^ (7 / 4 : ℝ) = (X : ℝ) * h := by
          dsimp [h]
          rw [← Real.rpow_one_add' hXpos.le (by norm_num : (1 : ℝ) + 3 / 4 ≠ 0)]
          norm_num
        have hexp : (3 / 4 : ℝ) + 1 = 7 / 4 := by norm_num
        rw [hexp, hX74]
        rw [h2] at h1
        nlinarith [mul_pos hXpos hh_pos]
      have hden1 : |t + u| ≤ ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)
        rwa [hsim] at this
      have hden2 : |t + u| ≤ ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I + 1‖ := by
        have := Complex.abs_im_le_norm (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I + 1)
        simpa [hsim] using this
      have hv_pos : 0 < |t + u| := lt_trans hXpos htu
      have hden : h * (t + u) ^ 2 ≤
          h * ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I‖ *
            ‖((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I + 1‖ := by
        rw [← sq_abs (t + u), sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hden1 hden2 hv_pos.le (norm_nonneg _)) hh_pos.le
      have hK_le : ‖GoldbachSmoothing.kernel (X : ℝ) h (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤
          8 * (X : ℝ) / (t + u) ^ 2 := by
        refine hK.trans ?_
        calc _ ≤ (8 * (X : ℝ) * h) / (h * (t + u) ^ 2) :=
              div_le_div₀ (by positivity) hnum (mul_pos hh_pos (sq_pos_of_ne_zero (abs_pos.mp hv_pos))) hden
          _ = 8 * (X : ℝ) / (t + u) ^ 2 := by field_simp [hh_pos.ne']
      have hlog_le : Real.log (2 * (Q : ℝ) * (2 + |t|)) ≤ Llog + 2 * (1 + |t + u|) ^ (1 / 2 : ℝ) := by
        have h1 := log_shift_bound hQ1 u t
        have h2 : Real.log (2 * (Q : ℝ) * (2 + |u|)) ≤ Llog := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [hQpos, hXpos]
        have h3 := log_one_add_le_two_rpow (abs_nonneg (t + u))
        linarith
      dsimp only [w]
      rw [if_neg (not_le.mpr htu)]
      calc _ ≤ (A * (Llog + 2 * (1 + |t + u|) ^ (1 / 2 : ℝ))) * (8 * (X : ℝ) / (t + u) ^ 2) :=
            mul_le_mul (hG1.trans (mul_le_mul_of_nonneg_left hlog_le hA_pos.le)) hK_le (norm_nonneg _) (by positivity)
        _ = A * (8 * (X : ℝ) * (Llog + 2 * (1 + |t + u|) ^ (1 / 2 : ℝ)) / (t + u) ^ 2) := by ring
  have hw_int_bound : Integrable w volume ∧ ∫ v : ℝ, w v ≤ 80 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := by
    let w1 : ℝ → ℝ := Set.indicator (Set.Icc (-(X : ℝ)) (X : ℝ))
      (fun v => 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|))
    let w2 : ℝ → ℝ := Set.indicator (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ
      (fun v => 8 * (X : ℝ) * (Llog + 2 * (1 + |v|) ^ (1 / 2 : ℝ)) / v ^ 2)
    have hw_eq : w = fun v => w1 v + w2 v := by
      funext v
      dsimp only [w, w1, w2]
      by_cases hv : |v| ≤ (X : ℝ)
      · have hmem : v ∈ Set.Icc (-(X : ℝ)) (X : ℝ) := abs_le.mp hv
        rw [if_pos hv, Set.indicator_of_mem hmem, Set.indicator_of_notMem (by simp [hmem]), add_zero]
      · have hnmem : v ∉ Set.Icc (-(X : ℝ)) (X : ℝ) := fun hm => hv (abs_le.mpr hm)
        rw [if_neg hv, Set.indicator_of_notMem hnmem, Set.indicator_of_mem (by simpa using hnmem), zero_add]
    have hw1_int : Integrable w1 volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine Continuous.continuousOn ?_
      exact continuous_const.div (continuous_const.add continuous_abs) fun v => (by positivity : (0 : ℝ) < 3 / 4 + |v|).ne'
    have hw1_val : ∫ v : ℝ, w1 v ≤ 16 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := by
      rw [integral_indicator measurableSet_Icc]
      have hsymm : ∫ v in Set.Icc (-(X : ℝ)) (X : ℝ), 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|) =
          2 * ∫ v in Set.Icc (0 : ℝ) (X : ℝ), 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + v) := by
        have hIcc : Set.Icc (-(X : ℝ)) (X : ℝ) = Set.Ico (-(X : ℝ)) 0 ∪ Set.Icc 0 (X : ℝ) := by
          ext v; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]; constructor
          · rintro ⟨h1, h2⟩; by_cases hv : v < 0; exact Or.inl ⟨h1, hv⟩; exact Or.inr ⟨by linarith, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        have hdisj : Disjoint (Set.Ico (-(X : ℝ)) 0) (Set.Icc 0 (X : ℝ)) := by
          rw [Set.disjoint_left]; intro v h1 h2; linarith [h1.2, h2.1]
        have hint : IntegrableOn (fun v : ℝ => 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|))
            (Set.Icc (-(X : ℝ)) (X : ℝ)) := by
          exact ContinuousOn.integrableOn_compact isCompact_Icc
            (Continuous.continuousOn (continuous_const.div (continuous_const.add continuous_abs) fun v => (by positivity : (0 : ℝ) < 3 / 4 + |v|).ne'))
        rw [hIcc, setIntegral_union hdisj measurableSet_Icc
          (hint.mono_set (by rw [hIcc]; exact Set.subset_union_left))
          (hint.mono_set (by rw [hIcc]; exact Set.subset_union_right))]
        have hneg_eq : ∫ v in Set.Ico (-(X : ℝ)) 0, 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|) =
            ∫ v in Set.Icc (0 : ℝ) (X : ℝ), 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + v) := by
          have h1 : ∫ v in Set.Ico (-(X : ℝ)) 0, 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|) =
              ∫ v in Set.Icc (-(X : ℝ)) 0, 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|) :=
            setIntegral_congr_set Ico_ae_eq_Icc
          rw [h1]
          have hme : MeasurableEmbedding (fun v : ℝ => -v) := (Homeomorph.neg ℝ).measurableEmbedding
          have hpre : (fun v : ℝ => -v) ⁻¹' Set.Icc (-(X : ℝ)) 0 = Set.Icc 0 (X : ℝ) := by
            ext v; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
          conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
          rw [hme.setIntegral_map, hpre]
          refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
          rw [abs_neg, abs_of_nonneg hv.1]
        have hpos_eq : ∫ v in Set.Icc (0 : ℝ) (X : ℝ), 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + |v|) =
            ∫ v in Set.Icc (0 : ℝ) (X : ℝ), 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + v) :=
          setIntegral_congr_fun measurableSet_Icc fun v hv => by rw [abs_of_nonneg hv.1]
        rw [hneg_eq, hpos_eq]; ring
      rw [hsymm]
      have hlog_int : ∫ v in Set.Icc (0 : ℝ) (X : ℝ), (1 : ℝ) / (3 / 4 + v) ≤ 2 * Llog := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hXpos.le]
        have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (X : ℝ),
            HasDerivAt (fun t : ℝ => Real.log (3 / 4 + t)) (1 / (3 / 4 + v)) v := by
          intro v hv
          rw [Set.uIcc_of_le hXpos.le] at hv
          have hpos : 0 < 3 / 4 + v := by linarith [hv.1]
          simpa [one_div] using ((hasDerivAt_id v).const_add (3 / 4 : ℝ)).log hpos.ne'
        have hint : IntervalIntegrable (fun v : ℝ => (1 : ℝ) / (3 / 4 + v)) volume 0 (X : ℝ) :=
          ContinuousOn.intervalIntegrable fun v hv => by
            rw [Set.uIcc_of_le hXpos.le] at hv
            exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
              (by linarith [hv.1] : (0 : ℝ) < 3 / 4 + v).ne').continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero]
        have hlog_num : Real.log (3 / 4 + (X : ℝ)) - Real.log (3 / 4) =
            Real.log ((3 / 4 + (X : ℝ)) / (3 / 4)) := (Real.log_div (by positivity) (by norm_num)).symm
        rw [hlog_num]
        have hle : (3 / 4 + (X : ℝ)) / (3 / 4) ≤ 2 * (Q : ℝ) * (2 + |u| + (X : ℝ)) := by
          have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
          nlinarith [abs_nonneg u]
        exact (Real.log_le_log (by positivity) hle).trans (by linarith)
      have hpull : ∫ v in Set.Icc (0 : ℝ) (X : ℝ), 4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog / (3 / 4 + v) =
          (4 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog) * ∫ v in Set.Icc (0 : ℝ) (X : ℝ), (1 : ℝ) / (3 / 4 + v) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun v _ => by ring
      rw [hpull]
      nlinarith [mul_pos (Real.rpow_pos_of_pos hXpos (3 / 4 : ℝ)) hLlog_pos]
    have hw2_dom : ∀ v : ℝ, w2 v ≤
        Set.indicator (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ (fun v => 32 * (X : ℝ) * Llog * |v| ^ (-(3 / 2 : ℝ))) v := by
      intro v
      dsimp only [w2]
      by_cases hv : v ∈ (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
        have habs : (X : ℝ) < |v| := by
          by_contra hle; push Not at hle; exact hv (abs_le.mp hle)
        have hv1 : 1 ≤ |v| := by linarith
        have hv0 : 0 < |v| := by linarith
        have h1v : (1 + |v|) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) := by
          calc (1 + |v|) ^ (1 / 2 : ℝ) ≤ ((9 / 4 : ℝ) * |v|) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            _ = (9 / 4 : ℝ) ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hv0.le
            _ = (3 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) := by
                congr 1
                rw [← Real.sqrt_eq_rpow]
                have : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
                rw [this, Real.sqrt_sq (by norm_num)]
        have hL_le : Llog + 2 * (1 + |v|) ^ (1 / 2 : ℝ) ≤ 4 * Llog * |v| ^ (1 / 2 : ℝ) := by
          have hv12 : 1 ≤ |v| ^ (1 / 2 : ℝ) := Real.one_le_rpow hv1 (by norm_num)
          nlinarith
        have hvsq : v ^ 2 = |v| ^ (2 : ℝ) := by rw [← sq_abs v, Real.rpow_two]
        rw [hvsq]
        have hrpow : |v| ^ (1 / 2 : ℝ) / |v| ^ (2 : ℝ) = |v| ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_sub hv0]; norm_num
        calc 8 * (X : ℝ) * (Llog + 2 * (1 + |v|) ^ (1 / 2 : ℝ)) / |v| ^ (2 : ℝ)
            ≤ 8 * (X : ℝ) * (4 * Llog * |v| ^ (1 / 2 : ℝ)) / |v| ^ (2 : ℝ) := by gcongr
          _ = 32 * (X : ℝ) * Llog * (|v| ^ (1 / 2 : ℝ) / |v| ^ (2 : ℝ)) := by ring
          _ = 32 * (X : ℝ) * Llog * |v| ^ (-(3 / 2 : ℝ)) := by rw [hrpow]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
    have hpow_int : IntegrableOn (fun v : ℝ => |v| ^ (-(3 / 2 : ℝ))) (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ volume ∧
        ∫ v in (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ, |v| ^ (-(3 / 2 : ℝ)) = 4 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hcompl : (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ = Set.Iio (-(X : ℝ)) ∪ Set.Ioi (X : ℝ) := by
        ext v; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        constructor
        · intro h; push Not at h; by_cases hv : -(X : ℝ) ≤ v; exact Or.inr (h hv); exact Or.inl (lt_of_not_ge hv)
        · rintro (h | h) ⟨h1, h2⟩ <;> linarith
      have hdisj : Disjoint (Set.Iio (-(X : ℝ))) (Set.Ioi (X : ℝ)) := by
        rw [Set.disjoint_left]; intro v h1 h2; linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
      have hIoi_int : IntegrableOn (fun v : ℝ => |v| ^ (-(3 / 2 : ℝ))) (Set.Ioi (X : ℝ)) volume := by
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hXpos).congr_fun
          (fun v hv => by rw [abs_of_pos (hXpos.trans hv)]) measurableSet_Ioi
      have hIoi_val : ∫ v in Set.Ioi (X : ℝ), |v| ^ (-(3 / 2 : ℝ)) = 2 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv => by rw [abs_of_pos (hXpos.trans hv)]),
          integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hXpos]
        norm_num; ring
      have hIio_int : IntegrableOn (fun v : ℝ => |v| ^ (-(3 / 2 : ℝ))) (Set.Iio (-(X : ℝ))) volume := by
        have hme : MeasurableEmbedding (fun v : ℝ => -v) := (Homeomorph.neg ℝ).measurableEmbedding
        have hpre : (fun v : ℝ => -v) ⁻¹' Set.Iio (-(X : ℝ)) = Set.Ioi (X : ℝ) := by
          ext v; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
        rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ),
          Measure.restrict_map hme.measurable measurableSet_Iio, hme.integrable_map_iff, hpre]
        exact hIoi_int.congr_fun (fun v _ => by simp [abs_neg]) measurableSet_Ioi
      have hIio_val : ∫ v in Set.Iio (-(X : ℝ)), |v| ^ (-(3 / 2 : ℝ)) = 2 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hme : MeasurableEmbedding (fun v : ℝ => -v) := (Homeomorph.neg ℝ).measurableEmbedding
        have hpre : (fun v : ℝ => -v) ⁻¹' Set.Iio (-(X : ℝ)) = Set.Ioi (X : ℝ) := by
          ext v; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
        conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
        rw [hme.setIntegral_map, hpre]
        simpa [abs_neg] using hIoi_val
      rw [hcompl]
      refine ⟨hIio_int.union hIoi_int, ?_⟩
      rw [setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int, hIio_val, hIoi_val]; ring
    have hw2_int : Integrable w2 volume := by
      have hdom_int : Integrable (Set.indicator (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ
          (fun v : ℝ => 32 * (X : ℝ) * Llog * |v| ^ (-(3 / 2 : ℝ)))) volume := by
        rw [integrable_indicator_iff measurableSet_Icc.compl]
        exact hpow_int.1.const_mul _
      refine hdom_int.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        refine Measurable.indicator ?_ measurableSet_Icc.compl
        exact (measurable_const.mul (measurable_const.add
          (measurable_const.mul ((measurable_const.add (measurable_id : Measurable (fun v : ℝ => v)).abs).pow_const _)))).div ((measurable_id : Measurable (fun v : ℝ => v)).pow_const 2)
      · have hw2_nn : 0 ≤ w2 v := by
          dsimp only [w2]; by_cases hv : v ∈ (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ
          · rw [Set.indicator_of_mem hv]; positivity
          · rw [Set.indicator_of_notMem hv]
        rw [Real.norm_of_nonneg hw2_nn]; exact hw2_dom v
    have hw2_val : ∫ v : ℝ, w2 v ≤ 64 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := by
      have hdom_int : Integrable (Set.indicator (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ
          (fun v : ℝ => 32 * (X : ℝ) * Llog * |v| ^ (-(3 / 2 : ℝ)))) volume := by
        rw [integrable_indicator_iff measurableSet_Icc.compl]
        exact hpow_int.1.const_mul _
      have h1 : ∫ v : ℝ, w2 v ≤
          ∫ v : ℝ, Set.indicator (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ
            (fun v : ℝ => 32 * (X : ℝ) * Llog * |v| ^ (-(3 / 2 : ℝ))) v :=
        integral_mono hw2_int hdom_int hw2_dom
      have h2 : ∫ v : ℝ, Set.indicator (Set.Icc (-(X : ℝ)) (X : ℝ))ᶜ
            (fun v : ℝ => 32 * (X : ℝ) * Llog * |v| ^ (-(3 / 2 : ℝ))) v =
          32 * (X : ℝ) * Llog * (4 * (X : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [integral_indicator measurableSet_Icc.compl, integral_const_mul, hpow_int.2]
      rw [h2] at h1
      have hX_pow : (X : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) = (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hXpos.le (by norm_num : (1 : ℝ) + -(1 / 2 : ℝ) ≠ 0)]; norm_num
      have hX12_le : 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
        have h16_4 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
          have : (2 : ℝ) ^ (4 : ℝ) ≤ (X : ℝ) := by norm_num; exact hX
          calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
        calc 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h16_4 (by positivity)
          _ = (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      have hL_sq : Llog ≤ Llog ^ 2 := by nlinarith
      calc ∫ v : ℝ, w2 v ≤ 32 * (X : ℝ) * Llog * (4 * (X : ℝ) ^ (-(1 / 2 : ℝ))) := h1
        _ = 64 * (2 * ((X : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)))) * Llog := by ring
        _ = 64 * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * Llog := by rw [hX_pow]
        _ ≤ 64 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog := by gcongr
        _ ≤ 64 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := by gcongr
    rw [hw_eq]
    refine ⟨hw1_int.add hw2_int, ?_⟩
    rw [integral_add hw1_int hw2_int]
    linarith
  let Lbound : ℝ := 80 * A * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2
  have hLeftBound : ∀ n : ℕ, ‖∫ t : ℝ in lo n..up n, G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Lbound := by
    intro n
    have hcontG : Continuous (fun t : ℝ => G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      have hline : Continuous (fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hFcont : Continuous (fun t : ℝ => -logDeriv F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          δ / (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)) := by
        refine Continuous.add ?_ ?_
        · apply continuous_iff_continuousAt.mpr; intro t
          have hFat : AnalyticAt ℂ F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
            Goldbach.analytic_regularizedL χ _ (Set.mem_univ _)
          have hnz := hF_no_zero (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp)
          have hld : ContinuousAt (fun z => -logDeriv F z) (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
            ((hFat.deriv.continuousAt.div hFat.continuousAt hnz).neg).congr
              (Filter.Eventually.of_forall fun z => by simp only [Pi.neg_apply, Pi.div_apply, logDeriv_apply])
          exact ContinuousAt.comp (g := fun z => -logDeriv F z)
            (f := fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) hld hline.continuousAt
        · have hsub : Continuous (fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) :=
            hline.sub (continuous_const (y := (1 : ℂ)))
          have hne : ∀ t : ℝ, ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1 ≠ 0 := fun t h0 => by
            have hre := congrArg Complex.re h0
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
              Complex.ofReal_im, neg_zero, add_zero, Complex.one_re, Complex.zero_re] at hre
            norm_num at hre
          exact (continuous_const (y := δ)).div hsub hne
      have hKcont : Continuous (fun t : ℝ => K (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
        apply continuous_iff_continuousAt.mpr; intro t
        have hka := (GoldbachSmoothing.kernel_analytic hXpos hh_pos
          (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) (by simp)).continuousAt
        exact ContinuousAt.comp (g := GoldbachSmoothing.kernel (X : ℝ) h)
          (f := fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)
          hka (hline.add continuous_const).continuousAt
      exact hFcont.mul hKcont
    have hshift_int : Integrable (fun t : ℝ => A * w (t + u)) volume :=
      (hw_int_bound.1.comp_add_right u).const_mul A
    have hIntG : Integrable (fun t : ℝ => G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
      hshift_int.mono' hcontG.aestronglyMeasurable (Filter.Eventually.of_forall hLeftPoint)
    calc ‖∫ t : ℝ in lo n..up n, G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∫ t in Set.uIoc (lo n) (up n), ‖G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ t : ℝ, ‖G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
          setIntegral_le_integral hIntG.norm (ae_of_all _ fun _ => norm_nonneg _)
      _ ≤ ∫ t : ℝ, A * w (t + u) := integral_mono hIntG.norm hshift_int hLeftPoint
      _ = A * ∫ t : ℝ, w (t + u) := integral_const_mul A _
      _ = A * ∫ v : ℝ, w v := by rw [integral_add_right_eq_self]
      _ ≤ A * (80 * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2) := mul_le_mul_of_nonneg_left hw_int_bound.2 hA_pos.le
      _ = Lbound := by dsimp [Lbound]; ring
  let horiz : ℝ → ℂ := fun y => ∫ σ : ℝ in (3 / 4 : ℝ)..(2 : ℝ), G ((σ : ℂ) + (y : ℂ) * Complex.I)
  have hHoriz_bound : ∀ y : ℝ, |u| + 2 ≤ |y| →
      ‖horiz y‖ ≤ 20 * A * ((X : ℝ) ^ 3 / h) * Real.log (2 * (Q : ℝ) * (2 + |y|)) / (|y| - |u|) ^ 2 := by
    intro y hy
    have hy1 : 1 ≤ |y| := by linarith [abs_nonneg u]
    have hdiff_pos : 0 < |y| - |u| := by linarith
    have hyu : |y| - |u| ≤ |y + u| := by
      have := abs_sub_abs_le_abs_sub y (-u); simpa [abs_neg] using this
    have hpt : ∀ σ ∈ Set.uIoc (3 / 4 : ℝ) 2,
        ‖G ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          A * Real.log (2 * (Q : ℝ) * (2 + |y|)) * ((16 * (X : ℝ) ^ 3 / h) / (|y| - |u|) ^ 2) := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      have hG1 := hG_pole_bound σ y hσ.1.le hσ.2 (Or.inr hy1)
      have hK := GoldbachSmoothing.norm_kernel_le_tail hXpos hh_pos
        (s := (σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I)
      have hsre : ((σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I).re = σ := by simp
      have hsim : ((σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I).im = y + u := by simp
      rw [hsre] at hK
      have hnum : ((X : ℝ) + h) ^ (σ + 1) + (X : ℝ) ^ (σ + 1) ≤ 16 * (X : ℝ) ^ 3 := by
        have h1 : ((X : ℝ) + h) ^ (σ + 1) ≤ (2 * (X : ℝ)) ^ (3 : ℝ) := by
          calc ((X : ℝ) + h) ^ (σ + 1) ≤ (2 * (X : ℝ)) ^ (σ + 1) :=
                Real.rpow_le_rpow (by positivity) hXh_le (by linarith [hσ.1])
            _ ≤ (2 * (X : ℝ)) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
        have h2 : (X : ℝ) ^ (σ + 1) ≤ (2 * (X : ℝ)) ^ (3 : ℝ) := by
          calc (X : ℝ) ^ (σ + 1) ≤ (2 * (X : ℝ)) ^ (σ + 1) :=
                Real.rpow_le_rpow hXpos.le (by linarith) (by linarith [hσ.1])
            _ ≤ (2 * (X : ℝ)) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
        have h3 : (2 * (X : ℝ)) ^ (3 : ℝ) = 8 * (X : ℝ) ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [h3] at h1 h2
        linarith
      have hden1 : |y| - |u| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I‖ :=
        hyu.trans (by have := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I); rwa [hsim] at this)
      have hden2 : |y| - |u| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I + 1‖ :=
        hyu.trans (by have := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I + 1); simpa [hsim] using this)
      have hden : h * (|y| - |u|) ^ 2 ≤
          h * ‖(σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I‖ *
            ‖(σ : ℂ) + (y : ℂ) * Complex.I + (u : ℂ) * Complex.I + 1‖ := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hden1 hden2 hdiff_pos.le (norm_nonneg _)) hh_pos.le
      have hK_le : ‖K ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (16 * (X : ℝ) ^ 3 / h) / (|y| - |u|) ^ 2 := by
        refine hK.trans ?_
        calc _ ≤ (16 * (X : ℝ) ^ 3) / (h * (|y| - |u|) ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (16 * (X : ℝ) ^ 3 / h) / (|y| - |u|) ^ 2 := by rw [div_div]
      dsimp only [G]
      rw [norm_mul]
      have hG1_nn : 0 ≤ A * Real.log (2 * (Q : ℝ) * (2 + |y|)) := by
        have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        exact mul_nonneg hA_pos.le (Real.log_nonneg (by nlinarith [abs_nonneg y]))
      exact mul_le_mul hG1 hK_le (norm_nonneg _) hG1_nn
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    dsimp only [horiz]
    refine hint.trans_eq ?_
    rw [show |(2 : ℝ) - 3 / 4| = 5 / 4 by norm_num]
    ring
  have hHoriz_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun n : ℕ => horiz (sgn * ((n : ℝ) + |u| + 2))) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm (a := fun n : ℕ =>
        (40 * A * ((X : ℝ) ^ 3 / h) * (2 * (Q : ℝ) * (|u| + 4)) ^ (1 / 2 : ℝ)) * (1 / ((n : ℝ) + 2)))
      (fun n => ?_) ?_
    · have habs : |sgn * ((n : ℝ) + |u| + 2)| = (n : ℝ) + |u| + 2 := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos (by positivity)]
      have hge : |u| + 2 ≤ |sgn * ((n : ℝ) + |u| + 2)| := by rw [habs]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hb := hHoriz_bound _ hge
      rw [habs] at hb
      have hsub : (n : ℝ) + |u| + 2 - |u| = (n : ℝ) + 2 := by ring
      rw [hsub] at hb
      have hlog_le : Real.log (2 * (Q : ℝ) * (2 + ((n : ℝ) + |u| + 2))) ≤
          2 * (2 * (Q : ℝ) * (2 + ((n : ℝ) + |u| + 2))) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ) * (2 + ((n : ℝ) + |u| + 2)))
          (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have hlin : 2 + ((n : ℝ) + |u| + 2) ≤ (|u| + 4) * ((n : ℝ) + 2) := by
        nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) n]
      have hsqrt_le : (2 * (Q : ℝ) * (2 + ((n : ℝ) + |u| + 2))) ^ (1 / 2 : ℝ) ≤
          (2 * (Q : ℝ) * (|u| + 4)) ^ (1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
        calc _ ≤ (2 * (Q : ℝ) * ((|u| + 4) * ((n : ℝ) + 2))) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by nlinarith [hQpos]) (by norm_num)
          _ = (2 * (Q : ℝ) * (|u| + 4) * ((n : ℝ) + 2)) ^ (1 / 2 : ℝ) := by congr 1; ring
          _ = _ := Real.mul_rpow (by positivity) (by positivity)
      have hdiv_le : ((n : ℝ) + 2) ^ (1 / 2 : ℝ) / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 2) := by
        have hpos : 0 < (n : ℝ) + 2 := by positivity
        rw [div_le_div_iff₀ (by positivity) hpos]
        have h1 : ((n : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (n : ℝ) + 2 := by
          calc ((n : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ ((n : ℝ) + 2) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
            _ = (n : ℝ) + 2 := Real.rpow_one _
        nlinarith
      refine hb.trans ?_
      have hC : 0 ≤ 20 * A * ((X : ℝ) ^ 3 / h) := by positivity
      calc 20 * A * ((X : ℝ) ^ 3 / h) * Real.log (2 * (Q : ℝ) * (2 + ((n : ℝ) + |u| + 2))) / ((n : ℝ) + 2) ^ 2
          ≤ 20 * A * ((X : ℝ) ^ 3 / h) *
              (2 * ((2 * (Q : ℝ) * (|u| + 4)) ^ (1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (1 / 2 : ℝ))) / ((n : ℝ) + 2) ^ 2 := by
            gcongr; exact hlog_le.trans (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
        _ = (40 * A * ((X : ℝ) ^ 3 / h) * (2 * (Q : ℝ) * (|u| + 4)) ^ (1 / 2 : ℝ)) *
              (((n : ℝ) + 2) ^ (1 / 2 : ℝ) / ((n : ℝ) + 2) ^ 2) := by ring
        _ ≤ (40 * A * ((X : ℝ) ^ 3 / h) * (2 * (Q : ℝ) * (|u| + 4)) ^ (1 / 2 : ℝ)) *
              (1 / ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    · have htend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [mul_zero] using (tendsto_const_nhds (x := 40 * A * ((X : ℝ) ^ 3 / h) *
        (2 * (Q : ℝ) * (|u| + 4)) ^ (1 / 2 : ℝ))).mul htend
  have hHorizLo : Tendsto (fun n : ℕ => horiz (lo n)) atTop (𝓝 0) := by
    have h := hHoriz_tendsto (-1) (by norm_num)
    simpa [lo] using h
  have hHorizUp : Tendsto (fun n : ℕ => horiz (up n)) atTop (𝓝 0) := by
    have h := hHoriz_tendsto 1 (by norm_num)
    simpa [up] using h
  have hErrLim : Tendsto (fun n : ℕ => Complex.I * (horiz (lo n) - horiz (up n))) atTop (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using
      (tendsto_const_nhds (x := Complex.I)).mul (hHorizLo.sub hHorizUp)
  have hRect : ∀ n : ℕ,
      (∫ t : ℝ in lo n..up n, right t) =
        (∫ t : ℝ in lo n..up n, G (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        (2 * Real.pi) • (δ * K 1 - 0) +
        Complex.I * (horiz (lo n) - horiz (up n)) := by
    intro n
    have hFana : AnalyticOnNhd ℂ F (Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.Icc (lo n) (up n)) :=
      (Goldbach.analytic_regularizedL χ).mono (Set.subset_univ _)
    have hKana : AnalyticOnNhd ℂ K (Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.Icc (lo n) (up n)) := by
      intro z hz
      have hre : 3 / 4 ≤ z.re := (Complex.mem_reProdIm.mp hz).1.1
      have hka := GoldbachSmoothing.kernel_analytic hXpos hh_pos (z + (u : ℂ) * Complex.I)
        (by simp; linarith)
      exact AnalyticAt.comp (g := GoldbachSmoothing.kernel (X : ℝ) h)
        (f := fun z : ℂ => z + (u : ℂ) * Complex.I) hka (analyticAt_id.add analyticAt_const)
    have hNoZeros : ∀ z ∈ Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.Icc (lo n) (up n), F z = 0 ↔ z ∈ (∅ : Finset ℂ) := by
      intro z hz
      simp only [Finset.notMem_empty, iff_false]
      exact hF_no_zero z (Complex.mem_reProdIm.mp hz).1.1
    have hr := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K ∅ δ
      (by norm_num : (3 / 4 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (by dsimp [lo]; linarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) n])
      (by dsimp [up]; linarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) n])
      hFana hKana hNoZeros (by simp) (by simp) (Goldbach.regularizedL_ne_zero_at_one χ)
    simp only [Finset.sum_empty] at hr
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    have hIntEq : (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ in lo n..up n, right t := by
      simp only [Complex.ofReal_ofNat, hRight]
    rw [hIntEq] at hr'
    simpa only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, horiz, G] using hr'
  have hContour := Goldbach.vertical_contour_error_le hRint hLoLim hUpLim hErrLim
    (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound)
    (Eventually.of_forall fun _ : ℕ => (by simp : ‖(0 : ℂ)‖ ≤ 0))
  rw [add_zero, ← hAsum_eq] at hContour
  have hRes : ‖δ * K 1‖ ≤ if χ = 1 then 4 * (X : ℝ) / (1 + |u|) else 0 := by
    dsimp only [δ, Goldbach.principalFlag]
    split_ifs with hχ
    · rw [one_mul]
      have hK := GoldbachSmoothing.norm_kernel_le hXpos hh_pos (s := 1 + (u : ℂ) * Complex.I) (by simp)
      have hsre : (1 + (u : ℂ) * Complex.I).re = 1 := by simp
      have hsim : (1 + (u : ℂ) * Complex.I).im = u := by simp
      rw [hsre, Real.rpow_one] at hK
      have hnorm_s : (1 + |u|) / 2 ≤ ‖1 + (u : ℂ) * Complex.I‖ := by
        have h1 : (1 : ℝ) ≤ ‖1 + (u : ℂ) * Complex.I‖ := by
          have := Complex.re_le_norm (1 + (u : ℂ) * Complex.I); rwa [hsre] at this
        have h2 : |u| ≤ ‖1 + (u : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm (1 + (u : ℂ) * Complex.I); rwa [hsim] at this
        linarith
      refine hK.trans ?_
      calc ((X : ℝ) + h) / ‖1 + (u : ℂ) * Complex.I‖
          ≤ (2 * (X : ℝ)) / ((1 + |u|) / 2) := div_le_div₀ (by positivity) hXh_le (by positivity) hnorm_s
        _ = 4 * (X : ℝ) / (1 + |u|) := by field_simp; ring
    · simp
  have hLbound_le : (1 / (2 * Real.pi)) * Lbound ≤ 20 * A * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := by
    have hpi : 4 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    dsimp only [Lbound]
    calc (1 / (2 * Real.pi)) * (80 * A * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2)
        ≤ (1 / 4 : ℝ) * (80 * A * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2) := by gcongr
      _ = 20 * A * (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := by ring
  have hsmooth_le : h * Real.log (2 * (X : ℝ)) ≤ (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := by
    have hlog2X : Real.log (2 * (X : ℝ)) ≤ Llog := by
      refine Real.log_le_log (by positivity) ?_
      have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      nlinarith [abs_nonneg u]
    have hLsq : Llog ≤ Llog ^ 2 := by nlinarith
    calc h * Real.log (2 * (X : ℝ)) = (X : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (X : ℝ)) := rfl
      _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * Llog := mul_le_mul_of_nonneg_left hlog2X (by positivity)
      _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2 := mul_le_mul_of_nonneg_left hLsq (by positivity)
  have htri : ‖∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n‖ ≤
      ‖(∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) - δ * K 1‖ +
      ‖δ * K 1‖ +
      ‖(∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) -
        ∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n‖ := by
    have heq : (∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n) =
        ((∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) - δ * K 1) +
        δ * K 1 -
        ((∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) -
          ∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n) := by ring
    conv_lhs => rw [heq]
    calc ‖_‖ ≤ ‖((∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) - δ * K 1) + δ * K 1‖ +
            ‖(∑' n, twistedArchCoeff χ u n * GoldbachSmoothing.cutoff (X : ℝ) h n) -
              ∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
  have hmain_pos : 0 ≤ (if χ = 1 then (X : ℝ) / (1 + |u|) else 0) := by
    split_ifs <;> positivity
  have hres_le : (if χ = 1 then 4 * (X : ℝ) / (1 + |u|) else 0) =
      4 * (if χ = 1 then (X : ℝ) / (1 + |u|) else 0) := by
    split_ifs <;> ring
  rw [hres_le] at hRes
  nlinarith [htri, hContour, hLbound_le, hRes, hsmooth, hsmooth_le,
    mul_nonneg (Real.rpow_nonneg hXpos.le (3 / 4 : ℝ)) (sq_nonneg Llog)]
private lemma norm_prime_power_tail_le {Q : ℕ} (χ : DirichletCharacter ℂ Q) (u : ℝ)
    (X : ℕ) (hX : 16 ≤ X) :
    ‖(∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n) -
        ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
      2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hprime_eq : ∀ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
      twistedArchCoeff χ u p =
        (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) := by
    intro p hp
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    dsimp [twistedArchCoeff, GoldbachSmoothing.twistedCoefficient]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    ring
  have hsplit : (∑ n ∈ Finset.range (X + 1), twistedArchCoeff χ u n) -
      ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) =
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ Nat.Prime n), twistedArchCoeff χ u n := by
    rw [← Finset.sum_congr rfl hprime_eq]
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1)) Nat.Prime
      (fun n => twistedArchCoeff χ u n)
    linear_combination hadd.symm
  rw [hsplit]
  let S_pp : Finset ℕ := (Finset.range (X + 1)).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hfilter : (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ Nat.Prime n), twistedArchCoeff χ u n) =
      ∑ n ∈ S_pp, twistedArchCoeff χ u n := by
    symm
    refine Finset.sum_subset (fun n hn => by
      simp only [S_pp, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) fun n hn hnot => ?_
    simp only [Finset.mem_filter] at hn
    simp only [S_pp, Finset.mem_filter, not_and] at hnot
    have hnotpp : ¬ IsPrimePow n := hnot hn.1 hn.2
    dsimp [twistedArchCoeff, GoldbachSmoothing.twistedCoefficient]
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp]
    simp
  rw [hfilter]
  have hcard : (S_pp.card : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
    let Pset := (Finset.Icc 1 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X))
    let g : ℕ → ℕ × ℕ := fun n => (n.minFac, Nat.log n.minFac n)
    have hmin_pow : ∀ {p k : ℕ}, Nat.Prime p → 1 ≤ k → (p ^ k).minFac = p := by
      intro p k hp hk
      have hne1 : p ^ k ≠ 1 := by
        have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        omega
      have hmp : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hne1
      have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one
    have hmaps : ∀ n ∈ S_pp, g n ∈ Pset := by
      intro n hn
      simp only [S_pp, Finset.mem_filter, Finset.mem_range] at hn
      rcases hn.2.2 with ⟨p, k, hp_nat, hk_pos, hpk⟩
      have hp : Nat.Prime p := Nat.prime_iff.mpr hp_nat
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt
        have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hpk; rw [← hpk] at hn; exact hn.2.1 hp
      have hmin : n.minFac = p := by
        rw [← hpk]; exact hmin_pow hp (by omega)
      have hlog : Nat.log p n = k := by
        rw [← hpk, Nat.log_pow hp.one_lt]
      have hp_le_sqrt : p ≤ Nat.sqrt X := by
        refine Nat.le_sqrt.mpr ?_
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
          _ = n := hpk
          _ ≤ X := by omega
      have hk_le_log : k ≤ Nat.log 2 X := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = n := hpk
          _ ≤ X := by omega
      simp only [Pset, Finset.mem_product, Finset.mem_Icc, g, hmin, hlog]
      exact ⟨⟨hp.pos, hp_le_sqrt⟩, ⟨hk2, hk_le_log⟩⟩
    have hinj : Set.InjOn g S_pp := by
      intro a ha b hb hab
      have hrec : ∀ n ∈ S_pp, n.minFac ^ (Nat.log n.minFac n) = n := by
        intro n hn
        simp only [S_pp, Finset.mem_filter] at hn
        rcases hn.2.2 with ⟨p, k, hp_nat, hk_pos, hpk⟩
        have hp : Nat.Prime p := Nat.prime_iff.mpr hp_nat
        have hmin : n.minFac = p := by
          rw [← hpk]; exact hmin_pow hp (by omega)
        rw [hmin, ← hpk, Nat.log_pow hp.one_lt]
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      dsimp only [g] at h1 h2
      rw [← hrec a ha, ← hrec b hb, h2, h1]
    have hle_card : S_pp.card ≤ Pset.card :=
      Finset.card_le_card_of_injOn g hmaps hinj
    have hPcard : (Pset.card : ℝ) ≤ (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) := by
      have hnat : Pset.card ≤ Nat.sqrt X * Nat.log 2 X := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have h1 : Nat.sqrt X + 1 - 1 = Nat.sqrt X := by omega
        have h2 : Nat.log 2 X + 1 - 2 ≤ Nat.log 2 X := by omega
        rw [h1]
        exact Nat.mul_le_mul_left _ h2
      exact_mod_cast hnat
    have hsqrt : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : (Nat.sqrt X : ℝ) ^ 2 ≤ (X : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le X
      calc (Nat.sqrt X : ℝ) = Real.sqrt ((Nat.sqrt X : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt h1
    have hlog2 : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlg := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlg
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
          rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
    calc (S_pp.card : ℝ) ≤ (Pset.card : ℝ) := by exact_mod_cast hle_card
      _ ≤ (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) := hPcard
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul hsqrt hlog2 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) := by ring
  calc ‖∑ n ∈ S_pp, twistedArchCoeff χ u n‖
      ≤ ∑ n ∈ S_pp, ‖twistedArchCoeff χ u n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S_pp, Real.log (X : ℝ) := Finset.sum_le_sum fun n hn => by
        refine (norm_twistedArchCoeff_le χ u n).trans ?_
        have hn_lt : n < X + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        by_cases hn0 : n = 0
        · subst hn0; simp [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (X : ℝ))]
        · exact (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans
            (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast (by omega : n ≤ X)))
    _ = (S_pp.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ 2 := by ring
theorem grh_twisted_prime_reciprocal_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ) (_hA : 16 ≤ A) (_hAB : A ≤ B) (_hB : B ≤ 2 * A) (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := grh_twisted_vonMangoldt_sum
  refine ⟨8 * (C0 + 2), by positivity, ?_⟩
  intro Q _ χ A B hA hAB hB u
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_le : (B : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hB
  let Llog : ℝ := Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ)))
  let M : ℝ := 2 * (C0 + 2) * ((if χ = 1 then (B : ℝ) / (1 + |u|) else 0) +
    (B : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2)
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ (if χ = 1 then (B : ℝ) / (1 + |u|) else 0) := by split_ifs <;> positivity
    dsimp [M]; positivity
  let f : ℕ → ℂ := fun p =>
    if Nat.Prime p then (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) else 0
  let S : ℕ → ℂ := fun k => ∑ p ∈ Finset.Ioc A k, f p
  have hS_bd : ∀ k : ℕ, A ≤ k → k ≤ B → ‖S k‖ ≤ M := by
    intro k hkA hkB
    have hIoc_sub : S k = (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I)) -
      (∑ p ∈ (Finset.range (A + 1)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I)) := by
      have hrew : ∀ m : ℕ, (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I)) =
          ∑ p ∈ Finset.range (m + 1), f p := by
        intro m; rw [Finset.sum_filter]
      rw [hrew k, hrew A]
      have hdisj : Disjoint (Finset.range (A + 1)) (Finset.Ioc A k) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ioc.mp h2).1; omega
      have hunion : Finset.range (k + 1) = Finset.range (A + 1) ∪ Finset.Ioc A k := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    have hbound_m : ∀ m : ℕ, 16 ≤ m → m ≤ B →
        ‖∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ M / 2 := by
      intro m hm16 hmB
      have h1 := hC0 Q χ m hm16 u
      have h2 := norm_prime_power_tail_le χ u m hm16
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_le_B : (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hmB
      have hlog_m : Real.log (m : ℝ) ≤ Llog := by
        refine Real.log_le_log hm_pos ?_
        have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        nlinarith [abs_nonneg u]
      have hlog_m2 : Real.log (2 * (Q : ℝ) * (2 + |u| + (m : ℝ))) ≤ Llog := by
        refine Real.log_le_log (by positivity) ?_
        have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        nlinarith [abs_nonneg u]
      have hmpow : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (B : ℝ) ^ (3 / 4 : ℝ) := by
        calc (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
          _ ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hm_pos.le hm_le_B (by norm_num)
      have hmpow34 : (m : ℝ) ^ (3 / 4 : ℝ) ≤ (B : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hm_pos.le hm_le_B (by norm_num)
      have hmain_le : (if χ = 1 then (m : ℝ) / (1 + |u|) else 0) ≤
          (if χ = 1 then (B : ℝ) / (1 + |u|) else 0) := by
        split_ifs
        · exact div_le_div_of_nonneg_right hm_le_B (by positivity)
        · exact le_rfl
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlog2_nn : 0 ≤ Real.log (2 * (Q : ℝ) * (2 + |u| + (m : ℝ))) :=
        Real.log_nonneg (by
          have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
          nlinarith [abs_nonneg u])
      have htri : ‖∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
          ‖∑ n ∈ Finset.range (m + 1), twistedArchCoeff χ u n‖ +
          ‖(∑ n ∈ Finset.range (m + 1), twistedArchCoeff χ u n) -
            ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I)‖ := by
        have := norm_sub_le (∑ n ∈ Finset.range (m + 1), twistedArchCoeff χ u n)
          ((∑ n ∈ Finset.range (m + 1), twistedArchCoeff χ u n) -
            ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) * χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I))
        simpa [sub_sub_cancel] using this
      have h1' : C0 * ((if χ = 1 then (m : ℝ) / (1 + |u|) else 0) +
            (m : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (Q : ℝ) * (2 + |u| + (m : ℝ))) ^ 2) ≤
          C0 * ((if χ = 1 then (B : ℝ) / (1 + |u|) else 0) + (B : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hmain_le ?_) hC0_pos.le
        exact mul_le_mul hmpow34 (pow_le_pow_left₀ hlog2_nn hlog_m2 2) (sq_nonneg _) (by positivity)
      have h2' : 2 * (m : ℝ) ^ (1 / 2 : ℝ) * Real.log (m : ℝ) ^ 2 ≤
          2 * ((B : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2) := by
        have := mul_le_mul hmpow (pow_le_pow_left₀ hlog_nn hlog_m 2) (sq_nonneg _) (by positivity)
        linarith
      have hmain_nn : 0 ≤ (if χ = 1 then (B : ℝ) / (1 + |u|) else 0) := by split_ifs <;> positivity
      dsimp only [M]
      linarith [htri, h1, h2, h1', h2']
    rw [hIoc_sub]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ M / 2 + M / 2 := add_le_add (hbound_m k (by omega) hkB) (hbound_m A hA hAB)
      _ = M := by ring
  let w : ℕ → ℝ := fun k => 1 / ((k : ℝ) * Real.log (k : ℝ))
  have hw_pos : ∀ k, A ≤ k → 0 < w k := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    dsimp [w]; positivity
  have hw_anti : ∀ k, A ≤ k → w (k + 1) ≤ w k := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    dsimp [w]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have h2 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log (by linarith) h1
    exact mul_le_mul h1 h2 hlog_pos.le (by positivity)
  have hS_A : S A = 0 := by
    dsimp only [S]
    rw [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty]
  have habel_gen : ∀ n : ℕ, A ≤ n →
      (∑ k ∈ Finset.Ioc A n, f k * (w k : ℂ)) =
        S n * (w n : ℂ) + ∑ k ∈ Finset.Ico A n, S k * ((w k - w (k + 1) : ℝ) : ℂ) := by
    intro n hAn
    induction n, hAn using Nat.le_induction with
    | base => simp [hS_A, Finset.Ioc_eq_empty_of_le, Finset.Ico_eq_empty_of_le]
    | succ m hm ih =>
      have hIoc_succ : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco_succ : Finset.Ico A (m + 1) = insert m (Finset.Ico A m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hS_succ : S (m + 1) = S m + f (m + 1) := by
        dsimp only [S]; rw [hIoc_succ, Finset.sum_insert (by simp), add_comm]
      rw [hIoc_succ, Finset.sum_insert (by simp), ih, hIco_succ,
        Finset.sum_insert (by simp), hS_succ]
      push_cast; ring
  have habel : (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) =
      S B * (w B : ℂ) + ∑ k ∈ Finset.Ico A B, S k * ((w k - w (k + 1) : ℝ) : ℂ) := by
    have hlhs : (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) =
        ∑ k ∈ Finset.Ioc A B, f k * (w k : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkA : A < k := (Finset.mem_Ioc.mp hk).1
      have hlog_ne : (Real.log (k : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      dsimp only [f, w]
      split_ifs
      · simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast]
        field_simp [hlog_ne, hk_ne]
      · simp
    rw [hlhs]
    exact habel_gen B hAB
  have htele_gen : ∀ n : ℕ, A ≤ n → w n + ∑ k ∈ Finset.Ico A n, (w k - w (k + 1)) = w A := by
    intro n hAn
    induction n, hAn using Nat.le_induction with
    | base => simp [Finset.Ico_eq_empty_of_le]
    | succ m hm ih =>
      have hIco_succ : Finset.Ico A (m + 1) = insert m (Finset.Ico A m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco_succ, Finset.sum_insert (by simp)]
      linarith
  have htele : w B + ∑ k ∈ Finset.Ico A B, (w k - w (k + 1)) = w A := htele_gen B hAB
  have hwA_le : w A ≤ 1 / (A : ℝ) := by
    have hA16 : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hlogA : (1 : ℝ) ≤ Real.log (A : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hA16])
    dsimp [w]
    exact div_le_div_of_nonneg_left zero_le_one hA_pos (by nlinarith)
  have hnorm_le : ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤ M / (A : ℝ) := by
    rw [habel]
    calc ‖S B * (w B : ℂ) + ∑ k ∈ Finset.Ico A B, S k * ((w k - w (k + 1) : ℝ) : ℂ)‖
        ≤ ‖S B * (w B : ℂ)‖ + ∑ k ∈ Finset.Ico A B, ‖S k * ((w k - w (k + 1) : ℝ) : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ M * w B + ∑ k ∈ Finset.Ico A B, M * (w k - w (k + 1)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos B hAB).le]
            exact mul_le_mul_of_nonneg_right (hS_bd B hAB le_rfl) (hw_pos B hAB).le
          · have hkA : A ≤ k := (Finset.mem_Ico.mp hk).1
            have hkB : k ≤ B := (Finset.mem_Ico.mp hk).2.le
            have hdiff_nn : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr (hw_anti k hkA)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hS_bd k hkA hkB) hdiff_nn
      _ = M * (w B + ∑ k ∈ Finset.Ico A B, (w k - w (k + 1))) := by rw [← Finset.mul_sum, mul_add]
      _ = M * w A := by rw [htele]
      _ ≤ M * (1 / (A : ℝ)) := mul_le_mul_of_nonneg_left hwA_le hM_nn
      _ = M / (A : ℝ) := by ring
  refine hnorm_le.trans ?_
  have hB34 : (B : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ) ≤ 2 * (A : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (A : ℝ) ^ (3 / 4 : ℝ) := by
      calc (B : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * (A : ℝ)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow hB_pos.le hB_le (by norm_num)
        _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hA_pos.le
        _ ≤ 2 * (A : ℝ) ^ (3 / 4 : ℝ) := by
            have h2le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h2le
            exact mul_le_mul_of_nonneg_right h2le (by positivity)
    have hpow : (A : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ) = (A : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_sub_one hA_pos.ne']; norm_num
    calc (B : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ) ≤ (2 * (A : ℝ) ^ (3 / 4 : ℝ)) / (A : ℝ) :=
          div_le_div_of_nonneg_right h1 hA_pos.le
      _ = 2 * ((A : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ)) := by ring
      _ = 2 * (A : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hpow]
  have hmain_div : (if χ = 1 then (B : ℝ) / (1 + |u|) else 0) / (A : ℝ) ≤
      2 * (if χ = 1 then 1 / (1 + |u|) else 0) := by
    split_ifs
    · rw [div_div, div_le_iff₀ (by positivity)]
      calc (B : ℝ) ≤ 2 * (A : ℝ) := hB_le
        _ = 2 * (1 / (1 + |u|)) * ((1 + |u|) * (A : ℝ)) := by field_simp [(by positivity : 0 < 1 + |u|).ne']
    · simp
  dsimp only [M]
  have hrew : (2 * (C0 + 2) * ((if χ = 1 then (B : ℝ) / (1 + |u|) else 0) + (B : ℝ) ^ (3 / 4 : ℝ) * Llog ^ 2)) / (A : ℝ) =
      2 * (C0 + 2) * ((if χ = 1 then (B : ℝ) / (1 + |u|) else 0) / (A : ℝ) + ((B : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ)) * Llog ^ 2) := by
    ring
  rw [hrew]
  have hstep : (if χ = 1 then (B : ℝ) / (1 + |u|) else 0) / (A : ℝ) + ((B : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ)) * Llog ^ 2 ≤
      2 * ((if χ = 1 then 1 / (1 + |u|) else 0) + (A : ℝ) ^ (-(1 / 4 : ℝ)) * Llog ^ 2) := by
    nlinarith [hmain_div, hB34, sq_nonneg Llog]
  dsimp only [Llog] at hstep ⊢
  have hX_nn : 0 ≤ (if χ = 1 then 1 / (1 + |u|) else 0) +
      (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2 := by
    split_ifs <;> positivity
  nlinarith [hstep, hC0_pos, hX_nn]
end GoldbachSubexp

namespace GoldbachSubexpMajor
open scoped Real Classical BigOperators FourierTransform
open Complex MeasureTheory Filter Topology
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
set_option maxHeartbeats 800000 in
private lemma norm_nat_cpow_I {k : ℕ} (hk : 0 < k) (u : ℝ) :
    ‖(k : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
  simp [Complex.mul_I_re]
set_option maxHeartbeats 800000 in
private lemma nat_mul_cpow (m n : ℕ) (c : ℂ) :
    ((m * n : ℕ) : ℂ) ^ c = (m : ℂ) ^ c * (n : ℂ) ^ c := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
set_option maxHeartbeats 800000 in
private lemma norm_moebius_le_one (m : ℕ) :
    ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
  unfold ArithmeticFunction.moebius
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> simp
set_option maxHeartbeats 800000 in
private lemma card_dirichlet_eq_totient (Q : ℕ) [NeZero Q] :
    Fintype.card (DirichletCharacter ℂ Q) = Q.totient := by
  simpa only [Nat.card_eq_fintype_card] using
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
set_option maxHeartbeats 800000 in
private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_cons]
    rw [heq]; exact h1.add h2
set_option maxHeartbeats 800000 in
private lemma continuous_nat_cpow_I {k : ℕ} (hk : 0 < k) :
    Continuous (fun s : ℝ => (k : ℂ) ^ ((s : ℂ) * Complex.I)) := by
  have heq : (fun s : ℝ => (k : ℂ) ^ ((s : ℂ) * Complex.I)) =
      fun s : ℝ => Complex.exp (Complex.log (k : ℂ) * ((s : ℂ) * Complex.I)) := by
    funext s; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne') _
  rw [heq]; fun_prop
set_option maxHeartbeats 800000 in
private lemma continuous_q34 (A_set : Finset ℕ) (hA_pos : ∀ b ∈ A_set, 0 < b)
    (V Y ω : ℝ) (η : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun s : ℝ => q34 A_set V Y ω η Q χ s) := by
  unfold q34
  refine continuous_const.mul (continuous_sum_finset A_set _ fun b hb => ?_)
  exact continuous_const.mul (continuous_nat_cpow_I (hA_pos b hb))
set_option maxHeartbeats 800000 in
private lemma continuous_q2w (M h Z : ℕ) (v0 : ℝ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun s : ℝ => q2w M h Z v0 Q χ s) := by
  unfold q2w
  refine continuous_const.mul (continuous_sum_finset (Finset.Ioc M (2 * M)) _ fun m hm => ?_)
  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have heq : (fun s : ℝ => (m : ℂ) ^ (((s + v0 : ℝ) : ℂ) * Complex.I)) =
      fun s => Complex.exp (Complex.log (m : ℂ) * (((s + v0 : ℝ) : ℂ) * Complex.I)) := by
    funext s; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hm_pos.ne') _
  exact continuous_const.mul (by rw [heq]; fun_prop)
set_option maxHeartbeats 800000 in
private lemma continuous_q30 (N : ℕ) (β : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun s : ℝ => q30 N β Q χ s) := by
  unfold q30
  refine continuous_const.mul (continuous_sum_finset (Finset.Ioc N (2 * N)) _ fun n hn => ?_)
  exact continuous_const.mul (continuous_nat_cpow_I (by have := (Finset.mem_Ioc.mp hn).1; omega))
set_option maxHeartbeats 800000 in
lemma inv_sq_tail_integral {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    IntegrableOn (fun x : ℝ => (1 + |x| / c) ^ (-(2 : ℝ))) (Set.Icc (-B) B)ᶜ volume ∧
    ∫ x in (Set.Icc (-B) B)ᶜ, (1 + |x| / c) ^ (-(2 : ℝ)) ≤ 2 * c ^ 2 / B := by
  have hcompl : (Set.Icc (-B) B)ᶜ = Set.Iio (-B) ∪ Set.Ioi B := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h; push Not at h; by_cases hx : -B ≤ x; exact Or.inr (h hx); exact Or.inl (lt_of_not_ge hx)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio (-B)) (Set.Ioi B) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hdom_pos : ∀ x : ℝ, B < x → (1 + |x| / c) ^ (-(2 : ℝ)) ≤ c ^ 2 * x ^ (-(2 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hB.trans hx
    rw [abs_of_pos hx0]
    have h1 : x / c ≤ 1 + x / c := by linarith
    have h2 : (1 + x / c) ^ (-(2 : ℝ)) ≤ (x / c) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hx0 hc) h1 (by norm_num)
    have h3 : (x / c) ^ (-(2 : ℝ)) = c ^ 2 * x ^ (-(2 : ℝ)) := by
      rw [Real.div_rpow hx0.le hc.le, Real.rpow_neg hc.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_inv_eq_mul, mul_comm]
    linarith
  have hIoi_dom : IntegrableOn (fun x : ℝ => c ^ 2 * x ^ (-(2 : ℝ))) (Set.Ioi B) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hB).const_mul (c ^ 2)
  have hcont : Continuous (fun x : ℝ => (1 + |x| / c) ^ (-(2 : ℝ))) :=
    (continuous_const.add (continuous_abs.div_const c)).rpow_const fun x =>
      Or.inl (by positivity : (0 : ℝ) < 1 + |x| / c).ne'
  have hIoi_int : IntegrableOn (fun x : ℝ => (1 + |x| / c) ^ (-(2 : ℝ))) (Set.Ioi B) volume := by
    refine hIoi_dom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom_pos x hx
  have hIoi_val : ∫ x in Set.Ioi B, (1 + |x| / c) ^ (-(2 : ℝ)) ≤ c ^ 2 / B := by
    have hmono : ∫ x in Set.Ioi B, (1 + |x| / c) ^ (-(2 : ℝ)) ≤
        ∫ x in Set.Ioi B, c ^ 2 * x ^ (-(2 : ℝ)) := by
      refine setIntegral_mono_on hIoi_int hIoi_dom measurableSet_Ioi fun x hx => hdom_pos x hx
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hB] at hmono
    have heq : c ^ 2 * (-B ^ (-(2 : ℝ) + 1) / (-(2 : ℝ) + 1)) = c ^ 2 / B := by
      rw [show (-(2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]
      field_simp [hB.ne']
    linarith
  have hIio_int : IntegrableOn (fun x : ℝ => (1 + |x| / c) ^ (-(2 : ℝ))) (Set.Iio (-B)) volume := by
    have hme : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-B) = Set.Ioi B := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ),
      Measure.restrict_map hme.measurable measurableSet_Iio, hme.integrable_map_iff, hpre]
    exact hIoi_int.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Ioi
  have hIio_val : ∫ x in Set.Iio (-B), (1 + |x| / c) ^ (-(2 : ℝ)) ≤ c ^ 2 / B := by
    have hme : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-B) = Set.Ioi B := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [hme.setIntegral_map, hpre]
    simpa [abs_neg] using hIoi_val
  rw [hcompl]
  refine ⟨hIio_int.union hIoi_int, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int]
  have hsum2 : c ^ 2 / B + c ^ 2 / B = 2 * c ^ 2 / B := by ring
  linarith
set_option maxHeartbeats 800000 in
lemma inv_sq_full_integral {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => (1 + |x| / c) ^ (-(2 : ℝ))) volume ∧
    ∫ x : ℝ, (1 + |x| / c) ^ (-(2 : ℝ)) ≤ 2 * c := by
  have h1 : Integrable (fun u : ℝ => (1 + |u|) ^ (-(2 : ℝ))) volume := by
    have hint2 : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(2 : ℝ))) volume := by
      simpa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖(_ : ℝ)‖)] using
        (integrable_one_add_norm (E := ℝ) (r := (2 : ℝ)) (by norm_num))
    exact hint2.congr (Filter.Eventually.of_forall fun u => by simp [Real.norm_eq_abs])
  have heq_f : (fun x : ℝ => (1 + |x| / c) ^ (-(2 : ℝ))) =
      fun x => (1 + |c⁻¹ * x|) ^ (-(2 : ℝ)) := by
    funext x; rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]; ring_nf
  have hint : Integrable (fun x : ℝ => (1 + |x| / c) ^ (-(2 : ℝ))) volume := by
    rw [heq_f]; exact h1.comp_mul_left' (inv_ne_zero hc.ne')
  refine ⟨hint, ?_⟩
  rw [heq_f]
  have hch := Measure.integral_comp_mul_left (fun u : ℝ => (1 + |u|) ^ (-(2 : ℝ))) c⁻¹
  rw [inv_inv, abs_of_pos hc, smul_eq_mul] at hch
  rw [hch]
  have hval1 : ∫ u : ℝ, (1 + |u|) ^ (-(2 : ℝ)) ≤ 2 := by
    have hsplit : (Set.Iio (0 : ℝ)) ∪ (Set.Ici (0 : ℝ)) = Set.univ := Set.Iio_union_Ici
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici (0 : ℝ)) := Set.Iio_disjoint_Ici le_rfl
    rw [← setIntegral_univ, ← hsplit, setIntegral_union hdisj measurableSet_Ici
      h1.integrableOn h1.integrableOn]
    have hIoi_1 : ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ (-(2 : ℝ)) = 1 := by
      have hme : MeasurableEmbedding (fun u : ℝ => u + 1) := (Homeomorph.addRight (1 : ℝ)).measurableEmbedding
      have hpre : (fun u : ℝ => u + 1) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      have hmap : Measure.map (fun u : ℝ => u + 1) (volume : Measure ℝ) = volume :=
        map_add_right_eq_self volume 1
      have hsh : ∫ v in Set.Ioi (1 : ℝ), v ^ (-(2 : ℝ)) = ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ (-(2 : ℝ)) := by
        conv_lhs => rw [← hmap]
        rw [hme.setIntegral_map, hpre]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [add_comm]
      rw [← hsh, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
      norm_num
    have hIci : ∫ u in Set.Ici (0 : ℝ), (1 + |u|) ^ (-(2 : ℝ)) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ici (fun u hu => by rw [abs_of_nonneg hu]),
        MeasureTheory.integral_Ici_eq_integral_Ioi]
      exact hIoi_1
    have hIio : ∫ u in Set.Iio (0 : ℝ), (1 + |u|) ^ (-(2 : ℝ)) = 1 := by
      have hme : MeasurableEmbedding (fun u : ℝ => -u) := (Homeomorph.neg ℝ).measurableEmbedding
      have hpre : (fun u : ℝ => -u) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [hme.setIntegral_map, hpre]
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => by rw [abs_neg, abs_of_pos hu])]
      exact hIoi_1
    linarith
  nlinarith
set_option maxHeartbeats 800000 in
lemma q46_tail_bound (ω : ℝ) {B : ℝ} (hB : 0 < B) :
    ∫ ξ in (Set.Icc (-B) B)ᶜ, ‖q46 ω ξ‖ ≤ 12000 * (2 * Real.pi) * (1 + |ω|) ^ 2 / B := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpt : ∀ ξ : ℝ, ξ ≠ 0 → ‖q46 ω ξ‖ ≤ 6000 * (2 * Real.pi) * (1 + |ω|) ^ 2 * |ξ| ^ (-(2 : ℝ)) := by
    intro ξ hξ
    have hv : ξ / (2 * Real.pi) ≠ 0 := div_ne_zero hξ hpi.ne'
    have hct := qct ω hv
    unfold q46
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have hrew : (2 * Real.pi)⁻¹ * (6000 * (1 + |ω|) ^ 2 / (ξ / (2 * Real.pi)) ^ 2) =
        6000 * (2 * Real.pi) * (1 + |ω|) ^ 2 * |ξ| ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (abs_nonneg ξ), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, sq_abs]
      field_simp [hpi.ne', hξ]
    calc (2 * Real.pi)⁻¹ * ‖𝓕 (q1b ω) (ξ / (2 * Real.pi))‖
        ≤ (2 * Real.pi)⁻¹ * (6000 * (1 + |ω|) ^ 2 / (ξ / (2 * Real.pi)) ^ 2) :=
          mul_le_mul_of_nonneg_left hct (inv_nonneg.mpr hpi.le)
      _ = 6000 * (2 * Real.pi) * (1 + |ω|) ^ 2 * |ξ| ^ (-(2 : ℝ)) := hrew
  have hcompl : (Set.Icc (-B) B)ᶜ = Set.Iio (-B) ∪ Set.Ioi B := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h; push Not at h; by_cases hx : -B ≤ x; exact Or.inr (h hx); exact Or.inl (lt_of_not_ge hx)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio (-B)) (Set.Ioi B) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hIoi_int : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(2 : ℝ))) (Set.Ioi B) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hB).congr_fun
      (fun ξ hξ => by rw [abs_of_pos (hB.trans hξ)]) measurableSet_Ioi
  have hIoi_val : ∫ ξ in Set.Ioi B, |ξ| ^ (-(2 : ℝ)) = 1 / B := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun ξ hξ => by rw [abs_of_pos (hB.trans hξ)]),
      integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hB]
    rw [show (-(2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]
    field_simp [hB.ne']
  have hIio_int : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(2 : ℝ))) (Set.Iio (-B)) volume := by
    have hme : MeasurableEmbedding (fun ξ : ℝ => -ξ) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun ξ : ℝ => -ξ) ⁻¹' Set.Iio (-B) = Set.Ioi B := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ),
      Measure.restrict_map hme.measurable measurableSet_Iio, hme.integrable_map_iff, hpre]
    exact hIoi_int.congr_fun (fun ξ _ => by simp [abs_neg]) measurableSet_Ioi
  have hIio_val : ∫ ξ in Set.Iio (-B), |ξ| ^ (-(2 : ℝ)) = 1 / B := by
    have hme : MeasurableEmbedding (fun ξ : ℝ => -ξ) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun ξ : ℝ => -ξ) ⁻¹' Set.Iio (-B) = Set.Ioi B := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [hme.setIntegral_map, hpre]
    simpa [abs_neg] using hIoi_val
  have hdom_int : IntegrableOn (fun ξ : ℝ => 6000 * (2 * Real.pi) * (1 + |ω|) ^ 2 * |ξ| ^ (-(2 : ℝ)))
      (Set.Icc (-B) B)ᶜ volume := by
    rw [hcompl]; exact (hIio_int.union hIoi_int).const_mul _
  have hmono : ∫ ξ in (Set.Icc (-B) B)ᶜ, ‖q46 ω ξ‖ ≤
      ∫ ξ in (Set.Icc (-B) B)ᶜ, 6000 * (2 * Real.pi) * (1 + |ω|) ^ 2 * |ξ| ^ (-(2 : ℝ)) := by
    refine setIntegral_mono_on (q64 ω).1.integrableOn hdom_int measurableSet_Icc.compl fun ξ hξ => ?_
    have hne : ξ ≠ 0 := by
      intro h0; subst h0; exact hξ ⟨by linarith, by linarith⟩
    exact hpt ξ hne
  refine hmono.trans ?_
  rw [integral_const_mul, hcompl, setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int,
    hIio_val, hIoi_val]
  ring_nf; exact le_rfl
set_option maxHeartbeats 800000 in
lemma q2l_grh_bound_on_SP
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh_rec : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ), 16 ≤ A → A ≤ B → B ≤ 2 * A → ∀ (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2))
    {x h j0 P q : ℕ} [NeZero (q * h)]
    (hP16 : 16 ≤ P)
    (hPlo : 16 ≤ ⌊Real.exp (q12 x j0)⌋₊)
    (χ : DirichletCharacter ℂ (q * h)) (u : ℝ) :
    let S_P := (q02 x h j0).filter (fun p => P ≤ p ∧ p < 2 * P)
    ‖q2l S_P (fun _ => (1 : ℂ)) (q * h) χ u‖ ≤
      1 / (P : ℝ) + C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
        (P : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (2 * P : ℝ))) ^ 2) := by
  intro S_P
  set P_lo := ⌊Real.exp (q12 x j0)⌋₊
  set P_hi := ⌊Real.exp (2 * q12 x j0)⌋₊
  set A := max P_lo P
  set B := min P_hi (2 * P - 1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hsplit : q2l S_P (fun _ => (1 : ℂ)) (q * h) χ u =
      (∑ p ∈ S_P.filter (fun p => p = P), χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) +
      (∑ p ∈ S_P.filter (fun p => P < p), χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) := by
    unfold q2l
    simp only [one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not S_P (fun p => p = P)]
    congr 1
    refine Finset.sum_congr (by
      ext p; simp only [Finset.mem_filter, S_P]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hne⟩; exact ⟨⟨h1, h2, h3⟩, by omega⟩
      · rintro ⟨⟨h1, h2, h3⟩, hgt⟩; exact ⟨⟨h1, h2, h3⟩, by omega⟩) fun _ _ => rfl
  have hpart1 : ‖∑ p ∈ S_P.filter (fun p => p = P),
      χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤ 1 / (P : ℝ) := by
    by_cases hmem : P ∈ S_P
    · have hfilt : S_P.filter (fun p => p = P) = {P} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
      rw [hfilt, Finset.sum_singleton, norm_div, norm_mul, Complex.norm_natCast]
      have hcpow : ‖(P : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := norm_nat_cpow_I (by omega) u
      rw [hcpow, mul_one]
      exact div_le_div_of_nonneg_right (χ.norm_le_one _) hP_pos.le
    · have hfilt : S_P.filter (fun p => p = P) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp heq; exact hmem (heq ▸ hp)
      rw [hfilt, Finset.sum_empty, norm_zero]
      positivity
  have hpart2_eq : (∑ p ∈ S_P.filter (fun p => P < p),
        χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ) := by
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
    · intro p hp
      simp only [Finset.mem_filter, S_P, q02, Finset.mem_Ioc, A, B] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.1.1.2.1⟩
    · intro p hp
      rw [Finset.mem_sdiff] at hp
      have h1 := Finset.mem_filter.mp hp.1
      have hIoc := Finset.mem_Ioc.mp h1.1
      have hprime : Nat.Prime p := h1.2
      have hdvd_h : p ∣ h := by
        by_contra hndvd
        apply hp.2
        simp only [Finset.mem_filter, S_P, q02, Finset.mem_Ioc]
        exact ⟨⟨⟨⟨by omega, by omega⟩, hprime, hndvd⟩, by omega, by omega⟩, by omega⟩
      have hdvd_qh : p ∣ q * h := dvd_mul_of_dvd_right hdvd_h q
      have hnotunit : ¬ IsUnit (p : ZMod (q * h)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        exact hprime.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_refl p) hdvd_qh)
      have hzero : χ (p : ZMod (q * h)) = 0 := MulChar.map_nonunit χ hnotunit
      simp [hzero]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add hpart1 ?_)
  rw [hpart2_eq]
  by_cases hAB : A ≤ B
  · have hA16 : 16 ≤ A := le_trans hPlo (le_max_left _ _)
    have hB2A : B ≤ 2 * A := by omega
    have hrec := hgrh_rec (q * h) χ A B hA16 hAB hB2A u
    refine hrec.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC_grh.le)
    have hPA : (P : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right P_lo P
    have hBP : (B : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (show B ≤ 2 * P by omega)
    have hrpow : (A : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hP_pos hPA (by norm_num)
    have hQpos : (0 : ℝ) < ((q * h : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q * h))
    have hlog_le : Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (B : ℝ))) ≤
        Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (2 * P : ℝ))) := by
      refine Real.log_le_log (by positivity) ?_
      have : (B : ℝ) ≤ (2 * P : ℝ) := by exact_mod_cast (show B ≤ 2 * P by omega)
      nlinarith [hQpos, abs_nonneg u]
    have hlog_nn : 0 ≤ Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (B : ℝ))) := by
      refine Real.log_nonneg ?_
      have hQ1 : (1 : ℝ) ≤ ((q * h : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q * h))
      nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) B]
    exact mul_le_mul hrpow (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (by positivity)
  · have hempty : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    rw [hempty, Finset.filter_empty, Finset.sum_empty, norm_zero]
    have : 0 ≤ (if χ = 1 then 1 / (1 + |u|) else 0) := by split_ifs <;> positivity
    positivity
set_option maxHeartbeats 800000 in
lemma bilinear_hybrid_l2_bound
    (h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
    {M N q h Z : ℕ} [NeZero (q * h)]
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    {T Bbeta : ℝ} (hT : 1 ≤ T) (hBbeta : 0 ≤ Bbeta)
    (v0 : ℝ) (β : ℕ → ℂ) (hβ : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ Bbeta) :
    let X := M * N
    (∑ χ : DirichletCharacter ℂ (q * h),
      ∫ t in Set.Icc (-T) T, ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ ^ 2) ≤
    4 * Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
      (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) := by
  intro X
  have hX1 : 1 ≤ X := Nat.mul_pos hM hN
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let α : ℕ → ℂ := fun m =>
    (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
      q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
  let c : ℕ → ℂ := fun k =>
    ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0
  have hα_le : ∀ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ≤ 1 := by
    intro m hm
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    dsimp only [α]
    rw [norm_mul, norm_mul, norm_mul]
    have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le_one m
    have h3 : ‖q25 Z m‖ ≤ 1 := by unfold q25; split_ifs <;> simp
    have h4 : ‖(m : ℂ) ^ ((v0 : ℂ) * Complex.I)‖ = 1 := norm_nat_cpow_I hm_pos v0
    rw [h4, mul_one]
    calc ‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ * ‖q25 Z m‖
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hprod_eq : ∀ (χ : DirichletCharacter ℂ (q * h)) (t : ℝ),
      q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t =
      (X : ℂ)⁻¹ * ∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro χ t
    unfold q2w q30
    have hMN : (M : ℂ)⁻¹ * (N : ℂ)⁻¹ = (X : ℂ)⁻¹ := by
      dsimp only [X]; push_cast; rw [mul_inv]
    rw [show (M : ℂ)⁻¹ * (∑ m ∈ Finset.Ioc M (2 * M), _) * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc N (2 * N), _) =
        ((M : ℂ)⁻¹ * (N : ℂ)⁻¹) * ((∑ m ∈ Finset.Ioc M (2 * M), _) * (∑ n ∈ Finset.Ioc N (2 * N), _)) by ring,
      hMN]
    congr 1
    rw [Finset.sum_mul_sum]
    have hlhs : (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        (χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          q25 Z m * (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I)) *
        (β n * χ (n : ZMod (q * h)) * (n : ℂ) ^ ((t : ℂ) * Complex.I))) =
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (α m * β n) * χ ((m * n : ℕ) : ZMod (q * h)) * ((m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hmpow : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]
        congr 1; push_cast; ring
      have hmnpow : ((m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
          (m : ℂ) ^ ((t : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) :=
        nat_mul_cpow m n _
      have hchi : χ ((m * n : ℕ) : ZMod (q * h)) = χ (m : ZMod (q * h)) * χ (n : ZMod (q * h)) := by
        rw [Nat.cast_mul, map_mul]
      rw [hmpow, hmnpow, hchi]; dsimp only [α]; ring
    rw [hlhs]
    symm
    calc ∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I)
        = ∑ k ∈ Finset.Ioc X (4 * X), ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            if m * n = k then (α m * β n) * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c]; simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      _ = ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ k ∈ Finset.Ioc X (4 * X),
            if m * n = k then (α m * β n) * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            (α m * β n) * χ ((m * n : ℕ) : ZMod (q * h)) * ((m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
          have hm' := Finset.mem_Ioc.mp hm
          have hn' := Finset.mem_Ioc.mp hn
          have hmem : m * n ∈ Finset.Ioc X (4 * X) := by
            rw [Finset.mem_Ioc]; dsimp only [X]
            exact ⟨Nat.mul_lt_mul_of_lt_of_le hm'.1 hn'.1.le (by omega),
              by calc m * n ≤ (2 * M) * (2 * N) := Nat.mul_le_mul hm'.2 hn'.2
                _ = 4 * (M * N) := by ring⟩
          rw [Finset.sum_ite_eq _ (m * n), if_pos hmem]
  have hc_norm : ∀ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ≤ Bbeta * (k.divisors.card : ℝ) := by
    intro k hk
    have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
    dsimp only [c]
    have hinner : ∀ m ∈ Finset.Ioc M (2 * M),
        ‖∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0‖ ≤
          if m ∣ k then Bbeta else 0 := by
      intro m hm
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      by_cases hdvd : m ∣ k
      · rw [if_pos hdvd]
        have huniq : (∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0) =
            if k / m ∈ Finset.Ioc N (2 * N) then α m * β (k / m) else 0 := by
          have hiff : ∀ n : ℕ, (m * n = k) ↔ (n = k / m) := fun n => by
            constructor
            · intro h; rw [← h, Nat.mul_div_cancel_left n hm_pos]
            · intro h; rw [h, Nat.mul_div_cancel' hdvd]
          simp_rw [hiff, Finset.sum_ite_eq']
        rw [huniq]
        split_ifs with hkm
        · rw [norm_mul]
          calc ‖α m‖ * ‖β (k / m)‖ ≤ 1 * Bbeta := mul_le_mul (hα_le m hm) (hβ _ hkm) (norm_nonneg _) zero_le_one
            _ = Bbeta := one_mul _
        · rw [norm_zero]; exact hBbeta
      · rw [if_neg hdvd]
        have hzero : (∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0) = 0 :=
          Finset.sum_eq_zero fun n _ => if_neg fun h => hdvd ⟨n, h.symm⟩
        rw [hzero, norm_zero]
    calc ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0‖
        ≤ ∑ m ∈ Finset.Ioc M (2 * M), ‖∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), (if m ∣ k then Bbeta else 0) := Finset.sum_le_sum hinner
      _ = ∑ m ∈ (Finset.Ioc M (2 * M)).filter (· ∣ k), Bbeta := by rw [Finset.sum_filter]
      _ ≤ ∑ _m ∈ k.divisors, Bbeta := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hBbeta
          intro m hm
          rw [Finset.mem_filter] at hm
          exact Nat.mem_divisors.mpr ⟨hm.2, hk_pos.ne'⟩
      _ = Bbeta * (k.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc_l2 : (∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2) ≤
      4 * (X : ℝ) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 := by
    calc (∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
        ≤ ∑ k ∈ Finset.Ioc X (4 * X), (Bbeta * (k.divisors.card : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hc_norm k hk) 2
      _ = Bbeta ^ 2 * ∑ k ∈ Finset.Ioc X (4 * X), (k.divisors.card : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Bbeta ^ 2 * ∑ k ∈ Finset.Icc 1 (4 * X), (k.divisors.card : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _) (sq_nonneg _)
          intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega
      _ ≤ Bbeta ^ 2 * (((4 * X : ℕ) : ℝ) * (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left (qf4 (by omega : 1 ≤ 4 * X)) (sq_nonneg _)
      _ = 4 * (X : ℝ) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 := by push_cast; ring
  have hfactor : (∑ χ : DirichletCharacter ℂ (q * h),
        ∫ t in Set.Icc (-T) T, ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ ^ 2) =
      ((X : ℝ) ^ 2)⁻¹ * ∑ χ : DirichletCharacter ℂ (q * h),
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [hprod_eq χ t, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [hfactor]
  calc ((X : ℝ) ^ 2)⁻¹ * ∑ χ : DirichletCharacter ℂ (q * h),
          ∫ t in Set.Icc (-T) T,
            ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2
      ≤ ((X : ℝ) ^ 2)⁻¹ * (Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
          (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h_hls (q * h) X hX1 T hT c) (by positivity)
    _ ≤ ((X : ℝ) ^ 2)⁻¹ * (Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
          (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) *
          (4 * (X : ℝ) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_l2 (by positivity)) (by positivity)
    _ = 4 * Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
          (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) := by
        field_simp [hXpos.ne']
set_option maxHeartbeats 800000 in
lemma bilinear_hybrid_l2_bound_shifted
    (h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
    {M N q h Z : ℕ} [NeZero q] [NeZero h] [NeZero (q * h)]
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    {T Bbeta : ℝ} (hT : 1 ≤ T) (hBbeta : 0 ≤ Bbeta)
    (v0 u : ℝ) (ξ : DirichletCharacter ℂ q) (β : ℕ → ℂ)
    (hβ : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ Bbeta) :
    let X := M * N
    (∑ χ : DirichletCharacter ℂ (q * h),
      ∫ t in Set.Icc (-T) T,
        ‖q2w M h Z (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
          q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ ^ 2) ≤
    4 * Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
      (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) := by
  intro X
  let e : DirichletCharacter ℂ (q * h) ≃ DirichletCharacter ℂ (q * h) :=
    (Equiv.mulRight (DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)).trans (Equiv.inv _)
  have hreidx : (∑ χ : DirichletCharacter ℂ (q * h),
        ∫ t in Set.Icc (-T) T,
          ‖q2w M h Z (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
            q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ (q * h),
        ∫ t in Set.Icc (-T) T,
          ‖q2w M h Z (-v0) (q * h) χ (u - t) * q30 N (fun n => star (β n)) (q * h) χ (u - t)‖ ^ 2 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hreidx]
  have hshift_int : ∀ χ : DirichletCharacter ℂ (q * h),
      (∫ t in Set.Icc (-T) T, ‖q2w M h Z (-v0) (q * h) χ (u - t) * q30 N (fun n => star (β n)) (q * h) χ (u - t)‖ ^ 2) =
      ∫ s in Set.Icc (-T) T,
        ‖q2w M h Z (u - v0) (q * h) χ s * q30 N (fun n => star (β n) * (n : ℂ) ^ ((u : ℂ) * Complex.I)) (q * h) χ s‖ ^ 2 := by
    intro χ
    have hme : MeasurableEmbedding (fun s : ℝ => -s) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun s : ℝ => -s) ⁻¹' Set.Icc (-T) T = Set.Icc (-T) T := by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [hme.setIntegral_map, hpre]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    have h1 : q2w M h Z (-v0) (q * h) χ (u - -s) = q2w M h Z (u - v0) (q * h) χ s := by
      unfold q2w
      refine congrArg ((M : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun m _ => ?_)
      exact congrArg (_ * ·) (congrArg ((m : ℂ) ^ ·) (by push_cast; ring))
    have h2 : q30 N (fun n => star (β n)) (q * h) χ (u - -s) =
        q30 N (fun n => star (β n) * (n : ℂ) ^ ((u : ℂ) * Complex.I)) (q * h) χ s := by
      unfold q30
      refine congrArg ((N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun n hn => ?_)
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hnpow : (n : ℂ) ^ (((u - -s : ℝ) : ℂ) * Complex.I) =
          (n : ℂ) ^ ((u : ℂ) * Complex.I) * (n : ℂ) ^ ((s : ℂ) * Complex.I) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]; congr 1; push_cast; ring
      rw [hnpow]; ring
    rw [h1, h2]
  simp_rw [hshift_int]
  refine bilinear_hybrid_l2_bound h_hls hM hN hT hBbeta (u - v0)
    (fun n => star (β n) * (n : ℂ) ^ ((u : ℂ) * Complex.I)) ?_
  intro n hn
  have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
  rw [norm_mul, norm_star, norm_nat_cpow_I hn_pos u, mul_one]
  exact hβ n hn
set_option maxHeartbeats 800000 in
lemma q34_bad_implies_principal_and_small_t
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh_rec : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ), 16 ≤ A → A ≤ B → B ≤ 2 * A → ∀ (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2))
    {x h k q : ℕ} [NeZero (q * h)]
    (hx16 : 16 ≤ x) (hk : 1 ≤ k)
    {J : Finset ℕ} (hJcard : J.card = 3 * k) (hV : 0 < q27 x h k J)
    {j : ℤ} {Y : ℝ} (hY : 0 < Y) (hYeq : Y = (2 : ℝ) ^ j)
    {j0 : ℕ} {rest : List ℕ}
    (hsort : (q0i J k).sort (· ≤ ·) = j0 :: rest)
    (hrec_lo : (1 / 8 : ℝ) ≤ ∑ p ∈ q02 x h j0, (1 / (p : ℝ)))
    (hPlo : 16 ≤ ⌊Real.exp (q12 x j0)⌋₊)
    {dyadP : Finset ℕ}
    (hdyad_cov : ∀ p ∈ q02 x h j0, ∃ P ∈ dyadP, P ≤ p ∧ p < 2 * P)
    (hdyad_disj : ∀ P1 ∈ dyadP, ∀ P2 ∈ dyadP, P1 ≠ P2 →
      Disjoint ((q02 x h j0).filter (fun p => P1 ≤ p ∧ p < 2 * P1))
               ((q02 x h j0).filter (fun p => P2 ≤ p ∧ p < 2 * P2)))
    {P_min P_max : ℝ} (hPmin_pos : 16 ≤ P_min)
    (hdyad_bounds : ∀ P ∈ dyadP, P_min ≤ (P : ℝ) ∧ (P : ℝ) ≤ P_max)
    {ω t Δ B_ξ L_log : ℝ} (hΔ : 0 < Δ) (hBξ : 0 < B_ξ) (hLlog : 0 ≤ L_log)
    (hlog_uni : ∀ ξ ∈ Set.Icc (-B_ξ) B_ξ,
      Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |t + ξ| + 2 * P_max)) ≤ L_log)
    (htail_small : 8 * (dyadP.card : ℝ) * (12000 * (2 * Real.pi) * (1 + |ω|) ^ 2 / B_ξ) ≤ Δ / 4)
    (herr_small : 8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) *
      (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2) ≤ Δ / 4)
    (χ : DirichletCharacter ℂ (q * h))
    (hbad : Δ < ‖q34 (jx x h k J) (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h) χ t‖) :
    χ = 1 ∧ |t| ≤ 2 * B_ξ + 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ := by
  let S_P : ℕ → Finset ℕ := fun P => (q02 x h j0).filter (fun p => P ≤ p ∧ p < 2 * P)
  let v_P : ℕ → ℕ → ℂ := fun _ _ => (1 : ℂ)
  have hmellin := q9y hx16 hk hJcard hV hY hYeq χ ω t hsort hrec_lo hdyad_cov hdyad_disj
  have hS_bd_triv : ∀ ξ : ℝ, ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖ ≤ (dyadP.card : ℝ) := by
    intro ξ
    calc ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖
        ≤ ∑ P ∈ dyadP, ‖q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖ := norm_sum_le _ _
      _ ≤ ∑ _P ∈ dyadP, (1 : ℝ) := Finset.sum_le_sum fun P hP => by
          have hP1 : 1 ≤ P := by
            have := (hdyad_bounds P hP).1; exact_mod_cast (by linarith : (1 : ℝ) ≤ (P : ℝ))
          exact q85 hP1 (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ => by simp [v_P]) χ (t + ξ)
      _ = (dyadP.card : ℝ) := by simp
  have hcont_S : Continuous (fun ξ : ℝ => ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) := by
    refine Continuous.norm (continuous_sum_finset dyadP _ fun P _ => ?_)
    refine continuous_sum_finset (S_P P) _ fun p hp => ?_
    have hp_pos : 0 < p := (q1z (Finset.mem_filter.mp hp).1).pos
    exact (continuous_const.mul ((continuous_nat_cpow_I hp_pos).comp (continuous_const.add continuous_id))).div_const _
  have hint_prod : Integrable (fun ξ : ℝ => ‖(8 : ℂ) * q46 ω ξ‖ *
      ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) volume := by
    have hq := (q64 ω).1
    have hdom : Integrable (fun ξ : ℝ => (8 * (dyadP.card : ℝ)) * ‖q46 ω ξ‖) volume := hq.const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · have h1 : AEStronglyMeasurable (fun ξ : ℝ => ‖(8 : ℂ) * q46 ω ξ‖) volume := by
        have heq : (fun ξ : ℝ => ‖(8 : ℂ) * q46 ω ξ‖) = fun ξ => 8 * ‖q46 ω ξ‖ := by
          funext ξ; rw [norm_mul]; norm_num
        rw [heq]; exact hq.aestronglyMeasurable.const_mul 8
      exact h1.mul hcont_S.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul]
      have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
      rw [h8]
      calc 8 * ‖q46 ω ξ‖ * ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖
          ≤ 8 * ‖q46 ω ξ‖ * (dyadP.card : ℝ) :=
            mul_le_mul_of_nonneg_left (hS_bd_triv ξ) (by positivity)
        _ = 8 * (dyadP.card : ℝ) * ‖q46 ω ξ‖ := by ring
  have hsplit_int : (∫ ξ : ℝ, ‖(8 : ℂ) * q46 ω ξ‖ *
        ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) =
      (∫ ξ in Set.Icc (-B_ξ) B_ξ, ‖(8 : ℂ) * q46 ω ξ‖ *
        ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) +
      (∫ ξ in (Set.Icc (-B_ξ) B_ξ)ᶜ, ‖(8 : ℂ) * q46 ω ξ‖ *
        ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) := by
    rw [← setIntegral_union disjoint_compl_right measurableSet_Icc.compl
      hint_prod.integrableOn hint_prod.integrableOn, Set.union_compl_self, setIntegral_univ]
  have htail_bd : (∫ ξ in (Set.Icc (-B_ξ) B_ξ)ᶜ, ‖(8 : ℂ) * q46 ω ξ‖ *
        ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) ≤ Δ / 4 := by
    have hdom : IntegrableOn (fun ξ : ℝ => (8 * (dyadP.card : ℝ)) * ‖q46 ω ξ‖) (Set.Icc (-B_ξ) B_ξ)ᶜ volume :=
      ((q64 ω).1.const_mul _).integrableOn
    calc _ ≤ ∫ ξ in (Set.Icc (-B_ξ) B_ξ)ᶜ, (8 * (dyadP.card : ℝ)) * ‖q46 ω ξ‖ := by
          refine setIntegral_mono_on hint_prod.integrableOn hdom measurableSet_Icc.compl fun ξ _ => ?_
          rw [norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]
          calc 8 * ‖q46 ω ξ‖ * ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖
              ≤ 8 * ‖q46 ω ξ‖ * (dyadP.card : ℝ) := mul_le_mul_of_nonneg_left (hS_bd_triv ξ) (by positivity)
            _ = 8 * (dyadP.card : ℝ) * ‖q46 ω ξ‖ := by ring
      _ = (8 * (dyadP.card : ℝ)) * ∫ ξ in (Set.Icc (-B_ξ) B_ξ)ᶜ, ‖q46 ω ξ‖ := integral_const_mul _ _
      _ ≤ (8 * (dyadP.card : ℝ)) * (12000 * (2 * Real.pi) * (1 + |ω|) ^ 2 / B_ξ) :=
          mul_le_mul_of_nonneg_left (q46_tail_bound ω hBξ) (by positivity)
      _ ≤ Δ / 4 := htail_small
  have hbulk_pt : ∀ ξ ∈ Set.Icc (-B_ξ) B_ξ,
      ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖ ≤
        (dyadP.card : ℝ) * (C_grh * (if χ = 1 then 1 / (1 + |t + ξ|) else 0) +
          (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2)) := by
    intro ξ hξ
    calc ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖
        ≤ ∑ P ∈ dyadP, ‖q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖ := norm_sum_le _ _
      _ ≤ ∑ _P ∈ dyadP, (C_grh * (if χ = 1 then 1 / (1 + |t + ξ|) else 0) +
            (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2)) := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hPbounds := hdyad_bounds P hP
          have hP16 : 16 ≤ P := by exact_mod_cast (hPmin_pos.trans hPbounds.1)
          have hgrh := q2l_grh_bound_on_SP hC_grh hgrh_rec hP16 hPlo χ (t + ξ)
          refine hgrh.trans ?_
          have h1 : 1 / (P : ℝ) ≤ 1 / P_min :=
            div_le_div_of_nonneg_left zero_le_one (by linarith) hPbounds.1
          have h2 : (P : ℝ) ^ (-(1 / 4 : ℝ)) ≤ P_min ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hPbounds.1 (by norm_num)
          have hQpos : (0 : ℝ) < ((q * h : ℕ) : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q * h))
          have hQ1 : (1 : ℝ) ≤ ((q * h : ℕ) : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q * h))
          have hlog_nn : 0 ≤ Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |t + ξ| + (2 * P : ℝ))) := by
            refine Real.log_nonneg ?_
            nlinarith [abs_nonneg (t + ξ), Nat.cast_nonneg (α := ℝ) P]
          have hlog_le : Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |t + ξ| + (2 * P : ℝ))) ≤ L_log := by
            refine (Real.log_le_log (by positivity) ?_).trans (hlog_uni ξ hξ)
            nlinarith [hQpos, hPbounds.2]
          have h3 : (P : ℝ) ^ (-(1 / 4 : ℝ)) *
                Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |t + ξ| + (2 * P : ℝ))) ^ 2 ≤
              P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2 :=
            mul_le_mul h2 (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (by positivity)
          nlinarith [hC_grh]
      _ = (dyadP.card : ℝ) * (C_grh * (if χ = 1 then 1 / (1 + |t + ξ|) else 0) +
            (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hχ1 : χ = 1 := by
    by_contra hne
    have hbulk_bd : (∫ ξ in Set.Icc (-B_ξ) B_ξ, ‖(8 : ℂ) * q46 ω ξ‖ *
          ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) ≤ Δ / 4 := by
      let E : ℝ := (dyadP.card : ℝ) * (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2)
      have hE_nn : 0 ≤ E := by dsimp [E]; positivity
      have hdom : IntegrableOn (fun ξ : ℝ => (8 * E) * ‖q46 ω ξ‖) (Set.Icc (-B_ξ) B_ξ) volume :=
        ((q64 ω).1.const_mul _).integrableOn
      calc _ ≤ ∫ ξ in Set.Icc (-B_ξ) B_ξ, (8 * E) * ‖q46 ω ξ‖ := by
            refine setIntegral_mono_on hint_prod.integrableOn hdom measurableSet_Icc fun ξ hξ => ?_
            have hp := hbulk_pt ξ hξ
            rw [if_neg hne, mul_zero, zero_add] at hp
            rw [norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]
            calc 8 * ‖q46 ω ξ‖ * ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖
                ≤ 8 * ‖q46 ω ξ‖ * E := mul_le_mul_of_nonneg_left hp (by positivity)
              _ = 8 * E * ‖q46 ω ξ‖ := by ring
        _ = (8 * E) * ∫ ξ in Set.Icc (-B_ξ) B_ξ, ‖q46 ω ξ‖ := integral_const_mul _ _
        _ ≤ (8 * E) * ∫ ξ : ℝ, ‖q46 ω ξ‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (q64 ω).1 (ae_of_all _ fun _ => norm_nonneg _)) (by positivity)
        _ ≤ (8 * E) * (12020 * (1 + |ω|)) := mul_le_mul_of_nonneg_left (q64 ω).2 (by positivity)
        _ = 8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) *
              (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2) := by dsimp [E]; ring
        _ ≤ Δ / 4 := herr_small
    linarith [hbad, hmellin, hsplit_int, hbulk_bd, htail_bd]
  refine ⟨hχ1, ?_⟩
  by_contra hbig
  push Not at hbig
  have ht_pos : 0 < |t| := by
    have : 0 ≤ 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ := by positivity
    linarith
  have hmain_pt : ∀ ξ ∈ Set.Icc (-B_ξ) B_ξ, 1 / (1 + |t + ξ|) ≤ 2 / |t| := by
    intro ξ hξ
    have hξabs : |ξ| ≤ B_ξ := abs_le.mpr hξ
    have htri : |t| / 2 ≤ |t + ξ| := by
      have h1 : |t| ≤ |t + ξ| + |ξ| := by
        have := abs_add_le (t + ξ) (-ξ); simpa [add_neg_cancel_right, abs_neg] using this
      have : 0 ≤ 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ := by positivity
      linarith
    calc 1 / (1 + |t + ξ|) ≤ 1 / (|t| / 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ = 2 / |t| := by field_simp [ht_pos.ne']
  have hbulk_bd : (∫ ξ in Set.Icc (-B_ξ) B_ξ, ‖(8 : ℂ) * q46 ω ξ‖ *
        ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) ≤ Δ / 2 + Δ / 4 := by
    let M : ℝ := (dyadP.card : ℝ) * (C_grh * (2 / |t|) +
      (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2))
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    have hdom : IntegrableOn (fun ξ : ℝ => (8 * M) * ‖q46 ω ξ‖) (Set.Icc (-B_ξ) B_ξ) volume :=
      ((q64 ω).1.const_mul _).integrableOn
    have hle1 : (∫ ξ in Set.Icc (-B_ξ) B_ξ, ‖(8 : ℂ) * q46 ω ξ‖ *
          ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖) ≤
        (8 * M) * (12020 * (1 + |ω|)) := by
      calc _ ≤ ∫ ξ in Set.Icc (-B_ξ) B_ξ, (8 * M) * ‖q46 ω ξ‖ := by
            refine setIntegral_mono_on hint_prod.integrableOn hdom measurableSet_Icc fun ξ hξ => ?_
            have hp := hbulk_pt ξ hξ
            rw [if_pos hχ1] at hp
            have hp2 : ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖ ≤ M := by
              refine hp.trans (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (hmain_pt ξ hξ) hC_grh.le) le_rfl) (Nat.cast_nonneg _))
            rw [norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]
            calc 8 * ‖q46 ω ξ‖ * ‖∑ P ∈ dyadP, q2l (S_P P) (v_P P) (q * h) χ (t + ξ)‖
                ≤ 8 * ‖q46 ω ξ‖ * M := mul_le_mul_of_nonneg_left hp2 (by positivity)
              _ = 8 * M * ‖q46 ω ξ‖ := by ring
        _ = (8 * M) * ∫ ξ in Set.Icc (-B_ξ) B_ξ, ‖q46 ω ξ‖ := integral_const_mul _ _
        _ ≤ (8 * M) * ∫ ξ : ℝ, ‖q46 ω ξ‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (q64 ω).1 (ae_of_all _ fun _ => norm_nonneg _)) (by positivity)
        _ ≤ (8 * M) * (12020 * (1 + |ω|)) := mul_le_mul_of_nonneg_left (q64 ω).2 (by positivity)
    refine hle1.trans ?_
    have hmain_part : 8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * (C_grh * (2 / |t|)) ≤ Δ / 2 := by
      have h2B_nn : 0 ≤ 2 * B_ξ := by positivity
      have h1 : 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ < |t| := by linarith
      have h2 : 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh < |t| * Δ :=
        (div_lt_iff₀ hΔ).mp h1
      have h3 : 8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * (C_grh * (2 / |t|)) =
          (16 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh) / |t| := by ring
      rw [h3, div_le_iff₀ ht_pos]
      have h4 : |t| * (Δ / 2) = (|t| * Δ) / 2 := by ring
      linarith [h2, h4]
    have hsplitM : (8 * M) * (12020 * (1 + |ω|)) =
        8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * (C_grh * (2 / |t|)) +
        8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * (1 / P_min + C_grh * P_min ^ (-(1 / 4 : ℝ)) * L_log ^ 2) := by
      dsimp [M]; ring
    linarith
  linarith [hbad, hmellin, hsplit_int, hbulk_bd, htail_bd]
set_option maxHeartbeats 800000 in
lemma q72_char_mellin_bound
    {G2D : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℂ} {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hG_cont : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω : ℝ),
      Continuous (Function.uncurry (fun t u : ℝ => G2D q5e r_xh ω t u)))
    (hG_dec : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω t u : ℝ),
      ‖G2D q5e r_xh ω t u‖ ≤ C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)))
    (hG_sep : ∀ {r_xh ω Y X u1 u2 : ℝ}, 1 ≤ r_xh → 0 < Y → 0 < X →
      Y * X ≤ u1 → u1 ≤ 16 * (Y * X) → Y * X ≤ u2 → u2 ≤ 16 * (Y * X) →
      (q5e ((u1 - u2) / (Y * X / r_xh)) : ℂ) * q2h (-ω * ((u1 - u2) / (Y * X / r_xh))) =
        ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
          (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)))
    {A_set : Finset ℕ} {M N q h Z : ℕ} [NeZero q] [NeZero h] [NeZero (q * h)]
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hq : 1 ≤ q) (hh : 1 ≤ h) (hqZ : q ≤ Z)
    {V Y v0 ω : ℝ} (hV : 0 < V) (hY : 0 < Y)
    (hr : 1 ≤ ((M * N : ℕ) : ℝ) / (h : ℝ))
    (j_arc : ℤ) (η β : ℕ → ℂ)
    (hA_cop : ∀ a ∈ A_set, a.Coprime (q * h))
    (hA_rng : ∀ a ∈ A_set, Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (hβ_cop : ∀ n ∈ Finset.Ioc N (2 * N), β n ≠ 0 → n.Coprime h ∧ ∀ p ∈ n.primeFactors, Z < p) :
    let X : ℕ := M * N
    let r_xh : ℝ := (X : ℝ) / (h : ℝ)
    let K_sep : ℝ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun ω a b m n r s =>
      (q5e ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y)) : ℂ) *
        q2h (-ω * (((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y))
    let lift := DirichletCharacter.changeLevel (dvd_mul_right q h)
    ‖q72 A_set M N q h Z V Y v0 ω j_arc η β K_sep‖ ≤
      ((X : ℝ) * Y) ^ 2 * ((q : ℝ) / ((q * h).totient : ℝ)) *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t *
                q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t) *
                q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ := by
  intro X r_xh K_sep lift
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hr_pos : 0 < r_xh := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hYX_pos : 0 < Y * (X : ℝ) := mul_pos hY hX_pos
  have hG_int_t : ∀ u : ℝ, Integrable (fun t : ℝ => ‖G2D q5e r_xh ω t u‖) volume := by
    intro u
    have hc : Continuous (fun t : ℝ => ‖G2D q5e r_xh ω t u‖) :=
      ((hG_cont hr ω).comp (continuous_id.prodMk continuous_const)).norm
    have hdom : Integrable (fun t : ℝ => (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) * (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ))) volume :=
      (inv_sq_full_integral (mul_pos hpi hr_pos)).1.const_mul _
    refine hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hG_dec hr ω t u).trans_eq (by ring)
  have hG_int_u : Integrable (fun u : ℝ => ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖) volume := by
    have hint_t_le : ∀ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ ≤
        (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (4 * Real.pi * r_xh)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)) := by
      intro u
      have hdom := (inv_sq_full_integral (mul_pos hpi hr_pos))
      calc ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖
          ≤ ∫ t : ℝ, (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) *
              (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) :=
            integral_mono (hG_int_t u) (hdom.1.const_mul _) fun t => (hG_dec hr ω t u).trans_eq (by ring)
        _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) *
              ∫ t : ℝ, (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) := integral_const_mul _ _
        _ ≤ (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) *
              (2 * (2 * Real.pi * r_xh)) :=
            mul_le_mul_of_nonneg_left hdom.2 (by positivity)
        _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (4 * Real.pi * r_xh)) *
              (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)) := by ring
    have hmeas : AEStronglyMeasurable (fun u : ℝ => ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖) volume := by
      have hc : Continuous (fun p : ℝ × ℝ => ‖G2D q5e r_xh ω p.2 p.1‖) :=
        ((hG_cont hr ω).comp continuous_swap).norm
      exact hc.aestronglyMeasurable.integral_prod_right'
    refine ((inv_sq_full_integral hpi).1.const_mul
      (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (4 * Real.pi * r_xh))).mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hint_t_le u
  have hcop_qh : ∀ k : ℕ, 0 < k → k.Coprime h → (∀ p ∈ k.primeFactors, Z < p) → k.Coprime (q * h) := by
    intro k hk hkh hkr
    refine Nat.coprime_mul_iff_right.mpr ⟨?_, hkh⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_k : Z < p := hkr p (Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans (Nat.gcd_dvd_left k q), hk.ne'⟩)
    have hp_q : p ≤ q := Nat.le_of_dvd (by omega) (hdvd.trans (Nat.gcd_dvd_right k q))
    omega
  have hcpow3 : ∀ (x y z : ℕ) (c : ℂ), ((x * y * z : ℕ) : ℂ) ^ c = (x : ℂ) ^ c * (y : ℂ) ^ c * (z : ℂ) ^ c := by
    intro x y z c
    rw [nat_mul_cpow (x * y) z c, nat_mul_cpow x y c]
  have hstar_pow : ∀ (v : ℝ) {r : ℕ}, 0 < r → star ((r : ℂ) ^ ((v : ℂ) * Complex.I)) = (r : ℂ) ^ (((-v : ℝ) : ℂ) * Complex.I) := by
    intro v r hr_pos
    rw [Complex.star_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hr_pos.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hr_pos.ne'), ← Complex.exp_conj]
    congr 1
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_natCast r,
      ← Complex.ofReal_log (Nat.cast_nonneg r), Complex.conj_ofReal]
    push_cast; ring
  have hlift_inv : ∀ ψ₂ : DirichletCharacter ℂ q, (lift ψ₂)⁻¹ = lift ψ₂⁻¹ := fun ψ₂ =>
    (map_inv (DirichletCharacter.changeLevel (dvd_mul_right q h)) ψ₂).symm
  let B1 (χ : DirichletCharacter ℂ (q * h)) (ψ₁ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
    q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t * q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t
  let B2 (χ : DirichletCharacter ℂ (q * h)) (ξ ψ₂ : DirichletCharacter ℂ q) (s : ℝ) : ℂ :=
    q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) s *
      q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ s * q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ s
  let F_int (ξ ψ₁ ψ₂ : DirichletCharacter ℂ q) (u t : ℝ) : ℂ :=
    G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
      ∑ χ : DirichletCharacter ℂ (q * h), q2a q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)
  have hq72_eq : q72 A_set M N q h Z V Y v0 ω j_arc η β K_sep =
      ((((X : ℝ) * Y : ℝ) : ℂ) ^ 2) *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t := by
    let term_raw (a b m r n s : ℕ) : ℂ :=
      η a * η b * (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
        star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
        q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
        (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((-(j_arc : ℝ)) * (b : ℝ) / (q : ℝ)) *
          q2h ((j_arc : ℝ) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) *
          K_sep ω a b m n r s)
    let term_int (ξ ψ₁ ψ₂ : DirichletCharacter ℂ q) (a b m r n s : ℕ) (u t : ℝ) : ℂ :=
      G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
        ∑ χ : DirichletCharacter ℂ (q * h), q2a q h j_arc χ ξ ψ₁ ψ₂ *
          (η b * q2h (-ω * (b : ℝ) / Y) * (χ * lift ψ₁) (b : ZMod (q * h)) * (b : ℂ) ^ ((t : ℂ) * Complex.I) *
           (χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
            q25 Z m * (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I)) *
           (β n * χ (n : ZMod (q * h)) * (n : ℂ) ^ ((t : ℂ) * Complex.I))) *
          (η a * q2h (-(-ω) * (a : ℝ) / Y) * ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (a : ZMod (q * h)) *
            (a : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) *
           ((χ * lift ξ)⁻¹ (r : ZMod (q * h)) * (if r.Coprime h then (1 : ℂ) else 0) *
            ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r *
            (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I)) *
           (star (β s) * (χ * lift ξ)⁻¹ (s : ZMod (q * h)) * (s : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)))
    have hpt : ∀ a ∈ A_set, ∀ b ∈ A_set, ∀ m ∈ Finset.Ioc M (2 * M), ∀ r ∈ Finset.Ioc M (2 * M),
        ∀ n ∈ Finset.Ioc N (2 * N), ∀ s ∈ Finset.Ioc N (2 * N),
        term_raw a b m r n s =
          ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
            ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t := by
      intro a ha b hb m hm r hr_m n hn s hs
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hr_pos' : 0 < r := by have := (Finset.mem_Ioc.mp hr_m).1; omega
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hs_pos : 0 < s := by have := (Finset.mem_Ioc.mp hs).1; omega
      by_cases hnz : (m.Coprime h ∧ ∀ p ∈ m.primeFactors, Z < p) ∧
          (r.Coprime h ∧ ∀ p ∈ r.primeFactors, Z < p) ∧ β n ≠ 0 ∧ β s ≠ 0
      · rcases hnz with ⟨⟨hmc, hmr⟩, ⟨hrc, hrr⟩, hbn, hbs⟩
        have hKsep_eq : K_sep ω a b m n r s =
            ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
              (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
              (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
              (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) := by
          have hu1_lo : Y * (X : ℝ) ≤ ((b * m * n : ℕ) : ℝ) := by
            have hb1 := (hA_rng b hb).1
            have hm1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le
            have hn1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc Y * ((M : ℝ) * (N : ℝ)) = Y * (M : ℝ) * (N : ℝ) := by ring
              _ ≤ (b : ℝ) * (m : ℝ) * (n : ℝ) :=
                  mul_le_mul (mul_le_mul hb1 hm1 (by positivity) (by positivity)) hn1 (by positivity) (by positivity)
          have hu1_hi : ((b * m * n : ℕ) : ℝ) ≤ 16 * (Y * (X : ℝ)) := by
            have hb2 := (hA_rng b hb).2
            have hm2 : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).2
            have hn2 : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc (b : ℝ) * (m : ℝ) * (n : ℝ) ≤ (4 * Y) * (2 * (M : ℝ)) * (2 * (N : ℝ)) :=
                  mul_le_mul (mul_le_mul hb2 hm2 (by positivity) (by positivity)) hn2 (by positivity) (by positivity)
              _ = 16 * (Y * ((M : ℝ) * (N : ℝ))) := by ring
          have hu2_lo : Y * (X : ℝ) ≤ ((a * r * s : ℕ) : ℝ) := by
            have ha1 := (hA_rng a ha).1
            have hr1 : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).1.le
            have hs1 : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hs).1.le
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc Y * ((M : ℝ) * (N : ℝ)) = Y * (M : ℝ) * (N : ℝ) := by ring
              _ ≤ (a : ℝ) * (r : ℝ) * (s : ℝ) :=
                  mul_le_mul (mul_le_mul ha1 hr1 (by positivity) (by positivity)) hs1 (by positivity) (by positivity)
          have hu2_hi : ((a * r * s : ℕ) : ℝ) ≤ 16 * (Y * (X : ℝ)) := by
            have ha2 := (hA_rng a ha).2
            have hr2 : (r : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).2
            have hs2 : (s : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hs).2
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc (a : ℝ) * (r : ℝ) * (s : ℝ) ≤ (4 * Y) * (2 * (M : ℝ)) * (2 * (N : ℝ)) :=
                  mul_le_mul (mul_le_mul ha2 hr2 (by positivity) (by positivity)) hs2 (by positivity) (by positivity)
              _ = 16 * (Y * ((M : ℝ) * (N : ℝ))) := by ring
          have hsep := hG_sep (ω := ω) hr hY hX_pos hu1_lo hu1_hi hu2_lo hu2_hi
          have hden : Y * (X : ℝ) / r_xh = (h : ℝ) * Y := by
            dsimp only [r_xh]; field_simp [hh_pos.ne', hX_pos.ne']
          have hsub : ((b * m * n : ℕ) : ℝ) - ((a * r * s : ℕ) : ℝ) =
              (((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [hden, hsub, ← mul_div_assoc] at hsep
          simpa [K_sep, r_xh, X] using hsep
        have hqgu := qgu q h j_arc (hA_cop a ha) (hA_cop b hb)
          (hcop_qh m hm_pos hmc hmr) (hcop_qh n hn_pos (hβ_cop n hn hbn).1 (hβ_cop n hn hbn).2)
          (hcop_qh r hr_pos' hrc hrr) (hcop_qh s hs_pos (hβ_cop s hs hbs).1 (hβ_cop s hs hbs).2)
        dsimp only [term_raw]
        rw [hKsep_eq]
        let I_int : ℂ := ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
          (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
          (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))
        change _ * (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((-(j_arc : ℝ)) * (b : ℝ) / (q : ℝ)) *
              q2h ((j_arc : ℝ) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int) = _
        rw [show q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((-(j_arc : ℝ)) * (b : ℝ) / (q : ℝ)) *
              q2h ((j_arc : ℝ) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int =
            (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((-(j_arc : ℝ)) * (b : ℝ) / (q : ℝ)) *
              q2h ((j_arc : ℝ) * (a : ℝ) / (q : ℝ))) *
              (q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int) by ring, hqgu]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ψ₁ _ => Finset.sum_congr rfl fun ψ₂ _ => ?_
        have hpull : ∀ C0 : ℂ, C0 * I_int =
            ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
              (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
              (C0 * (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
                (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))) := fun C0 => by
          dsimp only [I_int]
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only; rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
        have hrearr : (∑ χ : DirichletCharacter ℂ (q * h),
              η a * η b * (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
                star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
              (q2a q h j_arc χ ξ ψ₁ ψ₂ * ((χ * lift ψ₁) (b : ZMod (q * h)) * χ (m : ZMod (q * h)) * χ (n : ZMod (q * h))) *
                star ((χ * lift ξ * lift ψ₂) (a : ZMod (q * h)) * (χ * lift ξ) (r : ZMod (q * h)) *
                  (χ * lift ξ) (s : ZMod (q * h))) *
                (q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int))) =
            (∑ χ : DirichletCharacter ℂ (q * h),
              η a * η b * (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
                star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
              q2a q h j_arc χ ξ ψ₁ ψ₂ * ((χ * lift ψ₁) (b : ZMod (q * h)) * χ (m : ZMod (q * h)) * χ (n : ZMod (q * h))) *
              star ((χ * lift ξ * lift ψ₂) (a : ZMod (q * h)) * (χ * lift ξ) (r : ZMod (q * h)) *
                (χ * lift ξ) (s : ZMod (q * h))) *
              q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y)) * I_int := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hrearr, hpull]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [term_int]
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hmp : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
            (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]; congr 1; push_cast; ring
        have hrp : (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) ^ (((-v0 : ℝ) : ℂ) * Complex.I) * (r : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hr_pos'.ne')]; congr 1; push_cast; ring
        have hst1 : star (if r.Coprime h then (1 : ℂ) else 0) = if r.Coprime h then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        have hst2 : star (q25 Z r) = q25 Z r := by unfold q25; split_ifs <;> simp
        have hst3 : star (((ArithmeticFunction.moebius r : ℤ) : ℂ)) = ((ArithmeticFunction.moebius r : ℤ) : ℂ) := by
          simp [Complex.star_def]
        have hq2 : q2h (-(-ω) * (a : ℝ) / Y) = q2h (ω * (a : ℝ) / Y) := by congr 1; ring
        rw [hcpow3 b m n, hcpow3 a r s, hmp, hrp, hq2]
        simp only [star_mul', q6l, mul_inv, MulChar.mul_apply, hlift_inv, hst1, hst2, hst3, hstar_pow v0 hr_pos']
        ring
      ·
        have hzero : ((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
              q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I) = 0) ∨
            ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
              q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I) = 0) ∨
            β n = 0 ∨ β s = 0 := by
          by_cases h1 : m.Coprime h ∧ ∀ p ∈ m.primeFactors, Z < p
          · by_cases h2 : r.Coprime h ∧ ∀ p ∈ r.primeFactors, Z < p
            · by_cases h3 : β n ≠ 0
              · right; right; right; by_contra h4; exact hnz ⟨h1, h2, h3, h4⟩
              · right; right; left; exact not_not.mp h3
            · right; left
              by_cases hrc : r.Coprime h
              · have hnr : ¬ ∀ p ∈ r.primeFactors, Z < p := fun h' => h2 ⟨hrc, h'⟩
                have : q25 Z r = 0 := if_neg hnr
                rw [this]; ring
              · simp [hrc]
          · left
            by_cases hmc : m.Coprime h
            · have hnm : ¬ ∀ p ∈ m.primeFactors, Z < p := fun h' => h1 ⟨hmc, h'⟩
              have : q25 Z m = 0 := if_neg hnm
              rw [this]; ring
            · simp [hmc]
        have hlhs0 : term_raw a b m r n s = 0 := by
          dsimp only [term_raw]
          rcases hzero with h0 | h0 | h0 | h0
          · rw [h0]; ring
          · rw [h0, star_zero]; ring
          · rw [h0]; ring
          · rw [h0, star_zero]; ring
        have hrhs0 : ∀ ξ ψ₁ ψ₂ u t, term_int ξ ψ₁ ψ₂ a b m r n s u t = 0 := by
          intro ξ ψ₁ ψ₂ u t
          dsimp only [term_int]
          apply mul_eq_zero_of_right
          refine Finset.sum_eq_zero fun χ _ => ?_
          have hmp : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
              (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
            rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]; congr 1; push_cast; ring
          have hrp : (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
              star ((r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * (r : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) := by
            rw [hstar_pow v0 hr_pos', ← Complex.cpow_add _ _ (by exact_mod_cast hr_pos'.ne')]; congr 1; push_cast; ring
          rcases hzero with h0 | h0 | h0 | h0
          · have : (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                q25 Z m * (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) = 0 := by
              rw [hmp, ← mul_assoc, h0, zero_mul]
            rw [show χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m *
                (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
                χ (m : ZMod (q * h)) * ((if m.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m *
                (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I)) by ring, this]; simp
          · have hst0 : star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) = 0 := by rw [h0, star_zero]
            have hst1 : star (if r.Coprime h then (1 : ℂ) else 0) = if r.Coprime h then (1 : ℂ) else 0 := by
              split_ifs <;> simp
            have hst2 : star (q25 Z r) = q25 Z r := by unfold q25; split_ifs <;> simp
            have hst3 : star (((ArithmeticFunction.moebius r : ℤ) : ℂ)) = ((ArithmeticFunction.moebius r : ℤ) : ℂ) := by
              simp [Complex.star_def]
            have hst_r : (if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * star ((r : ℂ) ^ ((v0 : ℂ) * Complex.I)) = 0 := by
              simp only [star_mul', hst1, hst2, hst3] at hst0
              linear_combination hst0
            have : (if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) = 0 := by
              rw [hrp, ← mul_assoc, hst_r, zero_mul]
            rw [show (χ * lift ξ)⁻¹ (r : ZMod (q * h)) * (if r.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r *
                (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
                (χ * lift ξ)⁻¹ (r : ZMod (q * h)) * ((if r.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r *
                (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I)) by ring, this]; simp
          · simp [h0]
          · simp [h0]
        rw [hlhs0]
        symm
        refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ψ₁ _ => Finset.sum_eq_zero fun ψ₂ _ => ?_
        simp [hrhs0 ξ ψ₁ ψ₂]
    have hterm_int : ∀ ξ ψ₁ ψ₂ a b m r n s,
        a ∈ A_set → b ∈ A_set → m ∈ Finset.Ioc M (2 * M) → r ∈ Finset.Ioc M (2 * M) →
        n ∈ Finset.Ioc N (2 * N) → s ∈ Finset.Ioc N (2 * N) →
        (∀ u : ℝ, Integrable (fun t : ℝ => term_int ξ ψ₁ ψ₂ a b m r n s u t) volume) ∧
        Integrable (fun u : ℝ => ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t) volume := by
      intro ξ ψ₁ ψ₂ a b m r n s ha hb hm hr_m hn hs
      have ha_pos : 0 < a := by
        have := (hA_rng a ha).1; exact_mod_cast (by linarith : (0 : ℝ) < (a : ℝ))
      have hb_pos : 0 < b := by
        have := (hA_rng b hb).1; exact_mod_cast (by linarith : (0 : ℝ) < (b : ℝ))
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hr_pos' : 0 < r := by have := (Finset.mem_Ioc.mp hr_m).1; omega
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hs_pos : 0 < s := by have := (Finset.mem_Ioc.mp hs).1; omega
      let C0 : ℂ := ∑ χ : DirichletCharacter ℂ (q * h), q2a q h j_arc χ ξ ψ₁ ψ₂ *
        (η b * q2h (-ω * (b : ℝ) / Y) * (χ * lift ψ₁) (b : ZMod (q * h)) *
          χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I) *
          β n * χ (n : ZMod (q * h))) *
        (η a * q2h (-(-ω) * (a : ℝ) / Y) * ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (a : ZMod (q * h)) *
          (χ * lift ξ)⁻¹ (r : ZMod (q * h)) * (if r.Coprime h then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r * (r : ℂ) ^ (((-v0 : ℝ) : ℂ) * Complex.I) *
          star (β s) * (χ * lift ξ)⁻¹ (s : ZMod (q * h)))
      have hfac : ∀ u t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t =
          C0 * (G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))) := by
        intro u t
        dsimp only [term_int, C0]
        rw [hcpow3 b m n, hcpow3 a r s, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hmp : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
            (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]; congr 1; push_cast; ring
        have hrp : (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) ^ (((-v0 : ℝ) : ℂ) * Complex.I) * (r : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hr_pos'.ne')]; congr 1; push_cast; ring
        rw [hmp, hrp]; ring
      have hbmn_pos : (0 : ℝ) < ((b * m * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hb_pos hm_pos) hn_pos
      have hars_pos : (0 : ℝ) < ((a * r * s : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos ha_pos hr_pos') hs_pos
      have hcont_ut : Continuous (fun p : ℝ × ℝ =>
          G2D q5e r_xh ω p.2 p.1 * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((p.2 : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) := by
        have h1 : Continuous (fun p : ℝ × ℝ => G2D q5e r_xh ω p.2 p.1) :=
          (hG_cont hr ω).comp continuous_swap
        have h2 : Continuous (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) := by
          have heq : (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) =
              fun p => Complex.exp (Complex.log ((Y * (X : ℝ) : ℝ) : ℂ) * (-(p.1 : ℂ) * Complex.I)) := by
            funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hYX_pos.ne') _
          rw [heq]; fun_prop
        have h3 : Continuous (fun p : ℝ × ℝ => (((b * m * n : ℕ) : ℂ) ^ ((p.2 : ℂ) * Complex.I))) := by
          have heq : (fun p : ℝ × ℝ => (((b * m * n : ℕ) : ℂ) ^ ((p.2 : ℂ) * Complex.I))) =
              fun p => Complex.exp (Complex.log ((b * m * n : ℕ) : ℂ) * ((p.2 : ℂ) * Complex.I)) := by
            funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hbmn_pos.ne') _
          rw [heq]; fun_prop
        have h4 : Continuous (fun p : ℝ × ℝ => (((a * r * s : ℕ) : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) := by
          have heq : (fun p : ℝ × ℝ => (((a * r * s : ℕ) : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) =
              fun p => Complex.exp (Complex.log ((a * r * s : ℕ) : ℂ) * (((p.1 - p.2 : ℝ) : ℂ) * Complex.I)) := by
            funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hars_pos.ne') _
          rw [heq]; fun_prop
        exact ((h1.mul h2).mul h3).mul h4
      have hnorm_phase : ∀ u t : ℝ,
          ‖G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))‖ = ‖G2D q5e r_xh ω t u‖ := by
        intro u t
        rw [norm_mul, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hYX_pos,
          norm_nat_cpow_I (Nat.mul_pos (Nat.mul_pos hb_pos hm_pos) hn_pos) t,
          norm_nat_cpow_I (Nat.mul_pos (Nat.mul_pos ha_pos hr_pos') hs_pos) (u - t)]
        simp [Complex.mul_I_re]
      have ht_int : ∀ u : ℝ, Integrable (fun t : ℝ => term_int ξ ψ₁ ψ₂ a b m r n s u t) volume := by
        intro u
        simp_rw [hfac u]
        refine ((hG_int_t u).mono' (hcont_ut.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => (hnorm_phase u t).le)).const_mul C0
      refine ⟨ht_int, ?_⟩
      have hu_int : Integrable (fun u : ℝ => ∫ t : ℝ, G2D q5e r_xh ω t u *
            (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))) volume := by
        refine hG_int_u.mono' hcont_ut.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun u => ?_)
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => hnorm_phase u t)
      have heq_u : (fun u : ℝ => ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t) =
          fun u => C0 * ∫ t : ℝ, G2D q5e r_xh ω t u *
            (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) := by
        funext u; rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall (hfac u))
      rw [heq_u]
      exact hu_int.const_mul C0
    have hint_fin_aux : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
        (∀ i ∈ s, Integrable (f i) volume) →
        ((∑ i ∈ s, ∫ x : ℝ, f i x) = ∫ x : ℝ, ∑ i ∈ s, f i x) ∧
        Integrable (fun x : ℝ => ∑ i ∈ s, f i x) volume := by
      intro ι s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        obtain ⟨hsum_eq, hsum_int⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
        have ha_int := hf a (Finset.mem_cons_self a s)
        have heq_f : (fun x : ℝ => ∑ i ∈ Finset.cons a s ha, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
          funext x; rw [Finset.sum_cons]
        refine ⟨?_, by rw [heq_f]; exact ha_int.add hsum_int⟩
        rw [Finset.sum_cons, hsum_eq, ← integral_add ha_int hsum_int, heq_f]
    unfold q72
    have hraw : (∑ a ∈ A_set, ∑ b ∈ A_set, η a * η b *
          ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
              q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
              star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
              q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
              (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((-(j_arc : ℝ)) * (b : ℝ) / (q : ℝ)) *
                q2h ((j_arc : ℝ) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) *
                K_sep ω a b m n r s)) =
        ∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), term_raw a b m r n s := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => by dsimp only [term_raw]; ring
    rw [hraw]
    have hsubst : (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), term_raw a b m r n s) =
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
            ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
              ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t := by
      trans (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
              ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t)
      · exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
          Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr_m =>
            Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs => hpt a ha b hb m hm r hr_m n hn s hs
      · simp_rw [Finset.sum_comm (s := Finset.Ioc N (2 * N)) (t := (Finset.univ : Finset (DirichletCharacter ℂ q)))]
        simp_rw [Finset.sum_comm (s := Finset.Ioc M (2 * M)) (t := (Finset.univ : Finset (DirichletCharacter ℂ q)))]
        simp_rw [Finset.sum_comm (s := A_set) (t := (Finset.univ : Finset (DirichletCharacter ℂ q)))]
    rw [hsubst, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ₂ _ => ?_
    let S6 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := A_set ×ˢ (A_set ×ˢ (Finset.Ioc M (2 * M) ×ˢ (Finset.Ioc M (2 * M) ×ˢ
      (Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N)))))
    have hprod_sum : (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t) =
        ∑ p ∈ S6, ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 u t := by
      simp only [S6, Finset.sum_product]
    have hsum_u := (hint_fin_aux S6 (fun (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) u =>
        ∫ t : ℝ, term_int ξ ψ₁ ψ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 u t) (fun p hp => by
      dsimp only [S6] at hp; simp only [Finset.mem_product] at hp
      exact (hterm_int ξ ψ₁ ψ₂ _ _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2)).1
    rw [hprod_sum, hsum_u]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have hsum_t := (hint_fin_aux S6 (fun (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) t =>
        term_int ξ ψ₁ ψ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 u t) (fun p hp => by
      dsimp only [S6] at hp; simp only [Finset.mem_product] at hp
      exact (hterm_int ξ ψ₁ ψ₂ _ _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).1 u)).1
    rw [hsum_t]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [F_int, B1, B2, q34, q2w, q30]
    simp only [S6, Finset.sum_product]
    dsimp only [term_int]
    simp_rw [← Finset.mul_sum]
    have hV_ne : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
    have hY_ne : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hX_eq : ((X : ℝ) : ℂ) = (M : ℂ) * (N : ℂ) := by dsimp [X]; push_cast; rfl
    have hswapχ : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → DirichletCharacter ℂ (q * h) → ℂ),
        (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), ∑ χ : DirichletCharacter ℂ (q * h), f a b m r n s χ) =
        ∑ χ : DirichletCharacter ℂ (q * h), ∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M),
          ∑ r ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), f a b m r n s χ := by
      intro f
      simp_rw [Finset.sum_comm (s := Finset.Ioc N (2 * N)) (t := (Finset.univ : Finset (DirichletCharacter ℂ (q * h))))]
      simp_rw [Finset.sum_comm (s := Finset.Ioc M (2 * M)) (t := (Finset.univ : Finset (DirichletCharacter ℂ (q * h))))]
      simp_rw [Finset.sum_comm (s := A_set) (t := (Finset.univ : Finset (DirichletCharacter ℂ (q * h))))]
    rw [hswapχ]
    have hmlc : ∀ a b c : ℂ, a * (b * c) = b * (a * c) := fun a b c => by ring
    rw [hmlc (((V ^ 2 : ℝ) : ℂ)⁻¹), hmlc ((((X : ℝ) * Y : ℝ) : ℂ) ^ 2)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have h6fac : ∀ (c0 : ℂ) (f1 f2 f3 f4 f5 f6 : ℕ → ℂ),
        (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            c0 * (f2 b * f3 m * f5 n) * (f1 a * f4 r * f6 s)) =
        c0 * ((∑ b ∈ A_set, f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n)) *
             ((∑ a ∈ A_set, f1 a) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) := by
      intro c0 f1 f2 f3 f4 f5 f6
      have h1 : ∀ a b m r n,
          (∑ s ∈ Finset.Ioc N (2 * N), c0 * (f2 b * f3 m * f5 n) * (f1 a * f4 r * f6 s)) =
          (c0 * f1 a * f2 b * f3 m * f4 r * f5 n) * ∑ s ∈ Finset.Ioc N (2 * N), f6 s := fun a b m r n => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      have h2 : ∀ a b m r,
          (∑ n ∈ Finset.Ioc N (2 * N), (c0 * f1 a * f2 b * f3 m * f4 r * f5 n) * ∑ s ∈ Finset.Ioc N (2 * N), f6 s) =
          (c0 * f1 a * f2 b * f3 m * f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a b m r => by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h3 : ∀ a b m,
          (∑ r ∈ Finset.Ioc M (2 * M), (c0 * f1 a * f2 b * f3 m * f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) =
          (c0 * f1 a * f2 b * f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a b m => by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have h4 : ∀ a b,
          (∑ m ∈ Finset.Ioc M (2 * M), (c0 * f1 a * f2 b * f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) =
          (c0 * f1 a * f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a b => by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have h5 : ∀ a,
          (∑ b ∈ A_set, (c0 * f1 a * f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) =
          (c0 * f1 a) * (∑ b ∈ A_set, f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a => by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [h1, h2, h3, h4, h5]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h6fac]
    rw [Complex.ofReal_mul, hX_eq]
    push_cast
    field_simp [hV_ne, hY_ne, hM_ne, hN_ne]
  rw [hq72_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ((X : ℝ) * Y) ^ 2 * ‖∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t‖
      ≤ ((X : ℝ) * Y) ^ 2 * ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ‖∫ u : ℝ, ∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t‖ :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))) (sq_nonneg _)
    _ ≤ ((X : ℝ) * Y) ^ 2 * ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, ((q : ℝ) / ((q * h).totient : ℝ)) *
            (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ψ₁ _ =>
          Finset.sum_le_sum fun ψ₂ _ => ?_) (sq_nonneg _)
        have hB_bound : ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ (χ : DirichletCharacter ℂ (q * h)) (u t : ℝ),
            ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖ ≤ M_B := by
          let M_η : ℝ := (∑ a ∈ A_set, ‖η a‖) / (Y * V)
          let M_β : ℝ := (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖) / (N : ℝ)
          refine ⟨(M_η * 1 * M_β) * (M_η * 1 * M_β), by positivity, fun χ u t => ?_⟩
          have hq34_bd : ∀ (ω' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
              ‖q34 A_set V Y ω' η (q * h) χ' s‖ ≤ M_η := by
            intro ω' χ' s
            unfold q34
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hY hV).le, inv_mul_eq_div]
            refine div_le_div_of_nonneg_right ?_ (mul_pos hY hV).le
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
            have hb_pos : 0 < b := by exact_mod_cast (by linarith [(hA_rng b hb).1] : (0 : ℝ) < (b : ℝ))
            rw [norm_mul, norm_mul, norm_mul, norm_nat_cpow_I hb_pos s, mul_one]
            have hq2h : ‖q2h (-ω' * (b : ℝ) / Y)‖ = 1 := by
              unfold q2h; rw [Complex.norm_exp]; simp
            rw [hq2h, mul_one]
            exact mul_le_of_le_one_right (norm_nonneg _) (χ'.norm_le_one _)
          have hq2w_bd : ∀ (v0' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
              ‖q2w M h Z v0' (q * h) χ' s‖ ≤ 1 := by
            intro v0' χ' s
            unfold q2w
            have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
            rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_one hMpos]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ m ∈ Finset.Ioc M (2 * M), ‖χ' (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) *
                    ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m * (m : ℂ) ^ (((s + v0' : ℝ) : ℂ) * Complex.I)‖
                ≤ ∑ _m ∈ Finset.Ioc M (2 * M), (1 : ℝ) := Finset.sum_le_sum fun m hm => by
                  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
                  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_nat_cpow_I hm_pos (s + v0'), mul_one]
                  have h1 := χ'.norm_le_one (m : ZMod (q * h))
                  have h2 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
                  have h3 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le_one m
                  have h4 : ‖q25 Z m‖ ≤ 1 := by unfold q25; split_ifs <;> simp
                  calc _ ≤ 1 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
                        h3 (norm_nonneg _) (by norm_num)) h4 (norm_nonneg _) (by norm_num)
                    _ = 1 := by ring
              _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc]; simp; omega
          have hq30_bd : ∀ (β' : ℕ → ℂ) (hβ' : ∀ n ∈ Finset.Ioc N (2 * N), ‖β' n‖ = ‖β n‖)
              (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
              ‖q30 N β' (q * h) χ' s‖ ≤ M_β := by
            intro β' hβ' χ' s
            unfold q30
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
            rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
            refine div_le_div_of_nonneg_right ?_ hNpos.le
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
            rw [norm_mul, norm_mul, hβ' n hn, norm_nat_cpow_I hn_pos s, mul_one]
            exact mul_le_of_le_one_right (norm_nonneg _) (χ'.norm_le_one _)
          have hB1 : ‖B1 χ ψ₁ t‖ ≤ M_η * 1 * M_β := by
            dsimp only [B1]; rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul (hq34_bd ω _ t) (hq2w_bd v0 χ t) (norm_nonneg _) (by positivity))
              (hq30_bd β (fun _ _ => rfl) χ t) (norm_nonneg _) (by positivity)
          have hB2 : ‖B2 χ ξ ψ₂ (u - t)‖ ≤ M_η * 1 * M_β := by
            dsimp only [B2]; rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul (hq34_bd (-ω) _ (u - t)) (hq2w_bd (-v0) _ (u - t)) (norm_nonneg _) (by positivity))
              (hq30_bd (fun n => star (β n)) (fun n _ => norm_star _) _ (u - t)) (norm_nonneg _) (by positivity)
          exact mul_le_mul hB1 hB2 (norm_nonneg _) (by positivity)
        obtain ⟨M_B, hMB_nn, hMB⟩ := hB_bound
        have hA_pos : ∀ b ∈ A_set, 0 < b := fun b hb => by
          exact_mod_cast (by linarith [(hA_rng b hb).1] : (0 : ℝ) < (b : ℝ))
        have hcont_B1 : ∀ χ, Continuous (fun s : ℝ => B1 χ ψ₁ s) := fun χ =>
          ((continuous_q34 A_set hA_pos V Y ω η (q * h) (χ * lift ψ₁)).mul
            (continuous_q2w M h Z v0 (q * h) χ)).mul (continuous_q30 N β (q * h) χ)
        have hcont_B2 : ∀ χ, Continuous (fun s : ℝ => B2 χ ξ ψ₂ s) := fun χ =>
          ((continuous_q34 A_set hA_pos V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹)).mul
            (continuous_q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹)).mul
            (continuous_q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹)
        have hcont_B : Continuous (fun p : ℝ × ℝ =>
            ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ p.2‖ * ‖B2 χ ξ ψ₂ (p.1 - p.2)‖) :=
          continuous_sum_finset Finset.univ _ fun χ _ =>
            ((hcont_B1 χ).comp continuous_snd).norm.mul
              ((hcont_B2 χ).comp (continuous_fst.sub continuous_snd)).norm
        have hrhs_int_t : ∀ u : ℝ, Integrable (fun t : ℝ =>
            ((q : ℝ) / ((q * h).totient : ℝ)) *
              (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)) volume := by
          intro u
          have hc : Continuous (fun t : ℝ => ((q : ℝ) / ((q * h).totient : ℝ)) *
              (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)) := by
            have hc1 : Continuous (fun t : ℝ => ‖G2D q5e r_xh ω t u‖) :=
              ((hG_cont hr ω).comp (continuous_id.prodMk (continuous_const (y := u)))).norm
            have hc2 : Continuous (fun t : ℝ => ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) :=
              continuous_sum_finset Finset.univ _ fun χ _ =>
                (hcont_B1 χ).norm.mul ((hcont_B2 χ).comp (continuous_const.sub continuous_id)).norm
            exact continuous_const.mul (hc1.mul hc2)
          have hdom := (hG_int_t u).const_mul (((q : ℝ) / ((q * h).totient : ℝ)) *
            ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B))
          refine hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have hsum_le : (∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) ≤
              (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by
            calc _ ≤ ∑ _χ : DirichletCharacter ℂ (q * h), M_B := Finset.sum_le_sum fun χ _ => hMB χ u t
              _ = (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by simp [Finset.sum_const]
          calc ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)
              ≤ ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ *
                  ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)) (by positivity)
            _ = ((q : ℝ) / ((q * h).totient : ℝ)) * ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B) *
                  ‖G2D q5e r_xh ω t u‖ := by ring
        have hrhs_int_u : Integrable (fun u : ℝ => ∫ t : ℝ, ((q : ℝ) / ((q * h).totient : ℝ)) *
            (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)) volume := by
          have hc : Continuous (fun p : ℝ × ℝ => ((q : ℝ) / ((q * h).totient : ℝ)) *
              (‖G2D q5e r_xh ω p.2 p.1‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ p.2‖ * ‖B2 χ ξ ψ₂ (p.1 - p.2)‖)) :=
            continuous_const.mul (((hG_cont hr ω).comp continuous_swap).norm.mul hcont_B)
          have hdom := hG_int_u.const_mul (((q : ℝ) / ((q * h).totient : ℝ)) *
            ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B))
          refine hdom.mono' hc.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity), ← integral_const_mul]
          refine integral_mono (hrhs_int_t u) ((hG_int_t u).const_mul _) fun t => ?_
          have hsum_le : (∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) ≤
              (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by
            calc _ ≤ ∑ _χ : DirichletCharacter ℂ (q * h), M_B := Finset.sum_le_sum fun χ _ => hMB χ u t
              _ = (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by simp [Finset.sum_const]
          calc ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)
              ≤ ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ *
                  ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)) (by positivity)
            _ = ((q : ℝ) / ((q * h).totient : ℝ)) * ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B) *
                  ‖G2D q5e r_xh ω t u‖ := by ring
        have hpt_F : ∀ u t : ℝ, ‖F_int ξ ψ₁ ψ₂ u t‖ ≤ ((q : ℝ) / ((q * h).totient : ℝ)) *
            (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
          intro u t
          dsimp only [F_int]
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYX_pos]
          simp only [Complex.mul_I_re, Complex.neg_im, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one]
          calc ‖G2D q5e r_xh ω t u‖ * ‖∑ χ, q2a q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)‖
              ≤ ‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖q2a q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
            _ ≤ ‖G2D q5e r_xh ω t u‖ * ∑ χ, ((q : ℝ) / ((q * h).totient : ℝ)) * (‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (norm_nonneg _)
                rw [norm_mul, norm_mul, mul_assoc]
                exact mul_le_mul_of_nonneg_right (qgb q h j_arc χ ξ ψ₁ ψ₂) (by positivity)
            _ = ((q : ℝ) / ((q * h).totient : ℝ)) *
                  (‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
                rw [← Finset.mul_sum]; ring
        have hF_int_t : ∀ u : ℝ, Integrable (fun t : ℝ => F_int ξ ψ₁ ψ₂ u t) volume := by
          intro u
          have hc : Continuous (fun t : ℝ => F_int ξ ψ₁ ψ₂ u t) := by
            have h1 : Continuous (fun t : ℝ => G2D q5e r_xh ω t u) :=
              (hG_cont hr ω).comp (continuous_id.prodMk continuous_const)
            have h2 : Continuous (fun t : ℝ => ∑ χ : DirichletCharacter ℂ (q * h),
                q2a q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)) :=
              continuous_sum_finset Finset.univ _ fun χ _ =>
                (continuous_const.mul (hcont_B1 χ)).mul ((hcont_B2 χ).comp (continuous_const.sub continuous_id))
            exact (h1.mul continuous_const).mul h2
          exact (hrhs_int_t u).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (hpt_F u))
        have hF_int_u : Integrable (fun u : ℝ => ‖∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t‖) volume := by
          have hc_ut : Continuous (fun p : ℝ × ℝ => F_int ξ ψ₁ ψ₂ p.1 p.2) := by
            have h1 : Continuous (fun p : ℝ × ℝ => G2D q5e r_xh ω p.2 p.1) := (hG_cont hr ω).comp continuous_swap
            have h2 : Continuous (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) := by
              have heq : (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) =
                  fun p => Complex.exp (Complex.log ((Y * (X : ℝ) : ℝ) : ℂ) * (-(p.1 : ℂ) * Complex.I)) := by
                funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hYX_pos.ne') _
              rw [heq]; fun_prop
            have h3 : Continuous (fun p : ℝ × ℝ => ∑ χ : DirichletCharacter ℂ (q * h),
                q2a q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ p.2 * B2 χ ξ ψ₂ (p.1 - p.2)) :=
              continuous_sum_finset Finset.univ _ fun χ _ =>
                (continuous_const.mul ((hcont_B1 χ).comp continuous_snd)).mul
                  ((hcont_B2 χ).comp (continuous_fst.sub continuous_snd))
            exact (h1.mul h2).mul h3
          refine hrhs_int_u.mono' hc_ut.aestronglyMeasurable.integral_prod_right'.norm
            (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_integral_le_integral_norm _).trans
            (integral_mono (hF_int_t u).norm (hrhs_int_t u) (hpt_F u))
        refine (norm_integral_le_integral_norm _).trans (integral_mono hF_int_u hrhs_int_u fun u => ?_)
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono (hF_int_t u).norm (hrhs_int_t u) (hpt_F u))
    _ = ((X : ℝ) * Y) ^ 2 * ((q : ℝ) / ((q * h).totient : ℝ)) *
          ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
            ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
              ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖ := by
        simp_rw [integral_const_mul, ← Finset.mul_sum]
        ring
set_option maxHeartbeats 1200000 in
lemma single_triple_ut_bound
    {G2D : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℂ} {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hG_cont : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω : ℝ),
      Continuous (Function.uncurry (fun t u : ℝ => G2D q5e r_xh ω t u)))
    (hG_dec : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω t u : ℝ),
      ‖G2D q5e r_xh ω t u‖ ≤ C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)))
    (h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
    {A_set : Finset ℕ} {M N q h Z : ℕ} [NeZero q] [NeZero h] [NeZero (q * h)]
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hq : 1 ≤ q) (hh : 1 ≤ h)
    {V Y v0 ω Bbeta Δ B_t0 T_bad E_fp : ℝ}
    (hV : 0 < V) (hY : 0 < Y) (hBbeta : 1 ≤ Bbeta) (hΔ : 0 < Δ)
    (hBt0 : 1 ≤ B_t0) (hTbad : 0 ≤ T_bad) (hEfp : 0 ≤ E_fp)
    (hr : 1 ≤ ((M * N : ℕ) : ℝ) / (h : ℝ))
    (hBt0_ge_r : ((M * N : ℕ) : ℝ) / (h : ℝ) ≤ B_t0)
    (η β : ℕ → ℂ)
    (hA_rng : ∀ a ∈ A_set, Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (hβ_bd : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ Bbeta)
    (hq34_bd : ∀ (ω' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
      ‖q34 A_set V Y ω' η (q * h) χ' s‖ ≤ 4)
    (ξ ψ₁ ψ₂ : DirichletCharacter ℂ q)
    (hbad_loc : ∀ (χ : DirichletCharacter ℂ (q * h)) (t : ℝ),
      |t| ≤ B_t0 →
      Δ < ‖q34 A_set V Y ω η (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t‖ →
      χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁ = 1 ∧ |t| ≤ T_bad)
    (hq2w_bad : ∀ (t : ℝ), |t| ≤ T_bad →
      ‖q2w M h Z v0 (q * h) (DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁)⁻¹ t‖ ≤ E_fp) :
    let X : ℕ := M * N
    let r_xh : ℝ := (X : ℝ) / (h : ℝ)
    let lift := DirichletCharacter.changeLevel (dvd_mul_right q h)
    let B1 (χ : DirichletCharacter ℂ (q * h)) (t : ℝ) : ℂ :=
      q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t * q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t
    let B2 (χ : DirichletCharacter ℂ (q * h)) (s : ℝ) : ℂ :=
      q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) s *
        q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ s * q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ s
    let C_ls : ℝ := 4 * Real.exp 1 * Real.sqrt Real.pi * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3
    ((q : ℝ) / ((q * h).totient : ℝ)) *
      ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
        ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ t‖ * ‖B2 χ (u - t)‖ ≤
    C_G * (1 + |ω|) ^ 4 * (
      256 * (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 +
      256 * (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) +
      16 * (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) +
      64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) * Bbeta ^ 2 * T_bad * E_fp / (X : ℝ)) := by
  intro X r_xh lift B1 B2 C_ls
  have hX1 : 1 ≤ X := Nat.mul_pos hM hN
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r_xh := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hphi_pos : (0 : ℝ) < ((q * h).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq hh)
  have hcard_chi : (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) = ((q * h).totient : ℝ) := by
    rw [card_dirichlet_eq_totient]
  have hlog4X_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * X))
  have hCls_nn : 0 ≤ C_ls := by dsimp [C_ls]; positivity
  have hq2w_le1 : ∀ (v0' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
      ‖q2w M h Z v0' (q * h) χ' s‖ ≤ 1 := by
    intro v0' χ' s
    unfold q2w
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_one hM_pos]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.Ioc M (2 * M), ‖χ' (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) *
            ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m * (m : ℂ) ^ (((s + v0' : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ _m ∈ Finset.Ioc M (2 * M), (1 : ℝ) := Finset.sum_le_sum fun m hm => by
          have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_nat_cpow_I hm_pos (s + v0'), mul_one]
          have h1 := χ'.norm_le_one (m : ZMod (q * h))
          have h2 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
          have h3 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le_one m
          have h4 : ‖q25 Z m‖ ≤ 1 := by unfold q25; split_ifs <;> simp
          calc _ ≤ 1 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
                h3 (norm_nonneg _) (by norm_num)) h4 (norm_nonneg _) (by norm_num)
            _ = 1 := by ring
      _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc]; simp; omega
  have hq30_le : ∀ (β' : ℕ → ℂ) (hβ' : ∀ n ∈ Finset.Ioc N (2 * N), ‖β' n‖ ≤ Bbeta)
      (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
      ‖q30 N β' (q * h) χ' s‖ ≤ Bbeta := by
    intro β' hβ' χ' s
    unfold q30
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_iff₀ hN_pos]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ioc N (2 * N), ‖β' n * χ' (n : ZMod (q * h)) * (n : ℂ) ^ ((s : ℂ) * Complex.I)‖
        ≤ ∑ _n ∈ Finset.Ioc N (2 * N), Bbeta := Finset.sum_le_sum fun n hn => by
          have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
          rw [norm_mul, norm_mul, norm_nat_cpow_I hn_pos s, mul_one]
          exact (mul_le_of_le_one_right (norm_nonneg _) (χ'.norm_le_one _)).trans (hβ' n hn)
      _ = Bbeta * (N : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]; simp; omega
  have hB12_triv : ∀ (χ : DirichletCharacter ℂ (q * h)) (u t : ℝ),
      ‖B1 χ t‖ * ‖B2 χ (u - t)‖ ≤ 16 * Bbeta ^ 2 := by
    intro χ u t
    have h1 : ‖B1 χ t‖ ≤ 4 * Bbeta := by
      dsimp only [B1]; rw [norm_mul, norm_mul]
      calc _ ≤ 4 * 1 * Bbeta := mul_le_mul (mul_le_mul (hq34_bd ω _ t) (hq2w_le1 v0 χ t) (norm_nonneg _) (by norm_num))
            (hq30_le β hβ_bd χ t) (norm_nonneg _) (by norm_num)
        _ = 4 * Bbeta := by ring
    have h2 : ‖B2 χ (u - t)‖ ≤ 4 * Bbeta := by
      dsimp only [B2]; rw [norm_mul, norm_mul]
      calc _ ≤ 4 * 1 * Bbeta := mul_le_mul (mul_le_mul (hq34_bd (-ω) _ (u - t)) (hq2w_le1 (-v0) _ (u - t)) (norm_nonneg _) (by norm_num))
            (hq30_le (fun n => star (β n)) (fun n hn => by rw [norm_star]; exact hβ_bd n hn) _ (u - t)) (norm_nonneg _) (by norm_num)
        _ = 4 * Bbeta := by ring
    calc ‖B1 χ t‖ * ‖B2 χ (u - t)‖ ≤ (4 * Bbeta) * (4 * Bbeta) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 16 * Bbeta ^ 2 := by ring
  let W_u (u : ℝ) : ℝ := (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))
  let W_t (t : ℝ) : ℝ := (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ))
  let S_B (u t : ℝ) : ℝ := ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ t‖ * ‖B2 χ (u - t)‖
  have hS_triv : ∀ u t : ℝ, S_B u t ≤ ((q * h).totient : ℝ) * (16 * Bbeta ^ 2) := by
    intro u t
    calc S_B u t ≤ ∑ _χ : DirichletCharacter ℂ (q * h), (16 * Bbeta ^ 2) := Finset.sum_le_sum fun χ _ => hB12_triv χ u t
      _ = ((q * h).totient : ℝ) * (16 * Bbeta ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard_chi]
  have hA_pos : ∀ b ∈ A_set, 0 < b := fun b hb => by
    exact_mod_cast (by linarith [(hA_rng b hb).1] : (0 : ℝ) < (b : ℝ))
  have hcont_P : Continuous (fun p : ℝ × ℝ => S_B p.1 p.2) :=
    continuous_sum_finset Finset.univ _ fun χ _ =>
      ((((continuous_q34 A_set hA_pos V Y ω η (q * h) (χ * lift ψ₁)).mul
          (continuous_q2w M h Z v0 (q * h) χ)).mul
          (continuous_q30 N β (q * h) χ)).comp continuous_snd).norm.mul
      ((((continuous_q34 A_set hA_pos V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹)).mul
          (continuous_q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹)).mul
          (continuous_q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹)).comp
          (continuous_fst.sub continuous_snd)).norm
  have hWt_int : Integrable W_t volume := (inv_sq_full_integral (mul_pos hpi hr_pos)).1
  have hWu_int : Integrable W_u volume := (inv_sq_full_integral hpi).1
  have hWt_val : ∫ t : ℝ, W_t t ≤ 2 * (2 * Real.pi * r_xh) := (inv_sq_full_integral (mul_pos hpi hr_pos)).2
  have hWu_val : ∫ u : ℝ, W_u u ≤ 2 * (2 * Real.pi) := (inv_sq_full_integral hpi).2
  have hcS : ∀ u : ℝ, Continuous (fun t : ℝ => S_B u t) := fun u =>
    continuous_sum_finset Finset.univ _ fun χ _ =>
      (((continuous_q34 A_set hA_pos V Y ω η (q * h) (χ * lift ψ₁)).mul
          (continuous_q2w M h Z v0 (q * h) χ)).mul
          (continuous_q30 N β (q * h) χ)).norm.mul
      ((((continuous_q34 A_set hA_pos V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹)).mul
          (continuous_q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹)).mul
          (continuous_q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹)).comp
          (continuous_const.sub continuous_id)).norm
  have hWtS_int : ∀ u : ℝ, Integrable (fun t : ℝ => W_t t * S_B u t) volume := by
    intro u
    have hc : Continuous (fun t : ℝ => W_t t * S_B u t) := by
      have hcW : Continuous W_t := (continuous_const.add (continuous_abs.div_const (2 * Real.pi * r_xh))).rpow_const fun _ =>
        Or.inl (by positivity : (0 : ℝ) < 1 + |_| / (2 * Real.pi * r_xh)).ne'
      exact hcW.mul (hcS u)
    refine (hWt_int.const_mul (((q * h).totient : ℝ) * (16 * Bbeta ^ 2))).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))]
    calc W_t t * S_B u t ≤ W_t t * (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) :=
          mul_le_mul_of_nonneg_left (hS_triv u t) (by positivity)
      _ = ((q * h).totient : ℝ) * (16 * Bbeta ^ 2) * W_t t := by ring
  have hstep_G : (∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ * S_B u t) ≤
      (C_G * (1 / r_xh) * (1 + |ω|) ^ 4) * ∫ u : ℝ, W_u u * ∫ t : ℝ, W_t t * S_B u t := by
    rw [← integral_const_mul]
    have hdom_u : Integrable (fun u : ℝ => (C_G * (1 / r_xh) * (1 + |ω|) ^ 4) * (W_u u * ∫ t : ℝ, W_t t * S_B u t)) volume := by
      have hmeas : AEStronglyMeasurable (fun u : ℝ => W_u u * ∫ t : ℝ, W_t t * S_B u t) volume := by
        have hcW : Continuous W_u := (continuous_const.add (continuous_abs.div_const (2 * Real.pi))).rpow_const fun _ =>
          Or.inl (by positivity : (0 : ℝ) < 1 + |_| / (2 * Real.pi)).ne'
        have hcP : Continuous (fun p : ℝ × ℝ => W_t p.2 * S_B p.1 p.2) :=
          (((continuous_const.add (continuous_abs.div_const (2 * Real.pi * r_xh))).rpow_const fun _ =>
            Or.inl (by positivity : (0 : ℝ) < 1 + |_| / (2 * Real.pi * r_xh)).ne').comp continuous_snd).mul hcont_P
        exact hcW.aestronglyMeasurable.mul hcP.aestronglyMeasurable.integral_prod_right'
      refine ((hWu_int.const_mul (2 * (2 * Real.pi * r_xh) * (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)))).mono'
        hmeas (Filter.Eventually.of_forall fun u => ?_)).const_mul _
      have hint_le : ∫ t : ℝ, W_t t * S_B u t ≤ 2 * (2 * Real.pi * r_xh) * (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) := by
        calc ∫ t : ℝ, W_t t * S_B u t
            ≤ ∫ t : ℝ, (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * W_t t :=
              integral_mono (hWtS_int u) (hWt_int.const_mul _) fun t =>
                (mul_le_mul_of_nonneg_left (hS_triv u t) (by positivity)).trans_eq (by ring)
          _ = (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * ∫ t : ℝ, W_t t := integral_const_mul _ _
          _ ≤ (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * (2 * (2 * Real.pi * r_xh)) :=
              mul_le_mul_of_nonneg_left hWt_val (by positivity)
          _ = 2 * (2 * Real.pi * r_xh) * (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) := by ring
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))]
      calc W_u u * ∫ t : ℝ, W_t t * S_B u t
          ≤ W_u u * (2 * (2 * Real.pi * r_xh) * (((q * h).totient : ℝ) * (16 * Bbeta ^ 2))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 2 * (2 * Real.pi * r_xh) * (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * W_u u := by ring
    have hlhs_u : Integrable (fun u : ℝ => ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ * S_B u t) volume := by
      have hc : Continuous (fun p : ℝ × ℝ => ‖G2D q5e r_xh ω p.2 p.1‖ * S_B p.1 p.2) :=
        (((hG_cont hr ω).comp continuous_swap).norm).mul hcont_P
      refine hdom_u.mono' hc.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))]
      rw [← integral_const_mul, ← integral_const_mul]
      have hlhs_t : Integrable (fun t : ℝ => ‖G2D q5e r_xh ω t u‖ * S_B u t) volume := by
        refine ((hWtS_int u).const_mul (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_u u)).mono'
          ((((hG_cont hr ω).comp (continuous_id.prodMk continuous_const)).norm).mul
            (hcS u)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))]
        calc ‖G2D q5e r_xh ω t u‖ * S_B u t
            ≤ (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_t t * W_u u) * S_B u t :=
              mul_le_mul_of_nonneg_right (hG_dec hr ω t u) (Finset.sum_nonneg fun _ _ => by positivity)
          _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_u u) * (W_t t * S_B u t) := by ring
      refine integral_mono hlhs_t (((hWtS_int u).const_mul _).const_mul _) fun t => ?_
      calc ‖G2D q5e r_xh ω t u‖ * S_B u t
          ≤ (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_t t * W_u u) * S_B u t :=
            mul_le_mul_of_nonneg_right (hG_dec hr ω t u) (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4) * (W_u u * (W_t t * S_B u t)) := by ring
    refine integral_mono hlhs_u hdom_u fun u => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    have hlhs_t : Integrable (fun t : ℝ => ‖G2D q5e r_xh ω t u‖ * S_B u t) volume := by
      refine ((hWtS_int u).const_mul (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_u u)).mono'
        ((((hG_cont hr ω).comp (continuous_id.prodMk continuous_const)).norm).mul
          (hcS u)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))]
      calc ‖G2D q5e r_xh ω t u‖ * S_B u t
          ≤ (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_t t * W_u u) * S_B u t :=
            mul_le_mul_of_nonneg_right (hG_dec hr ω t u) (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_u u) * (W_t t * S_B u t) := by ring
    refine integral_mono hlhs_t (((hWtS_int u).const_mul _).const_mul _) fun t => ?_
    calc ‖G2D q5e r_xh ω t u‖ * S_B u t
        ≤ (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * W_t t * W_u u) * S_B u t :=
          mul_le_mul_of_nonneg_right (hG_dec hr ω t u) (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4) * (W_u u * (W_t t * S_B u t)) := by ring
  let T_max : ℝ := r_xh * (X : ℝ) ^ 2
  have hTmax_pos : 0 < T_max := by dsimp [T_max]; positivity
  have hAMGM_hls : ∀ (u T : ℝ), 1 ≤ T →
      (∫ t in Set.Icc (-T) T, ∑ χ : DirichletCharacter ℂ (q * h),
        ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
        ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
          q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖) ≤
      ((q * h).totient : ℝ) * (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ) := by
    intro u T hT1
    let P1 (χ : DirichletCharacter ℂ (q * h)) (t : ℝ) : ℝ := ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖
    let P2 (χ : DirichletCharacter ℂ (q * h)) (t : ℝ) : ℝ :=
      ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
        q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖
    have hcontP : ∀ χ : DirichletCharacter ℂ (q * h),
        Continuous (P1 χ) ∧ Continuous (P2 χ) := fun χ =>
      ⟨((continuous_q2w M h Z v0 (q * h) χ).mul (continuous_q30 N β (q * h) χ)).norm,
       (((continuous_q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹).mul
          (continuous_q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹)).comp
          (continuous_const.sub continuous_id)).norm⟩
    have hint1 : ∀ χ, IntegrableOn (fun t => (P1 χ t) ^ 2) (Set.Icc (-T) T) volume :=
      fun χ => ((hcontP χ).1.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hint2 : ∀ χ, IntegrableOn (fun t => (P2 χ t) ^ 2) (Set.Icc (-T) T) volume :=
      fun χ => ((hcontP χ).2.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hint12 : ∀ χ, IntegrableOn (fun t => P1 χ t * P2 χ t) (Set.Icc (-T) T) volume :=
      fun χ => ((hcontP χ).1.mul (hcontP χ).2).continuousOn.integrableOn_compact isCompact_Icc
    have hsum_int_aux : ∀ (s : Finset (DirichletCharacter ℂ (q * h))) (f : DirichletCharacter ℂ (q * h) → ℝ → ℝ),
        (∀ χ ∈ s, IntegrableOn (f χ) (Set.Icc (-T) T) volume) →
        ((∫ t in Set.Icc (-T) T, ∑ χ ∈ s, f χ t) = ∑ χ ∈ s, ∫ t in Set.Icc (-T) T, f χ t) ∧
        IntegrableOn (fun t : ℝ => ∑ χ ∈ s, f χ t) (Set.Icc (-T) T) volume := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp [integrableOn_zero]
      | cons a s ha ih =>
        obtain ⟨heq, hint⟩ := ih fun χ hχ => hf χ (Finset.mem_cons_of_mem hχ)
        have ha_int := hf a (Finset.mem_cons_self a s)
        have hfun : (fun t : ℝ => ∑ χ ∈ Finset.cons a s ha, f χ t) = fun t => f a t + ∑ χ ∈ s, f χ t := by
          funext t; rw [Finset.sum_cons]
        refine ⟨?_, by rw [hfun]; exact ha_int.add hint⟩
        rw [hfun, integral_add ha_int hint, heq, Finset.sum_cons]
    have hsum_int : ∀ {f : DirichletCharacter ℂ (q * h) → ℝ → ℝ},
        (∀ χ, IntegrableOn (f χ) (Set.Icc (-T) T) volume) →
        (∫ t in Set.Icc (-T) T, ∑ χ, f χ t) = ∑ χ, ∫ t in Set.Icc (-T) T, f χ t :=
      fun {f} hf => (hsum_int_aux Finset.univ f fun χ _ => hf χ).1
    have h1 := bilinear_hybrid_l2_bound h_hls (q := q) (h := h) (Z := Z) hM hN hT1 (by linarith) v0 β hβ_bd
    have h2 := bilinear_hybrid_l2_bound_shifted h_hls (q := q) (h := h) (Z := Z) hM hN hT1 (by linarith) v0 u ξ β hβ_bd
    calc (∫ t in Set.Icc (-T) T, ∑ χ, P1 χ t * P2 χ t)
        = ∑ χ, ∫ t in Set.Icc (-T) T, P1 χ t * P2 χ t := hsum_int hint12
      _ ≤ ∑ χ, ∫ t in Set.Icc (-T) T, ((P1 χ t) ^ 2 + (P2 χ t) ^ 2) / 2 := by
          refine Finset.sum_le_sum fun χ _ => setIntegral_mono_on (hint12 χ)
            (((hint1 χ).add (hint2 χ)).div_const 2) measurableSet_Icc fun t _ => ?_
          nlinarith [sq_nonneg (P1 χ t - P2 χ t)]
      _ = (1 / 2 : ℝ) * ((∑ χ, ∫ t in Set.Icc (-T) T, (P1 χ t) ^ 2) +
            (∑ χ, ∫ t in Set.Icc (-T) T, (P2 χ t) ^ 2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [← integral_add (hint1 χ) (hint2 χ), ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
      _ ≤ (1 / 2 : ℝ) * ((((q * h).totient : ℝ) * (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ)) +
            (((q * h).totient : ℝ) * (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · exact h1.trans_eq (by dsimp [C_ls]; ring)
          · exact h2.trans_eq (by dsimp [C_ls]; ring)
      _ = ((q * h).totient : ℝ) * (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ) := by ring
  have ht_uniform : ∀ u : ℝ,
      ∫ t : ℝ, W_t t * S_B u t ≤
        ((q * h).totient : ℝ) * (
          32 * (2 * Real.pi) ^ 2 * r_xh * Bbeta ^ 2 / (X : ℝ) ^ 2 +
          64 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) +
          4 * Δ * C_ls * (B_t0 + 16 * r_xh) / (X : ℝ)) +
        32 * Bbeta ^ 2 * T_bad * E_fp := by
    intro u
    have hsplit_all : (∫ t : ℝ, W_t t * S_B u t) =
        (∫ t in Set.Icc (-B_t0) B_t0, W_t t * S_B u t) +
        (∫ t in (Set.Icc (-B_t0) B_t0)ᶜ, W_t t * S_B u t) := by
      rw [← setIntegral_union disjoint_compl_right measurableSet_Icc.compl
        (hWtS_int u).integrableOn (hWtS_int u).integrableOn, Set.union_compl_self, setIntegral_univ]
    rw [hsplit_all]
    have htail_mid : (∫ t in (Set.Icc (-B_t0) B_t0)ᶜ, W_t t * S_B u t) ≤
        ((q * h).totient : ℝ) * (
          32 * (2 * Real.pi) ^ 2 * r_xh * Bbeta ^ 2 / (X : ℝ) ^ 2 +
          64 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) := by
      by_cases hBT : B_t0 < T_max
      · have hsub : Set.Icc (-B_t0) B_t0 ⊆ Set.Icc (-T_max) T_max := by
          intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hdecomp : (Set.Icc (-B_t0) B_t0)ᶜ =
            (Set.Icc (-T_max) T_max \ Set.Icc (-B_t0) B_t0) ∪ (Set.Icc (-T_max) T_max)ᶜ := by
          ext t; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_diff]
          constructor
          · intro h; by_cases hT : t ∈ Set.Icc (-T_max) T_max; exact Or.inl ⟨hT, h⟩; exact Or.inr hT
          · rintro (⟨_, h⟩ | hT); exact h; exact fun h => hT (hsub h)
        have hdisj : Disjoint (Set.Icc (-T_max) T_max \ Set.Icc (-B_t0) B_t0) (Set.Icc (-T_max) T_max)ᶜ :=
          disjoint_compl_right.mono_left Set.diff_subset
        rw [hdecomp, setIntegral_union hdisj measurableSet_Icc.compl
          (hWtS_int u).integrableOn (hWtS_int u).integrableOn]
        have hfar : (∫ t in (Set.Icc (-T_max) T_max)ᶜ, W_t t * S_B u t) ≤
            ((q * h).totient : ℝ) * (32 * (2 * Real.pi) ^ 2 * r_xh * Bbeta ^ 2 / (X : ℝ) ^ 2) := by
          have hti := inv_sq_tail_integral (mul_pos hpi hr_pos) hTmax_pos
          calc _ ≤ ∫ t in (Set.Icc (-T_max) T_max)ᶜ, (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * W_t t :=
                setIntegral_mono_on (hWtS_int u).integrableOn (hti.1.const_mul _) measurableSet_Icc.compl fun t _ =>
                  (mul_le_mul_of_nonneg_left (hS_triv u t) (by positivity)).trans_eq (by ring)
            _ = (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * ∫ t in (Set.Icc (-T_max) T_max)ᶜ, W_t t :=
                integral_const_mul _ _
            _ ≤ (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * (2 * (2 * Real.pi * r_xh) ^ 2 / T_max) :=
                mul_le_mul_of_nonneg_left hti.2 (by positivity)
            _ = ((q * h).totient : ℝ) * (32 * (2 * Real.pi) ^ 2 * r_xh * Bbeta ^ 2 / (X : ℝ) ^ 2) := by
                dsimp [T_max]; field_simp [hr_pos.ne', hX_pos.ne']; ring
        let M_dyad : ℕ := Nat.clog 2 (X ^ 2) + 1
        let band (m : ℕ) : Set ℝ := Set.Icc (-((2 : ℝ) ^ (m + 1) * B_t0)) ((2 : ℝ) ^ (m + 1) * B_t0) \
          Set.Ioo (-((2 : ℝ) ^ m * B_t0)) ((2 : ℝ) ^ m * B_t0)
        have hcov : Set.Icc (-T_max) T_max \ Set.Icc (-B_t0) B_t0 ⊆
            ⋃ m ∈ Finset.range M_dyad, band m := by
          intro t ht
          have ht_hi : |t| ≤ T_max := abs_le.mpr ht.1
          have ht_lo : B_t0 < |t| := by by_contra hle; push Not at hle; exact ht.2 (abs_le.mp hle)
          have hratio_ge1 : 1 ≤ |t| / B_t0 := (one_le_div (by linarith)).mpr ht_lo.le
          have hratio_le : |t| / B_t0 ≤ (X : ℝ) ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            calc |t| ≤ T_max := ht_hi
              _ = (X : ℝ) ^ 2 * r_xh := by dsimp [T_max]; ring
              _ ≤ (X : ℝ) ^ 2 * B_t0 := mul_le_mul_of_nonneg_left hBt0_ge_r (sq_nonneg _)
          let k : ℕ := Nat.log 2 ⌊|t| / B_t0⌋₊
          have hk_lt : k < M_dyad := by
            have hfl_le : ⌊|t| / B_t0⌋₊ ≤ X ^ 2 := Nat.floor_le_of_le (by exact_mod_cast hratio_le)
            have h1 : k ≤ Nat.log 2 (X ^ 2) := Nat.log_mono_right hfl_le
            have h2 : Nat.log 2 (X ^ 2) ≤ Nat.clog 2 (X ^ 2) := Nat.log_le_clog 2 _
            dsimp [M_dyad]; omega
          refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
          · refine abs_le.mp ?_
            have hfl_lt : |t| / B_t0 < (2 : ℝ) ^ (k + 1) := by
              have h1 : ⌊|t| / B_t0⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
              have h2 : |t| / B_t0 < (⌊|t| / B_t0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
              have h3 : (⌊|t| / B_t0⌋₊ : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast at h3; linarith
            exact (div_lt_iff₀ (by linarith)).mp hfl_lt |>.le
          · intro hmem
            have hlt : |t| < (2 : ℝ) ^ k * B_t0 := abs_lt.mpr hmem
            have hfl_pos : 1 ≤ ⌊|t| / B_t0⌋₊ := Nat.le_floor hratio_ge1
            have hpow_le : (2 : ℝ) ^ k ≤ |t| / B_t0 := by
              have h1 : 2 ^ k ≤ ⌊|t| / B_t0⌋₊ := Nat.pow_log_le_self 2 (by omega)
              have h2 : (⌊|t| / B_t0⌋₊ : ℝ) ≤ |t| / B_t0 := Nat.floor_le (by positivity)
              exact (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (⌊|t| / B_t0⌋₊ : ℝ)).trans h2
            have hge : (2 : ℝ) ^ k * B_t0 ≤ |t| := (le_div_iff₀ (by linarith)).mp hpow_le
            linarith
        have hband_bd : ∀ m : ℕ,
            (∫ t in band m, W_t t * S_B u t) ≤
              (1 / 2 : ℝ) ^ m * (((q * h).totient : ℝ) *
                (32 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ))) := by
          intro m
          let Tm : ℝ := (2 : ℝ) ^ (m + 1) * B_t0
          have hTm1 : 1 ≤ Tm := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
            dsimp [Tm]; nlinarith
          have hWt_on_band : ∀ t ∈ band m, W_t t ≤ (2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 := by
            intro t ht
            have hge : (2 : ℝ) ^ m * B_t0 ≤ |t| := by
              by_contra hlt; push Not at hlt; exact ht.2 (abs_lt.mp hlt)
            have hden_pos : 0 < (2 : ℝ) ^ m * B_t0 := by positivity
            have h1 : ((2 : ℝ) ^ m * B_t0) / (2 * Real.pi * r_xh) ≤ 1 + |t| / (2 * Real.pi * r_xh) := by
              have := div_le_div_of_nonneg_right hge (mul_pos hpi hr_pos).le
              linarith
            have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hden_pos (mul_pos hpi hr_pos)) h1 (by norm_num : -(2 : ℝ) ≤ 0)
            refine h2.trans_eq ?_
            rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              ← inv_pow, inv_div]
          have hSB_le : ∀ t : ℝ, S_B u t ≤ 16 * ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ := by
            intro t
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun χ _ => ?_
            dsimp only [B1, B2]
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
            have h1 := hq34_bd ω (χ * lift ψ₁) t
            have h2 := hq34_bd (-ω) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)
            calc ‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t‖ * ‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖ *
                  (‖q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)‖ *
                    ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                    ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)
                = (‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t‖ *
                    ‖q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)‖) *
                  ((‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖) *
                    (‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                      ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)) := by ring
              _ ≤ (4 * 4) * ((‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖) *
                    (‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                      ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) (by positivity)
              _ = 16 * ((‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖) *
                    (‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                      ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)) := by ring
          have hP_int : IntegrableOn (fun t : ℝ => ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖) (Set.Icc (-Tm) Tm) volume := by
            have hc : Continuous (fun t : ℝ => ∑ χ : DirichletCharacter ℂ (q * h),
                ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
                ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                  q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖) :=
              continuous_sum_finset Finset.univ _ fun χ _ =>
                ((continuous_q2w M h Z v0 (q * h) χ).mul (continuous_q30 N β (q * h) χ)).norm.mul
                (((continuous_q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹).mul
                  (continuous_q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹)).comp
                  (continuous_const.sub continuous_id)).norm
            exact hc.continuousOn.integrableOn_compact isCompact_Icc
          have hband_meas : MeasurableSet (band m) := measurableSet_Icc.diff measurableSet_Ioo
          have hband_sub : band m ⊆ Set.Icc (-Tm) Tm := Set.diff_subset
          have hstep1 : (∫ t in band m, W_t t * S_B u t) ≤
              (2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16 *
                (((q * h).totient : ℝ) * (Tm + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ)) := by
            calc (∫ t in band m, W_t t * S_B u t)
                ≤ ∫ t in band m, ((2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16) *
                    ∑ χ : DirichletCharacter ℂ (q * h),
                      ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
                      ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                        q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ := by
                  refine setIntegral_mono_on (hWtS_int u).integrableOn
                    ((hP_int.mono_set hband_sub).const_mul _) hband_meas fun t ht => ?_
                  calc W_t t * S_B u t
                      ≤ (2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 *
                          (16 * ∑ χ, ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
                            ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                              q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖) :=
                        mul_le_mul (hWt_on_band t ht) (hSB_le t) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
                    _ = _ := by ring
              _ = ((2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16) *
                    ∫ t in band m, ∑ χ, ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
                      ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                        q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ := integral_const_mul _ _
              _ ≤ ((2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16) *
                    ∫ t in Set.Icc (-Tm) Tm, ∑ χ, ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
                      ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                        q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ := by
                  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hP_int
                    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => by positivity)
                    (Eventually.of_forall hband_sub)) (by positivity)
              _ ≤ ((2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16) *
                    (((q * h).totient : ℝ) * (Tm + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hAMGM_hls u Tm hTm1) (by positivity)
          refine hstep1.trans ?_
          have hXqh : (X : ℝ) / ((q * h : ℕ) : ℝ) ≤ r_xh := by
            dsimp only [r_xh]; push_cast
            refine div_le_div_of_nonneg_left hX_pos.le hh_pos ?_
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            nlinarith
          have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hTm_le : Tm + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) * B_t0 + 16 * r_xh := by
            dsimp only [Tm]; rw [mul_div_assoc]; linarith
          have halg : (2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16 *
              ((2 : ℝ) ^ (m + 1) * B_t0 + 16 * r_xh) ≤
              (1 / 2 : ℝ) ^ m * (32 * (2 * Real.pi) ^ 2 * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2)) := by
            have hpow_le : (1 : ℝ) / ((2 : ℝ) ^ m) ^ 2 ≤ (1 / 2 : ℝ) ^ m := by
              rw [one_div_pow, one_div, one_div]
              have : (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ 2 := by nlinarith
              exact inv_anti₀ h2m_pos this
            have hpow1 : (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ m) ^ 2 = 2 * (1 / 2 : ℝ) ^ m := by
              rw [pow_succ, one_div_pow]; field_simp [h2m_pos.ne']
            have hrew : (2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16 *
                ((2 : ℝ) ^ (m + 1) * B_t0 + 16 * r_xh) =
                (16 * (2 * Real.pi) ^ 2 * r_xh * (r_xh / B_t0)) * ((2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ m) ^ 2) +
                (16 * (2 * Real.pi) ^ 2 * r_xh * (16 * (r_xh / B_t0) ^ 2)) * (1 / ((2 : ℝ) ^ m) ^ 2) := by
              field_simp [h2m_pos.ne', (by linarith : (0 : ℝ) < B_t0).ne']
            rw [hrew, hpow1]
            have hnn2 : 0 ≤ 16 * (2 * Real.pi) ^ 2 * r_xh * (16 * (r_xh / B_t0) ^ 2) := by positivity
            have h2nd : (16 * (2 * Real.pi) ^ 2 * r_xh * (16 * (r_xh / B_t0) ^ 2)) * (1 / ((2 : ℝ) ^ m) ^ 2) ≤
                (32 * (2 * Real.pi) ^ 2 * r_xh * (16 * (r_xh / B_t0) ^ 2)) * (1 / 2 : ℝ) ^ m := by
              calc _ ≤ (16 * (2 * Real.pi) ^ 2 * r_xh * (16 * (r_xh / B_t0) ^ 2)) * (1 / 2 : ℝ) ^ m :=
                    mul_le_mul_of_nonneg_left hpow_le hnn2
                _ ≤ (32 * (2 * Real.pi) ^ 2 * r_xh * (16 * (r_xh / B_t0) ^ 2)) * (1 / 2 : ℝ) ^ m := by
                    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
            linarith
          have hC_nn : 0 ≤ C_ls := hCls_nn
          calc (2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16 *
                (((q * h).totient : ℝ) * (Tm + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ))
              ≤ (2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16 *
                (((q * h).totient : ℝ) * ((2 : ℝ) ^ (m + 1) * B_t0 + 16 * r_xh) * C_ls / (X : ℝ)) := by
                gcongr
            _ = ((2 * Real.pi * r_xh / ((2 : ℝ) ^ m * B_t0)) ^ 2 * 16 * ((2 : ℝ) ^ (m + 1) * B_t0 + 16 * r_xh)) *
                (((q * h).totient : ℝ) * C_ls / (X : ℝ)) := by ring
            _ ≤ ((1 / 2 : ℝ) ^ m * (32 * (2 * Real.pi) ^ 2 * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2))) *
                (((q * h).totient : ℝ) * C_ls / (X : ℝ)) :=
                mul_le_mul_of_nonneg_right halg (by positivity)
            _ = (1 / 2 : ℝ) ^ m * (((q * h).totient : ℝ) *
                (32 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ))) := by ring
        have hmid : (∫ t in Set.Icc (-T_max) T_max \ Set.Icc (-B_t0) B_t0, W_t t * S_B u t) ≤
            ((q * h).totient : ℝ) *
              (64 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) := by
          have hsub_int : (∫ t in Set.Icc (-T_max) T_max \ Set.Icc (-B_t0) B_t0, W_t t * S_B u t) ≤
              ∫ t in (⋃ m ∈ Finset.range M_dyad, band m), W_t t * S_B u t :=
            setIntegral_mono_set (hWtS_int u).integrableOn
              (ae_of_all _ fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
              (Eventually.of_forall hcov)
          have hunion_le : (∫ t in (⋃ m ∈ Finset.range M_dyad, band m), W_t t * S_B u t) ≤
              ∑ m ∈ Finset.range M_dyad, ∫ t in band m, W_t t * S_B u t := by
            have hbi : ∀ s : Finset ℕ, (∫ t in (⋃ m ∈ s, band m), W_t t * S_B u t) ≤
                ∑ m ∈ s, ∫ t in band m, W_t t * S_B u t := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                have hbi_cons : (⋃ m ∈ Finset.cons a s ha, band m) = band a ∪ ⋃ m ∈ s, band m := by
                  ext t; simp [Finset.mem_cons]
                rw [hbi_cons, Finset.sum_cons]
                have hmeas_a : MeasurableSet (band a) := measurableSet_Icc.diff measurableSet_Ioo
                have hmeas_s : MeasurableSet (⋃ m ∈ s, band m) :=
                  Finset.measurableSet_biUnion s fun m _ => measurableSet_Icc.diff measurableSet_Ioo
                have hnn : ∀ t : ℝ, 0 ≤ W_t t * S_B u t := fun t =>
                  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
                have hsplit : band a ∪ (⋃ m ∈ s, band m) = band a ∪ ((⋃ m ∈ s, band m) \ band a) := by
                  ext t; simp only [Set.mem_union, Set.mem_diff]; tauto
                have hdisj' : Disjoint (band a) ((⋃ m ∈ s, band m) \ band a) := disjoint_sdiff_self_right
                rw [hsplit, setIntegral_union hdisj' (hmeas_s.diff hmeas_a)
                  (hWtS_int u).integrableOn (hWtS_int u).integrableOn]
                have hsub' : (∫ t in (⋃ m ∈ s, band m) \ band a, W_t t * S_B u t) ≤
                    ∫ t in (⋃ m ∈ s, band m), W_t t * S_B u t :=
                  setIntegral_mono_set (hWtS_int u).integrableOn (ae_of_all _ hnn)
                    (Eventually.of_forall Set.diff_subset)
                linarith
            exact hbi (Finset.range M_dyad)
          have hgeom : (∑ m ∈ Finset.range M_dyad, (1 / 2 : ℝ) ^ m) ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hrew : ((1 / 2 : ℝ) ^ M_dyad - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M_dyad := by ring
            rw [hrew]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M_dyad := by positivity
            linarith
          have hC_nn : 0 ≤ C_ls := hCls_nn
          calc (∫ t in Set.Icc (-T_max) T_max \ Set.Icc (-B_t0) B_t0, W_t t * S_B u t)
              ≤ ∑ m ∈ Finset.range M_dyad, ∫ t in band m, W_t t * S_B u t := hsub_int.trans hunion_le
            _ ≤ ∑ m ∈ Finset.range M_dyad, (1 / 2 : ℝ) ^ m * (((q * h).totient : ℝ) *
                  (32 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ))) :=
                Finset.sum_le_sum fun m _ => hband_bd m
            _ = (∑ m ∈ Finset.range M_dyad, (1 / 2 : ℝ) ^ m) * (((q * h).totient : ℝ) *
                  (32 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ))) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ 2 * (((q * h).totient : ℝ) *
                  (32 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ))) :=
                mul_le_mul_of_nonneg_right hgeom (by positivity)
            _ = ((q * h).totient : ℝ) *
                  (64 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) := by ring
        linarith
      ·
        have hti := inv_sq_tail_integral (mul_pos hpi hr_pos) (by linarith : 0 < B_t0)
        have hfar : (∫ t in (Set.Icc (-B_t0) B_t0)ᶜ, W_t t * S_B u t) ≤
            ((q * h).totient : ℝ) * (32 * (2 * Real.pi) ^ 2 * r_xh * Bbeta ^ 2 / (X : ℝ) ^ 2) := by
          calc _ ≤ ∫ t in (Set.Icc (-B_t0) B_t0)ᶜ, (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * W_t t :=
                setIntegral_mono_on (hWtS_int u).integrableOn (hti.1.const_mul _) measurableSet_Icc.compl fun t _ =>
                  (mul_le_mul_of_nonneg_left (hS_triv u t) (by positivity)).trans_eq (by ring)
            _ = (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * ∫ t in (Set.Icc (-B_t0) B_t0)ᶜ, W_t t :=
                integral_const_mul _ _
            _ ≤ (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * (2 * (2 * Real.pi * r_xh) ^ 2 / B_t0) :=
                mul_le_mul_of_nonneg_left hti.2 (by positivity)
            _ ≤ (((q * h).totient : ℝ) * (16 * Bbeta ^ 2)) * (2 * (2 * Real.pi * r_xh) ^ 2 / T_max) := by
                refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hTmax_pos (not_lt.mp hBT)) (by positivity)
            _ = ((q * h).totient : ℝ) * (32 * (2 * Real.pi) ^ 2 * r_xh * Bbeta ^ 2 / (X : ℝ) ^ 2) := by
                dsimp [T_max]; field_simp [hr_pos.ne', hX_pos.ne']; ring
        have hnn : 0 ≤ ((q * h).totient : ℝ) *
            (64 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) := by
          positivity
        linarith
    have hbulk : (∫ t in Set.Icc (-B_t0) B_t0, W_t t * S_B u t) ≤
        ((q * h).totient : ℝ) * (4 * Δ * C_ls * (B_t0 + 16 * r_xh) / (X : ℝ)) +
        32 * Bbeta ^ 2 * T_bad * E_fp := by
      let f_good (t : ℝ) : ℝ := 4 * Δ * ∑ χ : DirichletCharacter ℂ (q * h),
        ‖q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
        ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
          q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖
      let f_bad (t : ℝ) : ℝ := Set.indicator (Set.Icc (-T_bad) T_bad) (fun _ => 16 * Bbeta ^ 2 * E_fp) t
      have hpt_bulk : ∀ t ∈ Set.Icc (-B_t0) B_t0, W_t t * S_B u t ≤ f_good t + f_bad t := by
        intro t ht
        have hWt1 : W_t t ≤ 1 := by
          dsimp only [W_t]
          have h1 : (1 : ℝ) ≤ 1 + |t| / (2 * Real.pi * r_xh) := by linarith [div_nonneg (abs_nonneg t) (mul_pos hpi hr_pos).le]
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num : -(2 : ℝ) ≤ 0)
        have h1 : W_t t * S_B u t ≤ S_B u t := mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity) hWt1
        refine h1.trans ?_
        have hχ_split : S_B u t ≤ f_good t +
            (if |t| ≤ T_bad then 16 * Bbeta ^ 2 * E_fp else 0) := by
          dsimp only [S_B, f_good]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun χ : DirichletCharacter ℂ (q * h) => ‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t‖ ≤ Δ)]
          refine add_le_add ?_ ?_
          · rw [Finset.mul_sum]
            refine (Finset.sum_le_sum fun χ hχ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            have hleΔ : ‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t‖ ≤ Δ := (Finset.mem_filter.mp hχ).2
            dsimp only [B1, B2]
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
            have hq2 := hq34_bd (-ω) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)
            calc ‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t‖ * ‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖ *
                  (‖q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)‖ *
                    ‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                    ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)
                = (‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t‖ *
                    ‖q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)‖) *
                  ((‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖) *
                    (‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                      ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)) := by ring
              _ ≤ (Δ * 4) * ((‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖) *
                    (‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                      ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hleΔ hq2 (norm_nonneg _) hΔ.le) (by positivity)
              _ = 4 * Δ * ((‖q2w M h Z v0 (q * h) χ t‖ * ‖q30 N β (q * h) χ t‖) *
                    (‖q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ *
                      ‖q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖)) := by ring
          · set Sbad := Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * h) =>
              ¬ ‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t‖ ≤ Δ)
            by_cases hne : Sbad.Nonempty
            · obtain ⟨χ0, hχ0⟩ := hne
              have hbad0 : Δ < ‖q34 A_set V Y ω η (q * h) (χ0 * lift ψ₁) t‖ :=
                lt_of_not_ge (Finset.mem_filter.mp hχ0).2
              have hloc0 := hbad_loc χ0 t (abs_le.mpr ht) hbad0
              rw [if_pos hloc0.2]
              have hsub_sing : Sbad ⊆ {(lift ψ₁)⁻¹} := by
                intro χ hχ
                have hloc := hbad_loc χ t (abs_le.mpr ht) (lt_of_not_ge (Finset.mem_filter.mp hχ).2)
                rw [Finset.mem_singleton]
                exact eq_inv_of_mul_eq_one_left hloc.1
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_sing fun _ _ _ => by positivity).trans ?_
              rw [Finset.sum_singleton]
              dsimp only [B1, B2]
              rw [norm_mul, norm_mul, norm_mul, norm_mul]
              have h1 := hq34_bd ω ((lift ψ₁)⁻¹ * lift ψ₁) t
              have h2 := hq2w_bad t hloc0.2
              have h3 := hq30_le β hβ_bd (lift ψ₁)⁻¹ t
              have h4 := hq34_bd (-ω) (((lift ψ₁)⁻¹ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)
              have h5 := hq2w_le1 (-v0) ((lift ψ₁)⁻¹ * lift ξ)⁻¹ (u - t)
              have h6 := hq30_le (fun n => star (β n)) (fun n hn => by rw [norm_star]; exact hβ_bd n hn)
                ((lift ψ₁)⁻¹ * lift ξ)⁻¹ (u - t)
              calc (‖q34 A_set V Y ω η (q * h) ((lift ψ₁)⁻¹ * lift ψ₁) t‖ * ‖q2w M h Z v0 (q * h) (lift ψ₁)⁻¹ t‖ *
                      ‖q30 N β (q * h) (lift ψ₁)⁻¹ t‖) *
                    (‖q34 A_set V Y (-ω) η (q * h) (((lift ψ₁)⁻¹ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t)‖ *
                      ‖q2w M h Z (-v0) (q * h) ((lift ψ₁)⁻¹ * lift ξ)⁻¹ (u - t)‖ *
                      ‖q30 N (fun n => star (β n)) (q * h) ((lift ψ₁)⁻¹ * lift ξ)⁻¹ (u - t)‖)
                  ≤ (4 * E_fp * Bbeta) * (4 * 1 * Bbeta) :=
                    mul_le_mul
                      (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) h3 (norm_nonneg _) (by positivity))
                      (mul_le_mul (mul_le_mul h4 h5 (norm_nonneg _) (by norm_num)) h6 (norm_nonneg _) (by norm_num))
                      (by positivity) (by positivity)
                _ = 16 * Bbeta ^ 2 * E_fp := by ring
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
              split_ifs <;> positivity
        refine hχ_split.trans (add_le_add le_rfl ?_)
        dsimp only [f_bad]
        by_cases htb : |t| ≤ T_bad
        · rw [if_pos htb, Set.indicator_of_mem (abs_le.mp htb)]
        · rw [if_neg htb, Set.indicator_of_notMem (fun hm => htb (abs_le.mpr hm))]
      have hfgood_int : IntegrableOn f_good (Set.Icc (-B_t0) B_t0) volume := by
        have hc : Continuous f_good :=
          continuous_const.mul (continuous_sum_finset Finset.univ _ fun χ _ =>
            ((continuous_q2w M h Z v0 (q * h) χ).mul (continuous_q30 N β (q * h) χ)).norm.mul
            (((continuous_q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹).mul
              (continuous_q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹)).comp
              (continuous_const.sub continuous_id)).norm)
        exact hc.continuousOn.integrableOn_compact isCompact_Icc
      have hfbad_int : Integrable f_bad volume :=
        (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
      have hbad_val : ∫ t in Set.Icc (-B_t0) B_t0, f_bad t ≤ 32 * Bbeta ^ 2 * T_bad * E_fp := by
        calc ∫ t in Set.Icc (-B_t0) B_t0, f_bad t
            ≤ ∫ t : ℝ, f_bad t := setIntegral_le_integral hfbad_int (ae_of_all _ fun t => by
              dsimp [f_bad]; by_cases h' : t ∈ Set.Icc (-T_bad) T_bad
              · rw [Set.indicator_of_mem h']; positivity
              · rw [Set.indicator_of_notMem h'])
          _ = ∫ _t in Set.Icc (-T_bad) T_bad, (16 * Bbeta ^ 2 * E_fp) := integral_indicator measurableSet_Icc
          _ = (T_bad - (-T_bad)) * (16 * Bbeta ^ 2 * E_fp) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          _ = 32 * Bbeta ^ 2 * T_bad * E_fp := by ring
      have hgood_val : ∫ t in Set.Icc (-B_t0) B_t0, f_good t ≤
          ((q * h).totient : ℝ) * (4 * Δ * C_ls * (B_t0 + 16 * r_xh) / (X : ℝ)) := by
        dsimp only [f_good]
        rw [integral_const_mul]
        have hXqh : (X : ℝ) / ((q * h : ℕ) : ℝ) ≤ r_xh := by
          dsimp only [r_xh]; push_cast
          refine div_le_div_of_nonneg_left hX_pos.le hh_pos ?_
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        have hC_nn : 0 ≤ C_ls := hCls_nn
        calc (4 * Δ) * ∫ t in Set.Icc (-B_t0) B_t0, _
            ≤ (4 * Δ) * (((q * h).totient : ℝ) * (B_t0 + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * C_ls / (X : ℝ)) :=
              mul_le_mul_of_nonneg_left (hAMGM_hls u B_t0 hBt0) (by positivity)
          _ ≤ (4 * Δ) * (((q * h).totient : ℝ) * (B_t0 + 16 * r_xh) * C_ls / (X : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [mul_div_assoc]; linarith) hphi_pos.le) hC_nn)
                hX_pos.le) (by positivity)
          _ = ((q * h).totient : ℝ) * (4 * Δ * C_ls * (B_t0 + 16 * r_xh) / (X : ℝ)) := by ring
      calc ∫ t in Set.Icc (-B_t0) B_t0, W_t t * S_B u t
          ≤ ∫ t in Set.Icc (-B_t0) B_t0, (f_good t + f_bad t) :=
            setIntegral_mono_on (hWtS_int u).integrableOn (hfgood_int.add hfbad_int.integrableOn) measurableSet_Icc hpt_bulk
        _ = (∫ t in Set.Icc (-B_t0) B_t0, f_good t) + (∫ t in Set.Icc (-B_t0) B_t0, f_bad t) :=
            integral_add hfgood_int hfbad_int.integrableOn
        _ ≤ ((q * h).totient : ℝ) * (4 * Δ * C_ls * (B_t0 + 16 * r_xh) / (X : ℝ)) +
              32 * Bbeta ^ 2 * T_bad * E_fp := add_le_add hgood_val hbad_val
    linarith
  let U_bd : ℝ := ((q * h).totient : ℝ) * (
      32 * (2 * Real.pi) ^ 2 * r_xh * Bbeta ^ 2 / (X : ℝ) ^ 2 +
      64 * (2 * Real.pi) ^ 2 * C_ls * r_xh * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) +
      4 * Δ * C_ls * (B_t0 + 16 * r_xh) / (X : ℝ)) +
    32 * Bbeta ^ 2 * T_bad * E_fp
  have hU_nn : 0 ≤ U_bd := by dsimp [U_bd]; positivity
  have hu_int_le : (∫ u : ℝ, W_u u * ∫ t : ℝ, W_t t * S_B u t) ≤ 2 * (2 * Real.pi) * U_bd := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ => W_u u * ∫ t : ℝ, W_t t * S_B u t) volume := by
      have hcW : Continuous W_u := (continuous_const.add (continuous_abs.div_const (2 * Real.pi))).rpow_const fun _ =>
        Or.inl (by positivity : (0 : ℝ) < 1 + |_| / (2 * Real.pi)).ne'
      have hcP : Continuous (fun p : ℝ × ℝ => W_t p.2 * S_B p.1 p.2) :=
        (((continuous_const.add (continuous_abs.div_const (2 * Real.pi * r_xh))).rpow_const fun _ =>
          Or.inl (by positivity : (0 : ℝ) < 1 + |_| / (2 * Real.pi * r_xh)).ne').comp continuous_snd).mul hcont_P
      exact hcW.aestronglyMeasurable.mul hcP.aestronglyMeasurable.integral_prod_right'
    have hint_lhs : Integrable (fun u : ℝ => W_u u * ∫ t : ℝ, W_t t * S_B u t) volume := by
      refine (hWu_int.const_mul U_bd).mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))]
      exact (mul_le_mul_of_nonneg_left (ht_uniform u) (by positivity)).trans_eq (mul_comm _ _)
    calc ∫ u : ℝ, W_u u * ∫ t : ℝ, W_t t * S_B u t
        ≤ ∫ u : ℝ, U_bd * W_u u := integral_mono hint_lhs (hWu_int.const_mul U_bd) fun u =>
          (mul_le_mul_of_nonneg_left (ht_uniform u) (by positivity)).trans_eq (mul_comm _ _)
      _ = U_bd * ∫ u : ℝ, W_u u := integral_const_mul _ _
      _ ≤ U_bd * (2 * (2 * Real.pi)) := mul_le_mul_of_nonneg_left hWu_val hU_nn
      _ = 2 * (2 * Real.pi) * U_bd := by ring
  calc ((q : ℝ) / ((q * h).totient : ℝ)) * ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ * S_B u t
      ≤ ((q : ℝ) / ((q * h).totient : ℝ)) *
          ((C_G * (1 / r_xh) * (1 + |ω|) ^ 4) * (2 * (2 * Real.pi) * U_bd)) := by
        refine mul_le_mul_of_nonneg_left (hstep_G.trans (mul_le_mul_of_nonneg_left hu_int_le (by positivity))) (by positivity)
    _ ≤ C_G * (1 + |ω|) ^ 4 * (
          256 * (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 +
          256 * (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) +
          16 * (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) +
          64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) * Bbeta ^ 2 * T_bad * E_fp / (X : ℝ)) := by
        have hC_nn : 0 ≤ C_ls := hCls_nn
        have hrew : ((q : ℝ) / ((q * h).totient : ℝ)) * ((C_G * (1 / r_xh) * (1 + |ω|) ^ 4) * (2 * (2 * Real.pi) * U_bd)) =
            C_G * (1 + |ω|) ^ 4 * (
              64 * (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 +
              128 * (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) +
              8 * (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) +
              64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) * Bbeta ^ 2 * T_bad * E_fp / (X : ℝ)) := by
          dsimp only [U_bd, r_xh]
          push_cast
          field_simp [hphi_pos.ne', hX_pos.ne', hh_pos.ne']
          ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 64 * (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 ≤
            256 * (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 := by
          have : 0 ≤ (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 := by positivity
          have ha : 64 * (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 =
              64 * ((2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2) := by ring
          have hb : 256 * (2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2 =
              256 * ((2 * Real.pi) ^ 3 * (q : ℝ) * Bbeta ^ 2 / (X : ℝ) ^ 2) := by ring
          linarith only [this, ha, hb]
        have h2 : 128 * (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) ≤
            256 * (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) := by
          have : 0 ≤ (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) := by positivity
          have ha : 128 * (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) =
              128 * ((2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) := by ring
          have hb : 256 * (2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) =
              256 * ((2 * Real.pi) ^ 3 * (q : ℝ) * C_ls * ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) := by ring
          linarith only [this, ha, hb]
        have h3 : 8 * (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) ≤
            16 * (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) := by
          have : 0 ≤ (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) := by positivity
          have ha : 8 * (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) =
              8 * ((2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ)) := by ring
          have hb : 16 * (2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ) =
              16 * ((2 * Real.pi) * (q : ℝ) * Δ * C_ls * (B_t0 / r_xh + 16) / (X : ℝ)) := by ring
          linarith only [this, ha, hb]
        linarith only [h1, h2, h3]
set_option maxHeartbeats 800000 in
lemma eventually_C_log_pow_le_exp_rpow (C P α : ℝ) (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop, C * L ^ P ≤ Real.exp (L ^ α) := by
  have hlim : Tendsto (fun t : ℝ => t ^ (P / α) * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (⌈max (P / α) 0⌉₊)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : P / α ≤ (⌈max (P / α) 0⌉₊ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have hpow : t ^ (P / α) ≤ t ^ (⌈max (P / α) 0⌉₊ : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht hle
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have hcomp : Tendsto (fun L : ℝ => (L ^ α) ^ (P / α) * Real.exp (-(L ^ α))) atTop (𝓝 0) :=
    hlim.comp (tendsto_rpow_atTop hα)
  have hlt : ∀ᶠ L : ℝ in atTop, (L ^ α) ^ (P / α) * Real.exp (-(L ^ α)) < 1 / (max C 1) :=
    (tendsto_order.mp hcomp).2 _ (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
  have hLpos : 0 < L := by linarith
  have hpow_eq : (L ^ α) ^ (P / α) = L ^ P := by
    rw [← Real.rpow_mul hLpos.le, mul_div_cancel₀ P hα.ne']
  rw [hpow_eq, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hLlt
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h1 : L ^ P * (max C 1) < Real.exp (L ^ α) := by
    have := mul_lt_mul_of_pos_right hLlt hmax_pos
    field_simp [hmax_pos.ne'] at this
    linarith
  nlinarith [Real.rpow_pos_of_pos hLpos P]
set_option maxHeartbeats 800000 in
lemma eventually_C_pow_le_rpow (C P δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, C * L ^ P ≤ Real.exp (δ * L) := by
  have h := eventually_C_log_pow_le_exp_rpow (C / δ ^ P) P 1 zero_lt_one
  have hcomp := (tendsto_id.const_mul_atTop hδ).eventually h
  filter_upwards [eventually_ge_atTop (1 : ℝ), hcomp] with L hL1 hL
  have hLpos : 0 < L := by linarith
  dsimp only [id] at hL
  simp only [Real.rpow_one] at hL
  rw [Real.mul_rpow hδ.le hLpos.le] at hL
  have hδp : 0 < δ ^ P := Real.rpow_pos_of_pos hδ P
  have heq : C / δ ^ P * (δ ^ P * L ^ P) = C * L ^ P := by field_simp [hδp.ne']
  rwa [heq] at hL
set_option maxHeartbeats 2000000 in
private lemma qfx_asymptotic_thresholds
    {C_G C_grh C_M A0 C_beta C_0 A_pos E_t K1 K2 δ0 : ℝ}
    (hCG_pos : 0 < C_G) (hC_grh : 0 < C_grh) (hCM_ge1 : 1 ≤ C_M)
    (vu : 0 ≤ A0) (k0 : 0 ≤ C_beta) (hC0 : 0 ≤ C_0)
    (hA_pos : 1 ≤ A_pos) (hEt : E_t = A_pos + 6 * A0 + 2)
    (hK1 : K1 = E_t + 5 * A0 + 2 * C_beta + 10)
    (hK2 : K2 = E_t + K1 + 5 * A0 + 2 * C_beta + 10)
    (hδ0_pos : 0 < δ0) :
    ∀ᶠ L : ℝ in atTop,
    64 ≤ L ∧
    32 * (2 * L) ^ (3 * A0) + 32 < Real.exp ((L / 2) ^ (1 / 10 : ℝ)) ∧
    (2 * L) ^ (1 / 12 : ℝ) ≤ (L / 2) ^ (1 / 10 : ℝ) - Real.log 4 ∧
    (2 * L) ^ (1 / 5 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) ∧
    (2 * L) ^ (3 / 10 : ℝ) ≤ L ^ (1 / 3 : ℝ) ∧
    Real.log 9 ≤ (L / 2) ^ (3 / 10 : ℝ) ∧
    Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 4) ∧
    L ^ A0 * Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 2) ∧
    16 ≤ Real.exp (L ^ (1 / 12 : ℝ)) ∧
    8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10)) ≤ L ^ (-K2) / 4 ∧
    8 * (12020 * (3 * L ^ A0)) * (2 * L) *
      (1 / Real.exp (L ^ (1 / 12 : ℝ)) + C_grh * (Real.exp (L ^ (1 / 12 : ℝ))) ^ (-(1 / 4 : ℝ)) * (10 * L) ^ 2) ≤
      L ^ (-K2) / 4 ∧
    2 * L ^ (K2 + 2 * A0 + 10) + 32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) ≤
      L ^ (2 * K2 + 4 * A0 + 20) ∧
    2 * Real.exp (L / 2) * (2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ))) ≤
      Real.exp (10 * L) ∧
    2 * Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) ∧
    1 ≤ Real.exp (L * δ0 / 10) - 1 ∧
    Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) - 1 ∧
    2 + L ^ (2 * K2 + 4 * A0 + 20) + Real.exp (C_0 * L) ≤ Real.exp ((C_0 + 1) * L) ∧
    Real.exp (L / 2) * Real.exp (L / 4) ≤ Real.exp (L) ∧
    2 * C_M * 2 * Real.exp (-(δ0 / 20) * L) ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 ∧
    192 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) ≤
      Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 ∧
    C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta)) / Real.exp L ≤
      L ^ (-E_t) / 4 ∧
    C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
      (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1))) ≤
      L ^ (-E_t) / 4 ∧
    C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
      (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1)) ≤
      L ^ (-E_t) / 4 ∧
    C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
      L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ)))) ≤
      L ^ (-E_t) / 4 := by
  have h1 : ∀ᶠ L : ℝ in atTop, 64 ≤ L := eventually_ge_atTop 64
  have h2 : ∀ᶠ L : ℝ in atTop, 32 * (2 * L) ^ (3 * A0) + 32 < Real.exp ((L / 2) ^ (1 / 10 : ℝ)) := by
    have ha := eventually_C_log_pow_le_exp_rpow (64 * (4 : ℝ) ^ (3 * A0) + 64) (3 * A0) (1 / 10 : ℝ) (by norm_num)
    have hb := (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually ha
    filter_upwards [eventually_ge_atTop (4 : ℝ), hb] with L hL4 hLt
    have hL2 : 1 ≤ L / 2 := by linarith
    have hpow : (2 * L) ^ (3 * A0) = (4 : ℝ) ^ (3 * A0) * (L / 2) ^ (3 * A0) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
    have hge1 : 1 ≤ (L / 2) ^ (3 * A0) := Real.one_le_rpow hL2 (by positivity)
    rw [hpow]
    have h32 : 32 ≤ 32 * (L / 2) ^ (3 * A0) := by nlinarith
    have hpos4 : 0 < (4 : ℝ) ^ (3 * A0) * (L / 2) ^ (3 * A0) := by positivity
    have hposL : 0 < (L / 2) ^ (3 * A0) := by positivity
    dsimp only [id] at hLt
    nlinarith
  have h3 : ∀ᶠ L : ℝ in atTop, (2 * L) ^ (1 / 12 : ℝ) ≤ (L / 2) ^ (1 / 10 : ℝ) - Real.log 4 := by
    have ha : Tendsto (fun L : ℝ => ((2 : ℝ) ^ (1 / 12 : ℝ) * L ^ (-(1 / 60 : ℝ)) +
        Real.log 4 * L ^ (-(1 / 10 : ℝ)))) atTop (𝓝 0) := by
      have h_a : Tendsto (fun L : ℝ => (2 : ℝ) ^ (1 / 12 : ℝ) * L ^ (-(1 / 60 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 60)).const_mul ((2 : ℝ) ^ (1 / 12 : ℝ))
      have h_b : Tendsto (fun L : ℝ => Real.log 4 * L ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul (Real.log 4)
      simpa using h_a.add h_b
    have hlt := (tendsto_order.mp ha).2 ((1 / 2 : ℝ) ^ (1 / 10 : ℝ)) (by positivity)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hmul := mul_lt_mul_of_pos_right hLlt (Real.rpow_pos_of_pos hLpos (1 / 10 : ℝ))
    have heq1 : (2 : ℝ) ^ (1 / 12 : ℝ) * L ^ (-(1 / 60 : ℝ)) * L ^ (1 / 10 : ℝ) = (2 * L) ^ (1 / 12 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hLpos, show -(1 / 60 : ℝ) + 1 / 10 = 1 / 12 by norm_num,
        ← Real.mul_rpow (by norm_num) hLpos.le]
    have heq2 : Real.log 4 * L ^ (-(1 / 10 : ℝ)) * L ^ (1 / 10 : ℝ) = Real.log 4 := by
      rw [mul_assoc, ← Real.rpow_add hLpos, show -(1 / 10 : ℝ) + 1 / 10 = 0 by norm_num, Real.rpow_zero, mul_one]
    have heq3 : (1 / 2 : ℝ) ^ (1 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = (L / 2) ^ (1 / 10 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hLpos.le]; congr 1; ring
    rw [add_mul, heq1, heq2, heq3] at hmul
    linarith
  have h4 : ∀ᶠ L : ℝ in atTop, (2 * L) ^ (1 / 5 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have h2le : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hLle : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact mul_le_mul h2le hLle (by positivity) (by norm_num)
  have h5 : ∀ᶠ L : ℝ in atTop, (2 * L) ^ (3 / 10 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
    have ha : Tendsto (fun L : ℝ => (2 : ℝ) ^ (3 / 10 : ℝ) * L ^ (-(1 / 30 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 30)).const_mul ((2 : ℝ) ^ (3 / 10 : ℝ))
    have hlt := (tendsto_order.mp ha).2 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hmul := mul_lt_mul_of_pos_right hLlt (Real.rpow_pos_of_pos hLpos (1 / 3 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hLpos, show -(1 / 30 : ℝ) + 1 / 3 = 3 / 10 by norm_num,
      ← Real.mul_rpow (by norm_num) hLpos.le, one_mul] at hmul
    exact hmul.le
  have h6 : ∀ᶠ L : ℝ in atTop, Real.log 9 ≤ (L / 2) ^ (3 / 10 : ℝ) := by
    have ha := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact (tendsto_atTop.mp ha) (Real.log 9)
  have h7 : ∀ᶠ L : ℝ in atTop, Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 4) := by
    have ha : Tendsto (fun L : ℝ => 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (2 * (2 : ℝ) ^ (1 / 3 : ℝ))
    have hlt := (tendsto_order.mp ha).2 (1 / 4 : ℝ) (by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_lt_mul_of_pos_right hLlt hLpos
    have heq : 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-(2 / 3 : ℝ)) * L = 2 * (2 * L) ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add_one hLpos.ne', show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num,
        ← mul_assoc, mul_assoc 2, ← Real.mul_rpow (by norm_num) hLpos.le]
    rw [heq] at hmul; linarith
  have h8 : ∀ᶠ L : ℝ in atTop, L ^ A0 * Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 2) := by
    have ha := eventually_C_pow_le_rpow 1 A0 (1 / 4 : ℝ) (by norm_num)
    filter_upwards [h7, ha] with L hL7 hLa
    calc L ^ A0 * Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ))
        ≤ Real.exp (1 / 4 * L) * Real.exp (L / 4) :=
          mul_le_mul (by simpa using hLa) hL7 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (L / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h9 : ∀ᶠ L : ℝ in atTop, 16 ≤ Real.exp (L ^ (1 / 12 : ℝ)) := by
    have ha := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12))
    exact (tendsto_atTop.mp ha) 16
  have h10 : ∀ᶠ L : ℝ in atTop,
      8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10)) ≤ L ^ (-K2) / 4 := by
    have ha : Tendsto (fun L : ℝ => (4 * 8 * 2 * 12000 * (2 * Real.pi) * 9) * L ^ (-(9 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).const_mul _
    have hlt := (tendsto_order.mp ha).2 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hrew : 8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10)) =
        (8 * 2 * 12000 * (2 * Real.pi) * 9) * (L ^ (1 + 2 * A0) / L ^ (K2 + 2 * A0 + 10)) := by
      have hsq : (L ^ A0) ^ 2 = L ^ (2 * A0) := by
        rw [← Real.rpow_natCast (L ^ A0) 2, ← Real.rpow_mul hLpos.le]; push_cast; congr 1; ring
      have h1L : L * (L ^ A0) ^ 2 = L ^ (1 + 2 * A0) := by
        rw [hsq, Real.rpow_add hLpos, Real.rpow_one]
      calc 8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10))
          = (8 * 2 * 12000 * (2 * Real.pi) * 9) * ((L * (L ^ A0) ^ 2) / L ^ (K2 + 2 * A0 + 10)) := by ring
        _ = _ := by rw [h1L]
    rw [hrew, ← Real.rpow_sub hLpos, show (1 + 2 * A0) - (K2 + 2 * A0 + 10) = -(9 : ℝ) + (-K2) by ring,
      Real.rpow_add hLpos]
    have hpos_K2 : 0 < L ^ (-K2) := Real.rpow_pos_of_pos hLpos (-K2)
    nlinarith
  have h11 : ∀ᶠ L : ℝ in atTop,
      8 * (12020 * (3 * L ^ A0)) * (2 * L) *
        (1 / Real.exp (L ^ (1 / 12 : ℝ)) + C_grh * (Real.exp (L ^ (1 / 12 : ℝ))) ^ (-(1 / 4 : ℝ)) * (10 * L) ^ 2) ≤
        L ^ (-K2) / 4 := by
    let C11 : ℝ := 4 * 8 * 12020 * 3 * 2 * (1 + C_grh * 100)
    have ha := eventually_C_log_pow_le_exp_rpow (C11 * (4 : ℝ) ^ (A0 + K2 + 3)) (A0 + K2 + 3) (1 / 12 : ℝ) (by norm_num)
    have hb : ∀ᶠ L : ℝ in atTop, C11 * L ^ (A0 + K2 + 3) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ)) := by
      have hc := eventually_C_log_pow_le_exp_rpow (C11 * ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3))
        (A0 + K2 + 3) (1 / 12 : ℝ) (by norm_num)
      have hd := (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < (4 : ℝ) ^ (12 : ℝ))).eventually hc
      filter_upwards [eventually_ge_atTop (1 : ℝ), hd] with L hL1 hLd
      have hLpos : 0 < L := by linarith
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (12 : ℝ) := by positivity
      have h1 : (L / (4 : ℝ) ^ (12 : ℝ)) ^ (1 / 12 : ℝ) = (1 / 4 : ℝ) * L ^ (1 / 12 : ℝ) := by
        rw [Real.div_rpow hLpos.le h4pos.le, ← Real.rpow_mul (by norm_num),
          show (12 : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one]
        ring
      have h2 : (L / (4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) = L ^ (A0 + K2 + 3) / ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) :=
        Real.div_rpow hLpos.le h4pos.le (A0 + K2 + 3)
      dsimp only [id] at hLd
      rw [h1, h2] at hLd
      have hne : ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) ≠ 0 := (Real.rpow_pos_of_pos h4pos _).ne'
      have hrew : C11 * ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) *
          (L ^ (A0 + K2 + 3) / ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3)) = C11 * L ^ (A0 + K2 + 3) := by
        field_simp [hne]
      rwa [hrew] at hLd
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb] with L hL1 hLb
    have hLpos : 0 < L := by linarith
    have hexp_ge : 1 ≤ Real.exp (L ^ (1 / 12 : ℝ)) := Real.one_le_exp (by positivity)
    have hinv1 : 1 / Real.exp (L ^ (1 / 12 : ℝ)) ≤ Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by
      rw [one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hLpos.le (1 / 12 : ℝ)])
    have hinv2 : (Real.exp (L ^ (1 / 12 : ℝ))) ^ (-(1 / 4 : ℝ)) = Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hinv2]
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hsum : 1 / Real.exp (L ^ (1 / 12 : ℝ)) + C_grh * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) * (10 * L) ^ 2 ≤
        (1 + C_grh * 100) * L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by
      have h1 : 1 / Real.exp (L ^ (1 / 12 : ℝ)) ≤ L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) :=
        hinv1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hL2)
      have h2 : C_grh * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) * (10 * L) ^ 2 =
          (C_grh * 100) * L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by ring
      linarith
    have hpow_comb : L ^ A0 * L * L ^ 2 = L ^ (A0 + 3) := by
      rw [mul_assoc, show L * L ^ 2 = L ^ (3 : ℝ) by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
        ← Real.rpow_add hLpos]
    have hfin : 4 * (8 * (12020 * (3 * L ^ A0)) * (2 * L) *
        ((1 + C_grh * 100) * L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))))) ≤ L ^ (-K2) := by
      rw [Real.exp_neg, show 4 * (8 * (12020 * (3 * L ^ A0)) * (2 * L) *
          ((1 + C_grh * 100) * L ^ 2 * (Real.exp ((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ)))⁻¹)) =
          C11 * (L ^ A0 * L * L ^ 2) / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ)) by dsimp [C11]; ring,
        hpow_comb, div_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_right hLb (Real.rpow_pos_of_pos hLpos (-K2)).le
      have hpow_eq : C11 * L ^ (A0 + K2 + 3) * L ^ (-K2) = C11 * L ^ (A0 + 3) := by
        rw [mul_assoc, ← Real.rpow_add hLpos]; congr 2; ring
      rw [hpow_eq] at hmul
      linarith
    have hstep := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8 * (12020 * (3 * L ^ A0)) * (2 * L))
    linarith
  have h12 : ∀ᶠ L : ℝ in atTop,
      2 * L ^ (K2 + 2 * A0 + 10) + 32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) ≤
        L ^ (2 * K2 + 4 * A0 + 20) := by
    have ha : Tendsto (fun L : ℝ => (2 + 32 * 12020 * 3 * 2 * C_grh) * L ^ (-(9 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).const_mul _
    have hlt := (tendsto_order.mp ha).2 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hK2_pos : 0 ≤ K2 := by linarith
    have h1 : L ^ (K2 + 2 * A0 + 10) ≤ L ^ (2 * K2 + 4 * A0 + 11) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : L ^ A0 * L / L ^ (-K2) = L ^ (K2 + A0 + 1) := by
      rw [← Real.rpow_add_one hLpos.ne', ← Real.rpow_sub hLpos]; congr 1; ring
    have h3 : L ^ (K2 + A0 + 1) ≤ L ^ (2 * K2 + 4 * A0 + 11) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h4 : (2 + 32 * 12020 * 3 * 2 * C_grh) * L ^ (2 * K2 + 4 * A0 + 11) ≤ L ^ (2 * K2 + 4 * A0 + 20) := by
      have hmul := mul_lt_mul_of_pos_right hLlt (Real.rpow_pos_of_pos hLpos (2 * K2 + 4 * A0 + 20))
      rw [mul_assoc, ← Real.rpow_add hLpos, show -(9 : ℝ) + (2 * K2 + 4 * A0 + 20) = 2 * K2 + 4 * A0 + 11 by ring,
        one_mul] at hmul
      exact hmul.le
    have hrew : 32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) =
        (32 * 12020 * 3 * 2 * C_grh) * (L ^ A0 * L / L ^ (-K2)) := by ring
    rw [hrew, h2]
    nlinarith [hC_grh]
  have h13 : ∀ᶠ L : ℝ in atTop,
      2 * Real.exp (L / 2) * (2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ))) ≤
        Real.exp (10 * L) := by
    have ha := eventually_C_pow_le_rpow 1 K1 1 zero_lt_one
    have hb := eventually_C_pow_le_rpow 1 (K2 + 2 * A0 + 10) 1 zero_lt_one
    have hc : ∀ᶠ L : ℝ in atTop, 2 * L ^ (1 / 4 : ℝ) ≤ L := by
      have hlim : Tendsto (fun L : ℝ => 2 * L ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 2
      filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp hlim).2 1 zero_lt_one] with L hL1 hLt
      have hLpos : 0 < L := by linarith
      have hmul := mul_lt_mul_of_pos_right hLt hLpos
      rw [mul_assoc, ← Real.rpow_add_one hLpos.ne', show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, one_mul] at hmul
      exact hmul.le
    filter_upwards [eventually_ge_atTop (4 : ℝ), ha, hb, hc] with L hL4 hLa hLb hLc
    have hexp1 : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
    have h1 : 2 ≤ 2 * Real.exp (2 * L) := by nlinarith [Real.one_le_exp (by linarith : 0 ≤ 2 * L)]
    have h2 : Real.exp L * L ^ K1 ≤ Real.exp (2 * L) := by
      calc Real.exp L * L ^ K1 ≤ Real.exp L * Real.exp (1 * L) :=
            mul_le_mul_of_nonneg_left (by simpa using hLa) (Real.exp_pos _).le
        _ = Real.exp (2 * L) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : L ^ (K2 + 2 * A0 + 10) ≤ Real.exp (2 * L) :=
      (by simpa using hLb : L ^ (K2 + 2 * A0 + 10) ≤ Real.exp (1 * L)).trans (Real.exp_le_exp.mpr (by linarith))
    have h4 : 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)) ≤ 2 * Real.exp (2 * L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have h12 : (12 : ℝ) ≤ Real.exp (7 * L) := by
      linarith [Real.add_one_le_exp (7 * L)]
    calc 2 * Real.exp (L / 2) * (2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)))
        ≤ 2 * Real.exp L * (6 * Real.exp (2 * L)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
            (by linarith) (by positivity) (by positivity)
      _ = 12 * Real.exp (3 * L) := by
          rw [show 2 * Real.exp L * (6 * Real.exp (2 * L)) = 12 * (Real.exp L * Real.exp (2 * L)) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (7 * L) * Real.exp (3 * L) := mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
      _ = Real.exp (10 * L) := by rw [← Real.exp_add]; congr 1; ring
  have h14 : ∀ᶠ L : ℝ in atTop, 2 * Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) := by
    have ha : Tendsto (fun L : ℝ => Real.exp (L * δ0 / 60)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_mul_const hδ0_pos).atTop_div_const (by norm_num))
    filter_upwards [(tendsto_atTop.mp ha) 2] with L hL
    calc 2 * Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 60) * Real.exp (L * δ0 / 12) :=
          mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
      _ = Real.exp (L * δ0 / 10) := by rw [← Real.exp_add]; congr 1; ring
  have h15 : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.exp (L * δ0 / 10) - 1 := by
    have ha : Tendsto (fun L : ℝ => Real.exp (L * δ0 / 10)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_mul_const hδ0_pos).atTop_div_const (by norm_num))
    filter_upwards [(tendsto_atTop.mp ha) 2] with L hL; linarith
  have h16 : ∀ᶠ L : ℝ in atTop, Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) - 1 := by
    filter_upwards [h14, eventually_ge_atTop (1 : ℝ)] with L hL14 hL1
    have : 1 ≤ Real.exp (L * δ0 / 12) := Real.one_le_exp (by positivity)
    linarith
  have h17 : ∀ᶠ L : ℝ in atTop, 2 + L ^ (2 * K2 + 4 * A0 + 20) + Real.exp (C_0 * L) ≤ Real.exp ((C_0 + 1) * L) := by
    have ha := eventually_C_pow_le_rpow 1 (2 * K2 + 4 * A0 + 20) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [eventually_ge_atTop (6 : ℝ), ha] with L hL6 hLa
    have h1 : 3 ≤ Real.exp (L / 2) := by
      linarith [Real.add_one_le_exp (L / 2)]
    have h2 : L ^ (2 * K2 + 4 * A0 + 20) ≤ Real.exp ((C_0 + 1 / 2) * L) :=
      (by simpa using hLa : L ^ (2 * K2 + 4 * A0 + 20) ≤ Real.exp (1 / 2 * L)).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    have h3 : Real.exp (C_0 * L) ≤ Real.exp ((C_0 + 1 / 2) * L) := Real.exp_le_exp.mpr (by nlinarith)
    have h4 : (2 : ℝ) ≤ Real.exp ((C_0 + 1 / 2) * L) := by
      have := Real.add_one_le_exp ((C_0 + 1 / 2) * L)
      nlinarith
    calc 2 + L ^ (2 * K2 + 4 * A0 + 20) + Real.exp (C_0 * L)
        ≤ 3 * Real.exp ((C_0 + 1 / 2) * L) := by linarith
      _ ≤ Real.exp (L / 2) * Real.exp ((C_0 + 1 / 2) * L) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((C_0 + 1) * L) := by rw [← Real.exp_add]; congr 1; ring
  have h18 : ∀ᶠ L : ℝ in atTop, Real.exp (L / 2) * Real.exp (L / 4) ≤ Real.exp L := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL0
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h19 : ∀ᶠ L : ℝ in atTop,
      2 * C_M * 2 * Real.exp (-(δ0 / 20) * L) ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 := by
    have ha : Tendsto (fun L : ℝ => Real.exp ((δ0 / 40) * L)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    have hb : ∀ᶠ L : ℝ in atTop, L ^ (1 / 2 : ℝ) ≤ (δ0 / 40) * L := by
      have hlim : Tendsto (fun L : ℝ => L ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp hlim).2 (δ0 / 40) (by positivity)] with L hL1 hLt
      have hLpos : 0 < L := by linarith
      have hmul := mul_lt_mul_of_pos_right hLt hLpos
      rw [← Real.rpow_add_one hLpos.ne', show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hmul
      exact hmul.le
    filter_upwards [(tendsto_atTop.mp ha) (8 * C_M), hb] with L hLa hLb
    have h1 : 8 * C_M * Real.exp (-(δ0 / 20) * L) ≤ Real.exp (-(δ0 / 40) * L) := by
      calc 8 * C_M * Real.exp (-(δ0 / 20) * L)
          ≤ Real.exp ((δ0 / 40) * L) * Real.exp (-(δ0 / 20) * L) := mul_le_mul_of_nonneg_right hLa (Real.exp_pos _).le
        _ = Real.exp (-(δ0 / 40) * L) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(δ0 / 40) * L) ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h20 : ∀ᶠ L : ℝ in atTop,
      192 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) ≤
        Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 := by
    have ha : Tendsto (fun L : ℝ => (6 * L ^ (-(1 / 3 : ℝ)) + L ^ (-(1 / 6 : ℝ)))) atTop (𝓝 0) := by
      have h_a : Tendsto (fun L : ℝ => 6 * L ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 6
      have h_b := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      simpa using h_a.add h_b
    have hb : Tendsto (fun L : ℝ => Real.exp ((δ0 / 24) * L ^ (2 / 3 : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (by positivity))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_order.mp ha).2 (δ0 / 24) (by positivity),
      (tendsto_atTop.mp hb) (384 * Real.exp 6)] with L hL1 hLa hLb
    have hLpos : 0 < L := by linarith
    have hmul := mul_lt_mul_of_pos_right hLa (Real.rpow_pos_of_pos hLpos (2 / 3 : ℝ))
    have heq1 : 6 * L ^ (-(1 / 3 : ℝ)) * L ^ (2 / 3 : ℝ) = 6 * L ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hLpos]; norm_num
    have heq2 : L ^ (-(1 / 6 : ℝ)) * L ^ (2 / 3 : ℝ) = L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    rw [add_mul, heq1, heq2] at hmul
    have h1 : 384 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) ≤
        Real.exp (-(L ^ (1 / 2 : ℝ))) := by
      calc _ ≤ Real.exp ((δ0 / 24) * L ^ (2 / 3 : ℝ)) * Real.exp (6 * L ^ (1 / 3 : ℝ)) *
            Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by
            gcongr
        _ = Real.exp (6 * L ^ (1 / 3 : ℝ) - (δ0 / 24) * L ^ (2 / 3 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h21 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta)) / Real.exp L ≤
        L ^ (-E_t) / 4 := by
    let C21 : ℝ := 4 * C_G * 81 * 256 * (2 * Real.pi) ^ 3
    have ha := eventually_C_pow_le_rpow C21 (5 * A0 + 2 * C_beta + E_t) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), ha] with L hL1 hLa
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L ^ A0 * L ^ (2 * C_beta) = L ^ (5 * A0 + 2 * C_beta) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta))) =
        C21 * L ^ (5 * A0 + 2 * C_beta) := by
      dsimp [C21]; rw [← hpow]; ring
    rw [div_le_iff₀ (Real.exp_pos L)]
    have hmul := mul_le_mul_of_nonneg_right (by simpa using hLa : C21 * L ^ (5 * A0 + 2 * C_beta + E_t) ≤ Real.exp L)
      (Real.rpow_pos_of_pos hLpos (-E_t)).le
    have heq : C21 * L ^ (5 * A0 + 2 * C_beta + E_t) * L ^ (-E_t) = C21 * L ^ (5 * A0 + 2 * C_beta) := by
      rw [mul_assoc, ← Real.rpow_add hLpos]; congr 2; ring
    rw [heq] at hmul
    linarith
  have h22 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1))) ≤
        L ^ (-E_t) / 4 := by
    let C22 : ℝ := 4 * C_G * 81 * 256 * (2 * Real.pi) ^ 3 * (4 * Real.exp 1 * Real.sqrt Real.pi * 27) * 17
    have ha : Tendsto (fun L : ℝ => C22 * L ^ (-(7 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).const_mul C22
    filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp ha).2 1 zero_lt_one] with L hL1 hLt
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L ^ A0 * L ^ (2 * C_beta) * L ^ 3 * L ^ (-K1) = L ^ (-(7 : ℝ)) * L ^ (-E_t) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast L 3, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; rw [hK1]; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1)))) =
        (C22 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by
      calc _ = C22 * ((L ^ A0) ^ 4 * L ^ A0 * L ^ (2 * C_beta) * L ^ 3 * L ^ (-K1)) := by dsimp [C22]; ring
        _ = (C22 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by rw [hpow]; ring
    have hpos := Real.rpow_pos_of_pos hLpos (-E_t)
    nlinarith
  have h23 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1)) ≤
        L ^ (-E_t) / 4 := by
    let C23 : ℝ := 4 * C_G * 81 * 16 * (2 * Real.pi) * (4 * Real.exp 1 * Real.sqrt Real.pi * 27) * 17
    have ha : Tendsto (fun L : ℝ => C23 * L ^ (-(7 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).const_mul C23
    filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp ha).2 1 zero_lt_one] with L hL1 hLt
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L ^ A0 * L ^ (-K2) * L ^ (2 * C_beta) * L ^ 3 * L ^ K1 = L ^ (-(7 : ℝ)) * L ^ (-E_t) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast L 3, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; rw [hK2]; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1))) =
        (C23 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by
      calc _ = C23 * ((L ^ A0) ^ 4 * L ^ A0 * L ^ (-K2) * L ^ (2 * C_beta) * L ^ 3 * L ^ K1) := by dsimp [C23]; ring
        _ = (C23 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by rw [hpow]; ring
    have hpos := Real.rpow_pos_of_pos hLpos (-E_t)
    nlinarith
  have h24 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
        L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ)))) ≤
        L ^ (-E_t) / 4 := by
    let C24 : ℝ := 4 * C_G * 81 * 64 * (2 * Real.pi) * 2
    have ha := eventually_C_log_pow_le_exp_rpow C24 (8 * A0 + 2 * C_beta + 2 * K2 + E_t + 21) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), ha] with L hL1 hLa
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L * L ^ (2 * C_beta) * L ^ (2 * K2 + 4 * A0 + 20) =
        L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le, ← Real.rpow_add_one hLpos.ne',
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
        L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ))))) =
        C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) / Real.exp (L ^ (1 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, ← hpow]; dsimp [C24]; ring
    have hmul := mul_le_mul_of_nonneg_right hLa (Real.rpow_pos_of_pos hLpos (-E_t)).le
    have heq : C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + E_t + 21) * L ^ (-E_t) =
        C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) := by
      rw [mul_assoc, ← Real.rpow_add hLpos]; congr 2; ring
    rw [heq] at hmul
    have hdiv : C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) / Real.exp (L ^ (1 / 2 : ℝ)) ≤ L ^ (-E_t) :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    linarith
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24]
    with L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
set_option maxHeartbeats 2500000 in
theorem qfx_subexp
    (hGRH : q7f (1 / 2 : ℝ))
    {G2D : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℂ} {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hG_cont : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω : ℝ),
      Continuous (Function.uncurry (fun t u : ℝ => G2D q5e r_xh ω t u)))
    (hG_dec : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω t u : ℝ),
      ‖G2D q5e r_xh ω t u‖ ≤ C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)))
    (hG_sep : ∀ {r_xh ω Y X u1 u2 : ℝ}, 1 ≤ r_xh → 0 < Y → 0 < X →
      Y * X ≤ u1 → u1 ≤ 16 * (Y * X) → Y * X ≤ u2 → u2 ≤ 16 * (Y * X) →
      (q5e ((u1 - u2) / (Y * X / r_xh)) : ℂ) * q2h (-ω * ((u1 - u2) / (Y * X / r_xh))) =
        ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
          (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)))
    (h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh_rec : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ), 16 ≤ A → A ≤ B → B ≤ 2 * A → ∀ (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2))
    (k : ℕ) (hk : 1 ≤ k)
    {A0 C_beta C_0 : ℝ} (vu : 0 ≤ A0) (k0 : 0 ≤ C_beta) (hC0 : 0 ≤ C_0) (A : ℝ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x h M N : ℕ, ∀ J : Finset ℕ, ∀ β : ℕ → ℂ, ∀ j : ℤ, ∀ v0 : ℝ,
      x0 ≤ x → 1 ≤ h → (h : ℝ) ≤ Real.exp (2 * Real.log (x : ℝ) ^ ((1 : ℝ) / 3)) →
      1 ≤ M → 1 ≤ N → x ≤ 4 * (M * N) → M * N ≤ 2 * x →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (M : ℝ) →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) →
      J ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
      |v0| ≤ ((M * N : ℕ) : ℝ) ^ C_0 →
      (∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ C_beta) →
      (∀ n ∈ Finset.Ioc N (2 * N), β n ≠ 0 → n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p) →
      let α_pure : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
      ‖q71 x h k J M N α_pure β j A0‖ ≤
        ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log ((M * N : ℕ) : ℝ)) ^ (-A) := by
  let A_pos : ℝ := max A 1
  let E_t : ℝ := A_pos + 6 * A0 + 2
  let K1 : ℝ := E_t + 5 * A0 + 2 * C_beta + 10
  let K2 : ℝ := E_t + K1 + 5 * A0 + 2 * C_beta + 10
  let δ0 : ℝ := q0z (1 / 2 : ℝ) / 2
  have hδ0_pos : 0 < δ0 := by
    have hq0z : 0 < q0z (1 / 2 : ℝ) := by unfold q0z; norm_num
    dsimp [δ0]; linarith
  let eps : ℝ := min (1 / 100 : ℝ) (δ0 / (100 * (C_0 + 2)))
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps_le1 : eps ≤ 1 / 100 := min_le_left _ _
  have heps_le2 : eps ≤ δ0 / (100 * (C_0 + 2)) := min_le_right _ _
  obtain ⟨C_M, hCM_ge1, hqfp⟩ := qfp (Θ := 1 / 2) (eps := eps) le_rfl (by norm_num) hGRH heps_pos
  obtain ⟨x0_rec, _, hrec⟩ := q56 (Θ := 1 / 2) le_rfl (by norm_num) hGRH
  have hev_L := qfx_asymptotic_thresholds (C_G := C_G) (C_grh := C_grh) (C_M := C_M) (A0 := A0) (C_beta := C_beta) (C_0 := C_0) (A_pos := A_pos) (E_t := E_t) (K1 := K1) (K2 := K2) (δ0 := δ0) hCG_pos hC_grh hCM_ge1 vu k0 hC0 (le_max_right A 1) rfl rfl rfl hδ0_pos
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev_L
  let L_thr : ℝ := max L0 64
  let x0 : ℕ := max (max 16 x0_rec) (⌈Real.exp (2 * L_thr)⌉₊ + 1)
  refine ⟨x0, by dsimp [x0]; omega, ?_⟩
  intro x h M N J β j v0 hxx0 hh1 hh_subexp hM1 hN1 hx4MN hMN2x hMge hNge hJmem hv0 hβbd hβcop α_pure
  set X : ℕ := M * N
  set Y : ℝ := (2 : ℝ) ^ j
  set L : ℝ := Real.log (X : ℝ)
  have hx16 : 16 ≤ x := by dsimp [x0] at hxx0; omega
  have hx_rec : x0_rec ≤ x := by dsimp [x0] at hxx0; omega
  have hX1 : 1 ≤ X := Nat.mul_pos hM1 hN1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hLx_ge : 2 * L_thr ≤ Real.log (x : ℝ) := by
    have h1 : Real.exp (2 * L_thr) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [x0] at hxx0; omega : ⌈Real.exp (2 * L_thr)⌉₊ ≤ x))
    calc 2 * L_thr = Real.log (Real.exp (2 * L_thr)) := (Real.log_exp _).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hL_lo : Real.log (x : ℝ) / 2 ≤ L := by
    have h1 : (x : ℝ) / 4 ≤ (X : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hnat : x ≤ X * 4 := hx4MN.trans_eq (mul_comm 4 X)
      exact_mod_cast hnat
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hx_pos.ne' (by norm_num)] at h2
    have hlog4 : Real.log 4 ≤ Real.log (x : ℝ) / 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he1 := Real.add_one_le_exp (1 : ℝ)
        have hsq : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          nlinarith only [h2e]
        rw [← Real.exp_add] at hsq; norm_num at hsq; exact hsq
      have : Real.log 4 ≤ 2 := by rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) h4
      have : 64 ≤ L_thr := le_max_right L0 64
      linarith
    dsimp [L]; linarith
  have hL_hi : L ≤ 2 * Real.log (x : ℝ) := by
    have h1 : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hMN2x
    have h2 := Real.log_le_log hX_pos h1
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2
    have hlog2 : Real.log 2 ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ x))
    dsimp [L]; linarith
  have hLx_le_2L : Real.log (x : ℝ) ≤ 2 * L := by linarith
  have hL_ge_L0 : L0 ≤ L := by
    have : L_thr ≤ L := by linarith
    exact (le_max_left L0 64).trans this
  obtain ⟨hL64, hExp_big, hP_lo_ev, hP_hi_ev, hZ_exp_le, hZ_ge_log9,
    hh_le_X14, hqh_le_X12, hPmin16, hq46_tail_ev, hgrh_err_ev, hTbad_ev, hlog10_ev,
    hTfp1, hTfp2, hTfp3, hv0_ev, hQH_ev, hqfp1_ev, hqfp2_ev,
    hT1_ev, hT2_ev, hT3_ev, hT4_ev⟩ := hL0 L hL_ge_L0
  have hL_pos : 0 < L := by linarith
  have hLA0_ge1 : 1 ≤ L ^ A0 := Real.one_le_rpow (by linarith) vu
  by_cases hne_jv : ∃ a ∈ jx x h k J, jv j a ≠ 0
  swap
  · push Not at hne_jv
    have h0 : q71 x h k J M N α_pure β j A0 = 0 := by
      unfold q71; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      rw [hne_jv a ha]; simp
    rw [h0, norm_zero]; positivity
  have hJsub : J ⊆ Finset.range (q6j x) := (Finset.mem_powersetCard.mp hJmem).1
  have hJcard : J.card = 3 * k := (Finset.mem_powersetCard.mp hJmem).2
  have hq0i_sub : q0i J k ⊆ Finset.range (q6j x) := (q5m hJcard).trans hJsub
  have hq0i_card : (q0i J k).card = k := qb3 hJcard
  have hsort_len : ((q0i J k).sort (· ≤ ·)).length = k := by rw [Finset.length_sort, hq0i_card]
  rcases hsort : (q0i J k).sort (· ≤ ·) with _ | ⟨j0, rest⟩
  · rw [hsort] at hsort_len; simp at hsort_len; omega
  have hj0_mem : j0 ∈ q0i J k := by rw [← Finset.mem_sort (· ≤ ·), hsort]; exact List.mem_cons_self
  have hj0_lt : j0 < q6j x := Finset.mem_range.mp (hq0i_sub hj0_mem)
  have hh_le_exp2 : (h : ℝ) ≤ Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) := by
    refine hh_subexp.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hLx_ge, le_max_right L0 64]) hLx_le_2L (by norm_num)) (by norm_num)
  have hh_le_X14' : (h : ℝ) ≤ Real.exp (L / 4) := hh_le_exp2.trans hh_le_X14
  have hX_eq_exp : (X : ℝ) = Real.exp L := (Real.exp_log hX_pos).symm
  have hh_le_X : (h : ℝ) ≤ (X : ℝ) := by
    rw [hX_eq_exp]; exact hh_le_X14'.trans (Real.exp_le_exp.mpr (by linarith))
  have hr_ge1 : 1 ≤ (X : ℝ) / (h : ℝ) := (one_le_div hh_pos).mpr hh_le_X
  have hh_le_x2 : h ≤ x ^ 2 := by
    have h1 : (h : ℝ) ≤ (X : ℝ) := hh_le_X
    have h2 : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hMN2x
    have h3 : 2 * (x : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith only [show (16 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx16]
    exact_mod_cast (h1.trans (h2.trans h3))
  have hrec_all : ∀ j' ∈ q0i J k, (1 / 8 : ℝ) ≤ ∑ p ∈ q02 x h j', (1 / (p : ℝ)) :=
    fun j' hj' => (hrec x h hx_rec hh1 hh_le_x2 j' (Finset.mem_range.mp (hq0i_sub hj'))).1
  have hV_pos : 0 < q27 x h k J := by
    rw [← q99 (by omega : 1 ≤ x) (h := h) (k := k) J]
    unfold jx; rw [qco (by omega : 1 ≤ x) (Finset.sort_nodup _ _)]
    refine List.prod_pos fun r hr => ?_
    rw [List.mem_map] at hr; obtain ⟨j', hj', rfl⟩ := hr
    exact lt_of_lt_of_le (by norm_num) (hrec_all j' ((Finset.mem_sort (· ≤ ·)).mp hj'))
  have hLA0_le_exp : 32 * (L ^ A0) ^ 3 + 32 < Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by
    have h1 : (L ^ A0) ^ 3 = L ^ (3 * A0) := by
      rw [← Real.rpow_natCast (L ^ A0) 3, ← Real.rpow_mul hL_pos.le]; push_cast; congr 1; ring
    have h2 : L ^ (3 * A0) ≤ (2 * L) ^ (3 * A0) := Real.rpow_le_rpow hL_pos.le (by linarith) (by positivity)
    have h3 : Real.exp ((L / 2) ^ (1 / 10 : ℝ)) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
    rw [h1]; linarith
  have hp_gt_exp : ∀ j' p, p ∈ q02 x h j' → Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) < (p : ℝ) := by
    intro j' p hp
    have h1 : ⌊Real.exp (q12 x j')⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have h2 : Real.exp (q12 x j') < (⌊Real.exp (q12 x j')⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (⌊Real.exp (q12 x j')⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    have h4 : Real.log (x : ℝ) ^ (1 / 10 : ℝ) ≤ q12 x j' := by
      unfold q12; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    exact (Real.exp_le_exp.mpr h4).trans_lt (lt_of_lt_of_le h2 h3)
  have hY_gt : 8 * (L ^ A0) ^ 3 < Y := by
    obtain ⟨a, ha, hjva⟩ := hne_jv
    have h0v := q0v hjva
    have hprod : jx x h k J = ((q02 x h j0) ×ˢ (q15 x h rest)).image (fun p => p.1 * p.2) := by
      unfold jx; rw [hsort]; rfl
    rw [hprod, Finset.mem_image] at ha
    obtain ⟨⟨p0, b0⟩, hpb, rfl⟩ := ha
    rw [Finset.mem_product] at hpb
    have hnd := Finset.sort_nodup (q0i J k) (· ≤ ·)
    rw [hsort, List.nodup_cons] at hnd
    have hb1 : 1 ≤ b0 := (q1v (by omega) hnd.2 b0 hpb.2).1
    have hp_le : (p0 : ℝ) ≤ ((p0 * b0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right p0 hb1
    have hp_big := hp_gt_exp j0 p0 hpb.1
    dsimp [Y]; linarith [h0v.2.2]
  let P_lo : ℕ := ⌊Real.exp (q12 x j0)⌋₊
  let P_hi : ℕ := ⌊Real.exp (2 * q12 x j0)⌋₊
  have hPlo16 : 16 ≤ P_lo := Nat.le_floor (by
    have h4 : Real.log (x : ℝ) ^ (1 / 10 : ℝ) ≤ q12 x j0 := by
      unfold q12; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h16 : (16 : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by linarith [show (0 : ℝ) ≤ (L ^ A0) ^ 3 by positivity]
    exact h16.trans (Real.exp_le_exp.mpr h4))
  have hPhi16 : 16 ≤ P_hi := hPlo16.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [qoe (by omega : 1 ≤ x) j0])))
  let dyadP : Finset ℕ := (Finset.Icc (Nat.log 2 P_lo) (Nat.log 2 P_hi)).image (fun r => 2 ^ r)
  have hdyad_cov : ∀ p ∈ q02 x h j0, ∃ P ∈ dyadP, P ≤ p ∧ p < 2 * P := by
    intro p hp
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp0 : p ≠ 0 := (q1z hp).ne_zero
    refine ⟨2 ^ Nat.log 2 p, Finset.mem_image.mpr ⟨Nat.log 2 p, Finset.mem_Icc.mpr
      ⟨Nat.log_mono_right hI.1.le, Nat.log_mono_right hI.2⟩, rfl⟩, Nat.pow_log_le_self 2 hp0, ?_⟩
    simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  have hdyad_disj : ∀ P1 ∈ dyadP, ∀ P2 ∈ dyadP, P1 ≠ P2 →
      Disjoint ((q02 x h j0).filter (fun p => P1 ≤ p ∧ p < 2 * P1))
               ((q02 x h j0).filter (fun p => P2 ≤ p ∧ p < 2 * P2)) := by
    intro P1 hP1 P2 hP2 hne
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hP1
    obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp hP2
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne (show r1 ≠ r2 from fun h => hne (congrArg (2 ^ ·) h)) with hlt | hgt
    · have : 2 * 2 ^ r1 ≤ 2 ^ r2 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 * 2 ^ r2 ≤ 2 ^ r1 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hdyad_bounds : ∀ P ∈ dyadP, Real.exp (L ^ (1 / 12 : ℝ)) ≤ (P : ℝ) ∧ (P : ℝ) ≤ Real.exp (2 * L ^ (1 / 4 : ℝ)) := by
    intro P hP
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hP
    rw [Finset.mem_Icc] at hr
    constructor
    · have h1 : P_lo < 2 * 2 ^ r := by
        calc P_lo < 2 ^ (Nat.log 2 P_lo + 1) := Nat.lt_pow_succ_log_self (by norm_num) P_lo
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 * 2 ^ r := by rw [pow_succ']
      have h4 : Real.log (x : ℝ) ^ (1 / 10 : ℝ) ≤ q12 x j0 := by
        unfold q12; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have h2 : Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) / 2 ≤ (P_lo : ℝ) := by
        have hfl := Nat.lt_floor_add_one (Real.exp (q12 x j0))
        have h16 : (16 : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by
          linarith [show (0 : ℝ) ≤ (L ^ A0) ^ 3 by positivity]
        have hge := Real.exp_le_exp.mpr h4
        dsimp [P_lo]; linarith
      have h3 : L ^ (1 / 12 : ℝ) ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) - Real.log 4 := by
        have ha : L ^ (1 / 12 : ℝ) ≤ (2 * L) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow hL_pos.le (by linarith) (by norm_num)
        have hb : (L / 2) ^ (1 / 10 : ℝ) ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        linarith
      have h5 : (P_lo : ℝ) < 2 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast h1
      calc Real.exp (L ^ (1 / 12 : ℝ)) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ) - Real.log 4) := Real.exp_le_exp.mpr h3
        _ = Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) / 4 := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
        _ ≤ ((2 ^ r : ℕ) : ℝ) := by linarith
    · have h1 : 2 ^ r ≤ P_hi := (Nat.pow_le_pow_right (by norm_num) hr.2).trans (Nat.pow_log_le_self 2 (by omega))
      have h2 : (P_hi : ℝ) ≤ Real.exp (2 * q12 x j0) := Nat.floor_le (Real.exp_pos _).le
      have h3 : 2 * q12 x j0 ≤ Real.log (x : ℝ) ^ (1 / 5 : ℝ) := q57 hx16 hj0_lt
      have h4 : Real.log (x : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) :=
        (Real.rpow_le_rpow (by linarith) hLx_le_2L (by norm_num)).trans hP_hi_ev
      exact ((by exact_mod_cast h1 : ((2 ^ r : ℕ) : ℝ) ≤ (P_hi : ℝ)).trans h2).trans (Real.exp_le_exp.mpr (h3.trans h4))
  have hdyad_card : (dyadP.card : ℝ) ≤ 2 * L := by
    have h1 : dyadP.card ≤ Nat.log 2 P_hi + 1 := by
      calc dyadP.card ≤ (Finset.Icc (Nat.log 2 P_lo) (Nat.log 2 P_hi)).card := Finset.card_image_le
        _ ≤ Nat.log 2 P_hi + 1 := by rw [Nat.card_Icc]; omega
    have h2 : ((2 ^ Nat.log 2 P_hi : ℕ) : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 5 : ℝ)) := by
      have ha : ((2 ^ Nat.log 2 P_hi : ℕ) : ℝ) ≤ (P_hi : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : P_hi ≠ 0)
      exact ha.trans ((Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (q57 hx16 hj0_lt)))
    have h3 := Real.log_le_log (by positivity) h2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_exp] at h3
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
        rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
    have h4 : (Nat.log 2 P_hi : ℝ) ≤ 2 * (2 * L ^ (1 / 4 : ℝ)) := by
      have hLx_nn : 0 ≤ Real.log (x : ℝ) := by linarith only [hLx_ge, le_max_right L0 64]
      have h5 := (Real.rpow_le_rpow hLx_nn hLx_le_2L (by norm_num)).trans hP_hi_ev
      nlinarith only [h3, hlog2, h5, Nat.cast_nonneg (α := ℝ) (Nat.log 2 P_hi)]
    have h5 : L ^ (1 / 4 : ℝ) ≤ L / 4 := by
      have h6 : (4 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
        have h64 : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ (64 : ℝ) := by
          have ha : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ (4 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have h43 : (4 : ℝ) ^ (3 : ℝ) = 64 := by norm_num
          linarith only [ha, h43]
        calc (4 : ℝ) = ((4 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (64 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h64 (by norm_num)
          _ ≤ L ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hL64 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left h6 (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)).le
      rw [← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
      linarith only [hmul]
    have hcard_le : (dyadP.card : ℝ) ≤ (Nat.log 2 P_hi : ℝ) + 1 := by exact_mod_cast h1
    linarith only [hcard_le, h4, h5, hL64]
  let K_sep : ℝ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun ω a b m n r s =>
    (q5e ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y)) : ℂ) *
      q2h (-ω * (((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y))
  have hqcr := qcr (x := x) (h := h) (k := k) (M := M) (N := N) (J := J) (j := j) (A0 := A0) (v0 := v0) (β := β)
    hh1 hLA0_ge1 hY_gt hV_pos
  let A_set : Finset ℕ := (jx x h k J).filter (fun a => jv j a ≠ 0)
  have hq72_each : ∀ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∀ j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
      ∀ ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
      ‖q72 (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep‖ ≤
        (X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2) := by
    intro q hq j_arc _ ω hω
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_le : (q : ℝ) ≤ L ^ A0 :=
      (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (⌊L ^ A0⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have : NeZero q := ⟨by omega⟩
    have : NeZero h := ⟨by omega⟩
    have : NeZero (q * h) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    have hω_abs : |ω| ≤ 2 * L ^ A0 := abs_le.mpr ⟨by linarith only [hω.1], hω.2⟩
    have h1ω : 1 + |ω| ≤ 3 * L ^ A0 := by linarith only [hω_abs, hLA0_ge1]
    have hq72_filt : q72 (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep =
        q72 A_set M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep := by
      unfold q72; congr 1
      have hfilt_sum : ∀ f : ℕ → ℂ, (∀ a ∈ jx x h k J, jv j a = 0 → f a = 0) →
          ∑ a ∈ jx x h k J, f a = ∑ a ∈ A_set, f a := fun f hf =>
        (Finset.sum_filter_of_ne (p := fun a => jv j a ≠ 0) fun a ha hne => fun h0 => hne (hf a ha h0)).symm
      rw [hfilt_sum _ fun a _ h0 => Finset.sum_eq_zero fun _ _ => by simp [h0]]
      refine Finset.sum_congr rfl fun a _ => hfilt_sum _ fun b _ h0 => by simp [h0]
    rw [hq72_filt]
    have hqZ : q ≤ q1n x := by
      unfold q1n
      refine Nat.le_floor ?_
      have h1 : (q : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by
        have h3 : L ^ A0 ≤ (L ^ A0) ^ 3 := by
          calc L ^ A0 = L ^ A0 * 1 * 1 := by ring
            _ ≤ L ^ A0 * L ^ A0 * L ^ A0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLA0_ge1 (by positivity)) hLA0_ge1 zero_le_one (by positivity)
            _ = (L ^ A0) ^ 3 := by ring
        linarith
      exact h1.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    have hp_cop_qh : ∀ j' p, p ∈ q02 x h j' → p.Coprime (q * h) := by
      intro j' p hp
      have hqp : q < p := by
        have h3 : L ^ A0 ≤ (L ^ A0) ^ 3 := by
          calc L ^ A0 = L ^ A0 * 1 * 1 := by ring
            _ ≤ L ^ A0 * L ^ A0 * L ^ A0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLA0_ge1 (by positivity)) hLA0_ge1 zero_le_one (by positivity)
            _ = (L ^ A0) ^ 3 := by ring
        exact_mod_cast (show (q : ℝ) < (p : ℝ) by linarith [hp_gt_exp j' p hp])
      exact ((q1z hp).coprime_iff_not_dvd.mpr fun hdvd => Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hqp).mul_right (q5k hp)
    have hA_cop : ∀ a ∈ A_set, a.Coprime (q * h) := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).1
      have hsp := q1v (by omega : 1 ≤ x) (Finset.sort_nodup (q0i J k) (· ≤ ·)) a ha'
      refine Nat.coprime_of_dvd' fun p hp hpa hpqh => ?_
      obtain ⟨j', _, hp_mem⟩ := hsp.2.2.2.2 p hp hpa
      exact False.elim (hp.not_dvd_one ((hp_cop_qh j' p hp_mem) ▸ Nat.dvd_gcd (dvd_refl p) hpqh))
    have hA_rng : ∀ a ∈ A_set, Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y := by
      intro a ha
      have h0v := q0v (Finset.mem_filter.mp ha).2
      exact ⟨h0v.2.1.le, h0v.2.2.le⟩
    have hcm := q72_char_mellin_bound hCG_pos hG_cont hG_dec hG_sep
      hM1 hN1 hq1 hh1 hqZ hV_pos hY_pos (v0 := v0) (ω := ω) hr_ge1 (j_arc : ℤ) (fun a => (jv j a : ℂ)) β hA_cop hA_rng hβcop
    let r_xh : ℝ := (X : ℝ) / (h : ℝ)
    let B_t0 : ℝ := r_xh * L ^ K1
    let Δ : ℝ := L ^ (-K2)
    let B_ξ : ℝ := L ^ (K2 + 2 * A0 + 10)
    let T_bad : ℝ := 2 * B_ξ + 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ
    let E_fp : ℝ := Real.exp (-(L ^ (1 / 2 : ℝ)))
    have hBt0_ge_r : r_xh ≤ B_t0 := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by linarith) (by dsimp [K1, E_t, A_pos]; linarith [le_max_right A 1]))
    have hBt0_ge1 : 1 ≤ B_t0 := hr_ge1.trans hBt0_ge_r
    have hq34_eq : ∀ (ω' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
        q34 A_set (q27 x h k J) Y ω' (fun a => (jv j a : ℂ)) (q * h) χ' s =
        q34 (jx x h k J) (q27 x h k J) Y ω' (fun a => (jv j a : ℂ)) (q * h) χ' s := by
      intro ω' χ' s; unfold q34; congr 1
      exact Finset.sum_filter_of_ne (p := fun a => jv j a ≠ 0) fun a _ hne h0 => hne (by simp [h0])
    have hq34_bd : ∀ (ω' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
        ‖q34 A_set (q27 x h k J) Y ω' (fun a => (jv j a : ℂ)) (q * h) χ' s‖ ≤ 4 := by
      intro ω' χ' s; rw [hq34_eq]; exact qa5 (by omega) hV_pos hY_pos rfl χ' ω' s
    have hqh_le_exp : ((q * h : ℕ) : ℝ) ≤ Real.exp (L / 2) := by
      push_cast
      exact (mul_le_mul hq_le hh_le_exp2 hh_pos.le (by positivity)).trans hqh_le_X12
    have hTbad_le : T_bad ≤ L ^ (2 * K2 + 4 * A0 + 20) := by
      have h1 : 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ ≤
          32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) := by
        dsimp only [Δ]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hL_pos (-K2)).le
        refine mul_le_mul_of_nonneg_right ?_ hC_grh.le
        refine mul_le_mul ?_ hdyad_card (Nat.cast_nonneg _) (by positivity)
        have : 12020 * (1 + |ω|) ≤ 12020 * (3 * L ^ A0) := mul_le_mul_of_nonneg_left h1ω (by norm_num)
        linarith only [this]
      dsimp only [T_bad, B_ξ, Δ]; linarith only [h1, hTbad_ev]
    have hbad_loc : ∀ (ψ₁ : DirichletCharacter ℂ q) (χ : DirichletCharacter ℂ (q * h)) (t : ℝ),
        |t| ≤ B_t0 →
        Δ < ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
          (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t‖ →
        χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁ = 1 ∧ |t| ≤ T_bad := by
      intro ψ₁ χ t ht hbad
      rw [hq34_eq] at hbad
      refine q34_bad_implies_principal_and_small_t hC_grh hgrh_rec hx16 hk hJcard hV_pos hY_pos rfl
        hsort (hrec_all j0 hj0_mem) hPlo16 hdyad_cov hdyad_disj hPmin16 hdyad_bounds
        (by dsimp [Δ]; positivity) (by dsimp [B_ξ]; positivity) (by positivity : (0 : ℝ) ≤ 10 * L)
        ?_ ?_ ?_ (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) hbad
      · intro ξ hξ
        have hξabs : |ξ| ≤ B_ξ := abs_le.mpr hξ
        have htri : |t + ξ| ≤ B_t0 + B_ξ := (abs_add_le t ξ).trans (add_le_add ht hξabs)
        have hBt0_le : B_t0 ≤ Real.exp L * L ^ K1 := by
          dsimp only [B_t0, r_xh]
          have h1 : (X : ℝ) / (h : ℝ) ≤ Real.exp L := by
            rw [← hX_eq_exp]; exact div_le_self hX_pos.le (by exact_mod_cast hh1)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        rw [← Real.log_exp (10 * L)]
        refine Real.log_le_log (by positivity) ?_
        have hsum : 2 + |t + ξ| + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)) ≤
            2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)) := by
          dsimp [B_ξ] at htri; linarith only [htri, hBt0_le]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hqh_le_exp (by norm_num)) hsum (by positivity) (by positivity)).trans hlog10_ev
      · dsimp only [B_ξ, Δ]
        have h1 : (1 + |ω|) ^ 2 ≤ (3 * L ^ A0) ^ 2 := pow_le_pow_left₀ (by positivity) h1ω 2
        have h2 : 12000 * (2 * Real.pi) * (1 + |ω|) ^ 2 / L ^ (K2 + 2 * A0 + 10) ≤
            12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hdyad_card (by norm_num)) h2 (by positivity) (by positivity)).trans hq46_tail_ev
      · dsimp only [Δ]
        have h1 : 8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) ≤ 8 * (12020 * (3 * L ^ A0)) * (2 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1ω (by norm_num)) (by norm_num))
            hdyad_card (Nat.cast_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hgrh_err_ev
    have hq2w_bad : ∀ (ψ₁ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T_bad →
        ‖q2w M h (q1n x) v0 (q * h) (DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁)⁻¹ t‖ ≤ E_fp := by
      intro ψ₁ t ht
      let T_fp : ℕ := ⌊(M : ℝ) ^ (1 / 10 : ℝ)⌋₊
      have hM_ge_exp : Real.exp (L * δ0) ≤ (M : ℝ) := by
        calc Real.exp (L * δ0) = (Real.exp L) ^ δ0 := Real.exp_mul L δ0
          _ = (X : ℝ) ^ δ0 := by rw [← hX_eq_exp]
          _ ≤ (M : ℝ) := hMge
      have hM10_ge : Real.exp (L * δ0 / 10) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := by
        calc Real.exp (L * δ0 / 10) = (Real.exp (L * δ0)) ^ (1 / 10 : ℝ) := by
              rw [← Real.exp_mul]; congr 1; ring
          _ ≤ (M : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hM_ge_exp (by norm_num)
      have hTfp_ge1 : 1 ≤ T_fp := Nat.le_floor (by linarith)
      have hTfp_leM : T_fp ≤ M := Nat.floor_le_of_le (by
        calc (M : ℝ) ^ (1 / 10 : ℝ) ≤ (M : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by norm_num)
          _ = (M : ℝ) := Real.rpow_one _)
      have hZ_ge8 : 8 ≤ q1n x := Nat.le_floor (by
        have h9 : (9 : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (3 / 10 : ℝ)) := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 9)]
          exact Real.exp_le_exp.mpr (hZ_ge_log9.trans (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)))
        linarith)
      have hfp := hqfp (q * h) h M (q1n x) T_fp hM1 hZ_ge8 hTfp_ge1 hTfp_leM
        (DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁)⁻¹ (t + v0)
      unfold q2w
      refine hfp.trans ?_
      have hfp_t1 : 2 * C_M * (((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)) ^ eps * (T_fp : ℝ) *
          ((2 * M : ℕ) : ℝ) ^ (q0a (1 / 2 : ℝ) + eps) / (M : ℝ) ≤ E_fp / 2 := by
        have htv0 : 2 + |t + v0| ≤ Real.exp ((C_0 + 1) * L) := by
          have htri : |t + v0| ≤ T_bad + (X : ℝ) ^ C_0 := (abs_add_le t v0).trans (add_le_add ht hv0)
          have hXC0 : (X : ℝ) ^ C_0 = Real.exp (C_0 * L) := by rw [hX_eq_exp, ← Real.exp_mul]; congr 1; ring
          rw [hXC0] at htri; linarith
        have hbase : ((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|) ≤ Real.exp ((C_0 + 2) * L) := by
          calc ((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)
              ≤ (Real.exp (L / 2) * Real.exp (L / 4)) * Real.exp ((C_0 + 1) * L) := by gcongr
            _ ≤ Real.exp L * Real.exp ((C_0 + 1) * L) := mul_le_mul_of_nonneg_right hQH_ev (Real.exp_pos _).le
            _ = Real.exp ((C_0 + 2) * L) := by rw [← Real.exp_add]; congr 1; ring
        have hpow_eps : (((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)) ^ eps ≤ Real.exp ((δ0 / 100) * L) := by
          calc _ ≤ (Real.exp ((C_0 + 2) * L)) ^ eps := Real.rpow_le_rpow (by positivity) hbase heps_pos.le
            _ = Real.exp (((C_0 + 2) * L) * eps) := (Real.exp_mul _ _).symm
            _ ≤ Real.exp ((δ0 / 100) * L) := Real.exp_le_exp.mpr (by
                have h1 : (C_0 + 2) * eps ≤ δ0 / 100 := by
                  calc (C_0 + 2) * eps ≤ (C_0 + 2) * (δ0 / (100 * (C_0 + 2))) :=
                        mul_le_mul_of_nonneg_left heps_le2 (by linarith)
                    _ = δ0 / 100 := by field_simp [(by linarith : (0 : ℝ) < C_0 + 2).ne']
                nlinarith only [h1, hL_pos])
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        have hTfp_le : (T_fp : ℝ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
        have h2M_pow : ((2 * M : ℕ) : ℝ) ^ (q0a (1 / 2 : ℝ) + eps) ≤ 2 * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) := by
          have hq0a : q0a (1 / 2 : ℝ) = 3 / 4 := by unfold q0a; norm_num
          rw [hq0a]; push_cast
          calc (2 * (M : ℝ)) ^ (3 / 4 + eps) ≤ (2 * (M : ℝ)) ^ (3 / 4 + 1 / 100 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * M)) (by linarith)
            _ = (2 : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) :=
                Real.mul_rpow (by norm_num) hM_pos.le
            _ ≤ 2 * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) := by
                have h2le : (2 : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                rw [Real.rpow_one] at h2le
                exact mul_le_mul_of_nonneg_right h2le (by positivity)
        have hM_neg : (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) / (M : ℝ) ≤ Real.exp (-(14 / 100 * δ0) * L) := by
          have h1 : (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(14 / 100 : ℝ)) := by
            rw [← Real.rpow_add hM_pos, ← Real.rpow_sub_one hM_pos.ne']; norm_num
          rw [h1]
          calc (M : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (Real.exp (L * δ0)) ^ (-(14 / 100 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hM_ge_exp (by norm_num)
            _ = Real.exp (-(14 / 100 * δ0) * L) := by rw [← Real.exp_mul]; congr 1; ring
        calc 2 * C_M * (((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)) ^ eps * (T_fp : ℝ) *
              ((2 * M : ℕ) : ℝ) ^ (q0a (1 / 2 : ℝ) + eps) / (M : ℝ)
            ≤ 2 * C_M * Real.exp ((δ0 / 100) * L) * (M : ℝ) ^ (1 / 10 : ℝ) *
              (2 * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ)) / (M : ℝ) := by gcongr
          _ = 2 * C_M * 2 * (Real.exp ((δ0 / 100) * L) *
              ((M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) / (M : ℝ))) := by ring
          _ ≤ 2 * C_M * 2 * (Real.exp ((δ0 / 100) * L) * Real.exp (-(14 / 100 * δ0) * L)) := by gcongr
          _ = 2 * C_M * 2 * Real.exp (-(13 / 100 * δ0) * L) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ 2 * C_M * 2 * Real.exp (-(δ0 / 20) * L) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hδ0_pos, hL_pos])) (by positivity)
          _ ≤ E_fp / 2 := hqfp1_ev
      have hfp_t2 : 192 * Real.exp 6 * ((q1n x : ℝ) ^ 6) * (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ))) ≤ E_fp / 2 := by
        have hZ_le : (q1n x : ℝ) ≤ Real.exp (L ^ (1 / 3 : ℝ)) := by
          have h1 : (q1n x : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (3 / 10 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
          have h2 : Real.log (x : ℝ) ^ (3 / 10 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
            (Real.rpow_le_rpow (by linarith only [hLx_ge, le_max_right L0 64]) hLx_le_2L (by norm_num)).trans hZ_exp_le
          exact h1.trans (Real.exp_le_exp.mpr h2)
        have hZ_pos : (0 : ℝ) < (q1n x : ℝ) := by exact_mod_cast (by omega : 0 < q1n x)
        have hlogZ_pos : 0 < Real.log (q1n x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q1n x))
        have hlogZ_le : Real.log (q1n x : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
          rw [← Real.log_exp (L ^ (1 / 3 : ℝ))]; exact Real.log_le_log hZ_pos hZ_le
        have hTfp_ge : Real.exp (L * δ0 / 12) ≤ (T_fp : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((M : ℝ) ^ (1 / 10 : ℝ))
          dsimp [T_fp]; linarith only [hfl, hM10_ge, hTfp3]
        have hTfp_pow : (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ))) ≤ Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by
          calc (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ)))
              ≤ (Real.exp (L * δ0 / 12)) ^ (-(1 / Real.log (q1n x : ℝ))) :=
                Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hTfp_ge (by rw [neg_nonpos]; positivity)
            _ = Real.exp (-(L * δ0 / 12 / Real.log (q1n x : ℝ))) := by rw [← Real.exp_mul]; congr 1; ring
            _ ≤ Real.exp (-(L * δ0 / 12 / L ^ (1 / 3 : ℝ))) := by
                refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hlogZ_pos hlogZ_le))
            _ = Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by
                congr 1
                have hL23 : L / L ^ (1 / 3 : ℝ) = L ^ (2 / 3 : ℝ) := by
                  rw [div_eq_iff (Real.rpow_pos_of_pos hL_pos _).ne', ← Real.rpow_add hL_pos,
                    show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
                calc -(L * δ0 / 12 / L ^ (1 / 3 : ℝ)) = -(δ0 / 12) * (L / L ^ (1 / 3 : ℝ)) := by ring
                  _ = -(δ0 / 12) * L ^ (2 / 3 : ℝ) := by rw [hL23]
        have hZ6 : (q1n x : ℝ) ^ 6 ≤ Real.exp (6 * L ^ (1 / 3 : ℝ)) := by
          calc (q1n x : ℝ) ^ 6 ≤ (Real.exp (L ^ (1 / 3 : ℝ))) ^ 6 := pow_le_pow_left₀ hZ_pos.le hZ_le 6
            _ = Real.exp (6 * L ^ (1 / 3 : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        calc 192 * Real.exp 6 * (q1n x : ℝ) ^ 6 * (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ)))
            ≤ 192 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by gcongr
          _ ≤ E_fp / 2 := hqfp2_ev
      linarith only [hfp_t1, hfp_t2]
    have htriple : ∀ ξ ψ₁ ψ₂ : DirichletCharacter ℂ q,
        ((q : ℝ) / ((q * h).totient : ℝ)) *
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                  (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                  ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                    DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ ≤
          (X : ℝ)⁻¹ * L ^ (-E_t) := by
      intro ξ ψ₁ ψ₂
      have hBbeta1 : 1 ≤ L ^ C_beta := Real.one_le_rpow (by linarith) k0
      have hTbad_nn : 0 ≤ T_bad := add_nonneg
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hL_pos.le _))
        (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (by norm_num) (by linarith only [abs_nonneg ω])))
          (Nat.cast_nonneg _)) hC_grh.le) (Real.rpow_nonneg hL_pos.le _))
      have hst := single_triple_ut_bound hCG_pos hG_cont hG_dec h_hls
        hM1 hN1 hq1 hh1 hV_pos hY_pos hBbeta1 (Real.rpow_pos_of_pos hL_pos (-K2)) hBt0_ge1 hTbad_nn
        (Real.exp_pos _).le hr_ge1 hBt0_ge_r (fun a => (jv j a : ℂ)) β hA_rng hβbd hq34_bd
        ξ ψ₁ ψ₂ (hbad_loc ψ₁) (hq2w_bad ψ₁)
      refine hst.trans ?_
      have h1_log_nn : 0 ≤ 1 + Real.log (4 * (X : ℝ)) := by
        have h4X1 : (1 : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (show 1 ≤ 4 * X by omega)
        linarith only [Real.log_nonneg h4X1]
      have h1_log : 1 + Real.log (4 * (X : ℝ)) ≤ 3 * L := by
        rw [Real.log_mul (by norm_num) hX_pos.ne']
        have hlog4 : Real.log 4 ≤ L := by
          have : (4 : ℝ) ≤ (X : ℝ) := by rw [hX_eq_exp]; linarith [Real.add_one_le_exp L]
          exact Real.log_le_log (by norm_num) this
        dsimp [L]; linarith
      have hCls_le : 4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 ≤
          4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3 := by
        have hsq : (L ^ C_beta) ^ 2 = L ^ (2 * C_beta) := by
          rw [← Real.rpow_natCast (L ^ C_beta) 2, ← Real.rpow_mul hL_pos.le]; push_cast; congr 1; ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1_log_nn h1_log 3) (by positivity)
      have hrBt0 : r_xh / B_t0 = L ^ (-K1) := by
        dsimp only [B_t0]
        rw [Real.rpow_neg hL_pos.le]; field_simp [(by linarith : (0 : ℝ) < r_xh).ne', (Real.rpow_pos_of_pos hL_pos K1).ne']
      have hBt0r : B_t0 / r_xh = L ^ K1 := by
        dsimp only [B_t0]; field_simp [(by linarith : (0 : ℝ) < r_xh).ne']
      have hLK1_ge1 : 1 ≤ L ^ K1 := Real.one_le_rpow (by linarith) (by dsimp [K1, E_t, A_pos]; linarith [le_max_right A 1])
      have hLnegK1_le1 : L ^ (-K1) ≤ 1 := by
        rw [Real.rpow_neg hL_pos.le]; exact inv_le_one_of_one_le₀ hLK1_ge1
      have hqh_tot : ((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ) ≤ 2 * L := by
        have hphi_pos : (0 : ℝ) < ((q * h).totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq1 hh1)
        rw [div_le_iff₀ hphi_pos, mul_comm (2 * L)]
        refine (qc3 (Nat.mul_pos hq1 hh1)).trans (mul_le_mul_of_nonneg_left ?_ hphi_pos.le)
        have h2pow : (2 : ℝ) ^ (q * h).primeFactors.card ≤ ((q * h : ℕ) : ℝ) := by
          have hnat : 2 ^ (q * h).primeFactors.card ≤ q * h := by
            calc 2 ^ (q * h).primeFactors.card = ∏ _p ∈ (q * h).primeFactors, 2 := by rw [Finset.prod_const]
              _ ≤ ∏ p ∈ (q * h).primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
              _ ≤ q * h := Nat.le_of_dvd (Nat.mul_pos hq1 hh1) (Nat.prod_primeFactors_dvd (q * h))
          exact_mod_cast hnat
        have hlg := Real.log_le_log (by positivity) (h2pow.trans hqh_le_exp)
        rw [Real.log_pow, Real.log_exp] at hlg
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
            rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
        nlinarith only [hlg, hlog2, hL64, Nat.cast_nonneg (α := ℝ) (q * h).primeFactors.card]
      have hBsq : (L ^ C_beta) ^ 2 = L ^ (2 * C_beta) := by
        rw [← Real.rpow_natCast (L ^ C_beta) 2, ← Real.rpow_mul hL_pos.le]; push_cast; congr 1; ring
      have hterm1 : C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) * (L ^ C_beta) ^ 2 / (X : ℝ) ^ 2) ≤
          (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [hBsq, show (X : ℝ) ^ 2 = (X : ℝ) * (X : ℝ) by ring, ← div_div, div_eq_mul_inv _ (X : ℝ),
          mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        rw [hX_eq_exp]
        calc C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) * L ^ (2 * C_beta) / Real.exp L)
            = C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) * L ^ (2 * C_beta)) / Real.exp L := by ring
          _ ≤ C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta)) / Real.exp L := by gcongr
          _ ≤ L ^ (-E_t) / 4 := hT1_ev
      have hterm2 : C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) *
          (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
          ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) ≤ (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [div_eq_mul_inv _ (X : ℝ), mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        have h17 : r_xh / B_t0 + 16 * (r_xh / B_t0) ^ 2 ≤ 17 * L ^ (-K1) := by
          rw [hrBt0]; nlinarith only [hLnegK1_le1, Real.rpow_pos_of_pos hL_pos (-K1)]
        have hCls_nn : 0 ≤ 4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 :=
          mul_nonneg (by positivity) (pow_nonneg h1_log_nn 3)
        calc C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) *
              (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
              (r_xh / B_t0 + 16 * (r_xh / B_t0) ^ 2))
            ≤ C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
              (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1))) := by gcongr
          _ ≤ L ^ (-E_t) / 4 := hT2_ev
      have hterm3 : C_G * (1 + |ω|) ^ 4 * (16 * (2 * Real.pi) * (q : ℝ) * Δ *
          (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
          (B_t0 / r_xh + 16) / (X : ℝ)) ≤ (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [div_eq_mul_inv _ (X : ℝ), mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        have h17 : B_t0 / r_xh + 16 ≤ 17 * L ^ K1 := by rw [hBt0r]; linarith
        have hCls_nn : 0 ≤ 4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 :=
          mul_nonneg (by positivity) (pow_nonneg h1_log_nn 3)
        calc C_G * (1 + |ω|) ^ 4 * (16 * (2 * Real.pi) * (q : ℝ) * Δ *
              (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
              (B_t0 / r_xh + 16))
            ≤ C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
              (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1)) := by
              dsimp only [Δ]; gcongr
          _ ≤ L ^ (-E_t) / 4 := hT3_ev
      have hterm4 : C_G * (1 + |ω|) ^ 4 * (64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) *
          (L ^ C_beta) ^ 2 * T_bad * E_fp / (X : ℝ)) ≤ (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [hBsq, div_eq_mul_inv _ (X : ℝ), mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        have hpart1 : C_G * (1 + |ω|) ^ 4 ≤ C_G * (3 * L ^ A0) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [abs_nonneg ω]) h1ω 4) hCG_pos.le
        have hpart2 : 64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) * L ^ (2 * C_beta) * T_bad ≤
            64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) * L ^ (2 * K2 + 4 * A0 + 20) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqh_tot (by positivity))
              (Real.rpow_nonneg hL_pos.le _))
            hTbad_le hTbad_nn (by positivity)
        have hpart : C_G * (1 + |ω|) ^ 4 * (64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) *
              L ^ (2 * C_beta) * T_bad * E_fp) ≤
            C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
              L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ)))) :=
          mul_le_mul hpart1 (mul_le_mul_of_nonneg_right hpart2 (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (Real.rpow_nonneg hL_pos.le _)) hTbad_nn) (Real.exp_pos _).le)
            (by positivity)
        exact hpart.trans hT4_ev
      have hsum4 : C_G * (1 + |ω|) ^ 4 * (
          256 * (2 * Real.pi) ^ 3 * (q : ℝ) * (L ^ C_beta) ^ 2 / (X : ℝ) ^ 2 +
          256 * (2 * Real.pi) ^ 3 * (q : ℝ) * (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
            ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) +
          16 * (2 * Real.pi) * (q : ℝ) * Δ * (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
            (B_t0 / r_xh + 16) / (X : ℝ) +
          64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) * (L ^ C_beta) ^ 2 * T_bad * E_fp / (X : ℝ)) ≤
          (X : ℝ)⁻¹ * L ^ (-E_t) := by linarith only [hterm1, hterm2, hterm3, hterm4]
      exact hsum4
    have hcard_q : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ L ^ A0 := by
      rw [card_dirichlet_eq_totient]
      exact (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ (q : ℝ)).trans hq_le
    refine hcm.trans ?_
    have hsum_triples : (∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
        ((q : ℝ) / ((q * h).totient : ℝ)) *
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                  (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                  ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                    DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖) ≤
        (L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)) := by
      calc _ ≤ ∑ _ξ : DirichletCharacter ℂ q, ∑ _ψ₁ : DirichletCharacter ℂ q, ∑ _ψ₂ : DirichletCharacter ℂ q,
              ((X : ℝ)⁻¹ * L ^ (-E_t)) :=
            Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ψ₁ _ => Finset.sum_le_sum fun ψ₂ _ => htriple ξ ψ₁ ψ₂
        _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_q 3) (by positivity)
    have hpull : ((X : ℝ) * Y) ^ 2 * ((q : ℝ) / ((q * h).totient : ℝ)) *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                  (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                  ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                    DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ =
        ((X : ℝ) * Y) ^ 2 *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ((q : ℝ) / ((q * h).totient : ℝ)) *
            ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
              ∑ χ : DirichletCharacter ℂ (q * h),
                ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                    (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                  q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
                ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                    ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                      DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                  q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                  q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ := by
      simp_rw [← Finset.mul_sum]; ring
    rw [hpull]
    calc ((X : ℝ) * Y) ^ 2 * _ ≤ ((X : ℝ) * Y) ^ 2 * ((L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t))) :=
          mul_le_mul_of_nonneg_left hsum_triples (sq_nonneg _)
      _ = (X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2) := by
          have hpow3 : (L ^ A0) ^ 3 * L ^ (-E_t) = L ^ (-A_pos - 3 * A0 - 2) := by
            rw [← Real.rpow_natCast (L ^ A0) 3, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
            push_cast; congr 1; dsimp [E_t]; ring
          calc ((X : ℝ) * Y) ^ 2 * ((L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)))
              = (((X : ℝ) * Y) ^ 2 * (X : ℝ)⁻¹) * ((L ^ A0) ^ 3 * L ^ (-E_t)) := by ring
            _ = (X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2) := by
                rw [hpow3]; field_simp [hX_pos.ne']
  rw [hqcr, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY_pos.le]
  have hsum_bd : ‖∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∑ j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
          q72 (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep‖ ≤
      (L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∑ j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
            ‖∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
              q72 (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∑ _j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
            ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j_arc hj_arc => ?_
          have hvol : volume.real (Set.Icc (-2 * L ^ A0) (2 * L ^ A0)) = 4 * L ^ A0 := by
            rw [Real.volume_real_Icc_of_le (by linarith)]; ring
          calc ‖∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), _‖
              ≤ ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)) * volume.real (Set.Icc (-2 * L ^ A0) (2 * L ^ A0)) :=
                norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
                  (fun ω hω => hq72_each q hq j_arc hj_arc ω hω)
            _ = (4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)) := by rw [hvol]; ring
      _ ≤ ∑ _q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, (L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.range q).filter (fun j_arc => j_arc.Coprime q)).card : ℝ) ≤ L ^ A0 := by
            have h1 : ((Finset.range q).filter (fun j_arc => j_arc.Coprime q)).card ≤ q :=
              (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
            have h2 : (q : ℝ) ≤ L ^ A0 :=
              (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (⌊L ^ A0⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
            exact (by exact_mod_cast h1 : (((Finset.range q).filter _).card : ℝ) ≤ (q : ℝ)).trans h2
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : ((⌊L ^ A0⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ L ^ A0 := by
            simp only [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
          have hnn : 0 ≤ L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by positivity
          calc ((⌊L ^ A0⌋₊ + 1 - 1 : ℕ) : ℝ) * (L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))))
              ≤ L ^ A0 * (L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)))) :=
                mul_le_mul_of_nonneg_right hcard hnn
            _ = (L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by ring
  calc Y⁻¹ * ‖∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, _‖
      ≤ Y⁻¹ * ((L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)))) :=
        mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hY_pos.le)
    _ = (X : ℝ) * Y * (4 * L ^ (-(2 : ℝ)) * L ^ (-A_pos)) := by
        have hpow : (L ^ A0) ^ 2 * L ^ A0 * L ^ (-A_pos - 3 * A0 - 2) = L ^ (-(2 : ℝ)) * L ^ (-A_pos) := by
          rw [← Real.rpow_natCast (L ^ A0) 2, ← Real.rpow_mul hL_pos.le,
            ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
          push_cast; congr 1; ring
        calc Y⁻¹ * ((L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))))
            = (X : ℝ) * (Y⁻¹ * Y ^ 2) * (4 * ((L ^ A0) ^ 2 * L ^ A0 * L ^ (-A_pos - 3 * A0 - 2))) := by ring
          _ = (X : ℝ) * Y * (4 * L ^ (-(2 : ℝ)) * L ^ (-A_pos)) := by
              rw [hpow]; field_simp [hY_pos.ne']
    _ ≤ (X : ℝ) * Y * L ^ (-A) := by
        have h4L2 : 4 * L ^ (-(2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hL_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hL_pos)]
          nlinarith only [hL64]
        have hA_le : L ^ (-A_pos) ≤ L ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left A 1))
        have hprod : 4 * L ^ (-(2 : ℝ)) * L ^ (-A_pos) ≤ L ^ (-A) :=
          (mul_le_of_le_one_left (Real.rpow_pos_of_pos hL_pos _).le h4L2).trans hA_le
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
end GoldbachSubexpMajor


namespace GoldbachSubexpMajor
open Complex MeasureTheory Filter Topology Finset BigOperators ArithmeticFunction
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
open scoped Classical
noncomputable section
theorem qfx_subexp_inst (k : ℕ) (hk : 1 ≤ k)
    {A0 C_beta C_0 : ℝ} (vu : 0 ≤ A0) (k0 : 0 ≤ C_beta) (hC0 : 0 ≤ C_0) (A : ℝ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x h M N : ℕ, ∀ J : Finset ℕ, ∀ β : ℕ → ℂ, ∀ j : ℤ, ∀ v0 : ℝ,
      x0 ≤ x → 1 ≤ h → (h : ℝ) ≤ Real.exp (2 * Real.log (x : ℝ) ^ ((1 : ℝ) / 3)) →
      1 ≤ M → 1 ≤ N → x ≤ 4 * (M * N) → M * N ≤ 2 * x →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (M : ℝ) →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) →
      J ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
      |v0| ≤ ((M * N : ℕ) : ℝ) ^ C_0 →
      (∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ C_beta) →
      (∀ n ∈ Finset.Ioc N (2 * N), β n ≠ 0 → n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p) →
      let α_pure : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
      ‖q71 x h k J M N α_pure β j A0‖ ≤
        ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log ((M * N : ℕ) : ℝ)) ^ (-A) := by
  obtain ⟨C_G, hCG_pos, hG_dec⟩ := GoldbachSubexp.G2D_hat_decay (qod ⊤) (fun x hx => q8j hx)
  obtain ⟨C_grh, hC_grh, hgrh_rec⟩ := GoldbachSubexp.grh_twisted_prime_reciprocal_sum
  have hG_cont : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω : ℝ),
      Continuous (Function.uncurry (fun t u : ℝ => GoldbachSubexp.G2D_hat q5e r_xh ω t u)) := by
    intro r_xh hr ω
    have hH := GoldbachSubexp.H2D_hat_continuous (qod ⊤) (fun x hx => q8j hx) hr ω
    have hlin : Continuous (fun p : ℝ × ℝ => (p.1 / (2 * Real.pi * r_xh), p.2 / (2 * Real.pi))) :=
      (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
    have heq : Function.uncurry (fun t u : ℝ => GoldbachSubexp.G2D_hat q5e r_xh ω t u) =
        fun p : ℝ × ℝ => (((2 * Real.pi) ^ 2 * r_xh : ℝ) : ℂ)⁻¹ *
          Function.uncurry (fun ξ η : ℝ => GoldbachSubexp.H2D_hat q5e r_xh ω ξ η)
            (p.1 / (2 * Real.pi * r_xh), p.2 / (2 * Real.pi)) := by
      funext ⟨t, u⟩; rfl
    rw [heq]
    exact continuous_const.mul (hH.comp hlin)
  have hG_sep : ∀ {r_xh ω Y X u1 u2 : ℝ}, 1 ≤ r_xh → 0 < Y → 0 < X →
      Y * X ≤ u1 → u1 ≤ 16 * (Y * X) → Y * X ≤ u2 → u2 ≤ 16 * (Y * X) →
      (q5e ((u1 - u2) / (Y * X / r_xh)) : ℂ) * q2h (-ω * ((u1 - u2) / (Y * X / r_xh))) =
        ∫ u : ℝ, ∫ t : ℝ, GoldbachSubexp.G2D_hat q5e r_xh ω t u *
          (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) :=
    fun hr hY hX h1l h1u h2l h2u =>
      GoldbachSubexp.G2D_hat_separation (qod ⊤) (fun x hx => q8j hx) hr hY hX h1l h1u h2l h2u
  have h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2 :=
    fun Q _ X hX T hT c => GoldbachSubexp.hybrid_large_sieve_dirichlet Q X hX T (by linarith) c
  have hgrh_rec' : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ), 16 ≤ A → A ≤ B → B ≤ 2 * A → ∀ (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2) := by
    intro Q _ χ A B hA hAB hB u
    convert hgrh_rec Q χ A B hA hAB hB u
  exact qfx_subexp GoldbachSubexp.grh_half hCG_pos hG_cont hG_dec hG_sep h_hls hC_grh hgrh_rec' k hk vu k0 hC0 A
end
end GoldbachSubexpMajor

section SubexpMod8
open AddChar renaming map_add_eq_mul->t3,sum_eq_zero_of_ne_one->o5
open ArithmeticFunction renaming moebius->wq,abs_moebius_le_one->yh,vonMangoldt_nonneg->yj,vonMangoldt_le_log->n4,moebius_eq_zero_of_not_squarefree->xs,vonMangoldt_eq_zero_iff->e6,moebius_mul_coe_zeta->ej,coe_mul_zeta_apply->et,vonMangoldt_sum->i4
open Classical renaming choose_spec->wp,choose->y8
open Complex renaming norm_real->ve,exp->wo,cpow_def_of_ne_zero->zs,norm_natCast_cpow_of_pos->yg,ofReal_natCast->yt,continuous_ofReal->g7,ofReal_one->gl,norm_natCast->bh,continuous_exp->bu,norm_cpow_eq_rpow_re_of_pos->c7,ofReal_ne_zero->cc,ofReal_pow->dr,ofReal_mul->dz,ofReal_zero->fm,ofReal_re->fv,exp_add->kb,norm_conj->kc,ofReal_log->kg,normSq_eq_norm_sq->kt,ofReal_sum->ml,mul_cpow_ofReal_nonneg->n5,cpow_add->nl,abs_re_le_norm->ns,abs_im_le_norm->nu,exp_int_mul_two_pi_mul_I->nv,ofReal_exp->pk,norm_exp_ofReal_mul_I->pt,norm_ofNat->t4,norm_intCast->tn,re_le_norm->uh
open Complex renaming ofReal_im->um,ofReal_div->xz,ofReal_neg->a5,re_sum->a6,norm_le_of_forall_mem_frontier_norm_le->ap,exp_conj->av,ofReal_inv->i5,ofReal_sub->i6,exp_zero->o1,norm_I->ok,ofReal_intCast->j9
open DirichletCharacter renaming changeLevel->qj,changeLevel_eq_cast_of_dvd->ft,card_eq_totient_of_hasEnoughRootsOfUnity->pc,sum_char_inv_mul_char_eq->e5,changeLevel_one->i7
open ENNReal renaming ofReal->y5,ofReal_natCast->r9,ofReal_mul->rh,ofReal_le_ofReal->ub,ofReal_ne_top->x5,ofReal_add->i8,sum_ne_top->i9,ofReal_sum_of_nonneg->o9
open Equiv renaming Perm->ws,swap->lr,swap_apply_of_ne_of_ne->nk,sum_comp->sl,prod_comp->ue
open Equiv.Perm renaming mem_support->lz,support_eq_empty_iff->x3
open Filter renaming atTop->u4,Tendsto->a7
open Filter.Eventually renaming of_forall->qn
open Filter.Tendsto renaming const_mul_atTop->sm
open Fin renaming last->v5,ext->y7,prod_univ_castSucc->kx,succ->mf,prod_univ_succ->ri,castSucc_ne_last->xf,prod_univ_succAbove->aw,cons_zero->ey
open Finset renaming mem_filter->q4,sum_congr->q6,Ioc->q8,Icc->q9,univ->qa,sum_le_sum->qc,mul_sum->qd,mem_univ->qe,mem_powersetCard->qh,range->qi,mem_Icc->qk,sum_comm->qo,mem_Ioc->qr,mem_insert_of_mem->qv,sum_nonneg->qw,sum_eq_zero->qx,sum_const->qz,mem_product->v9,sum_mul->vj,mem_image->vl,mem_insert_self->vo,prod_pos->vp,dvd_prod_of_mem->vr,mem_range->vv,prod_congr->vx,mem_biUnion->w6,sum_filter->wb,card_univ->wj,card_le_card->wk,disjoint_left->wr
open Finset renaming sum_le_sum_of_subset_of_nonneg->wu,mem_insert->wz,induction_on->z5,sum_add_distrib->zc,mem_sdiff->zg,prod_mul_distrib->zi,mem_singleton->zl,prod_insert->zm,filter_subset->zp,prod_const->zr,prod_nonneg->zt,abs_sum_le_sum_abs->zv,mem_coe->zx,card_le_card_of_injOn->zy,sum_product->y4,sum_sub_distrib->ym,sum_eq_single->yo,not_nonempty_iff_eq_empty->yu,sum_insert->yv,mem_of_mem_erase->yy,mem_union_right->g3,mem_singleton_self->g9,single_le_sum->gn,mem_erase->gq,mem_union_left->b7,sum_image->ba,sum_subset->bj,prod_inv_distrib->bk,mem_union->bp,card_union_le->br
open Finset renaming eq_empty_iff_forall_notMem->bs,sum_coe_sort->bv,sum_filter_add_sum_filter_not->bw,Ico->bz,prod_eq_zero->ca,card_filter->cd,mem_image_of_mem->ch,prod_le_prod'->co,sum_const_zero->cp,card_empty->cr,sum_bij->cu,card_bij->cz,mem_sigma->d8,sum_mul_sq_le_sq_mul_sq->d9,card_image_le->dh,mul_prod_erase->dw,prod_le_prod₀->f0,sum_empty->fc,card_product->fo,prod_filter_mul_prod_filter_not->fs,card_insert_of_notMem->fy,card_pos->fz,sum_biUnion->k3,card_biUnion_le->k6,card_range->ky,mem_Ico->kz,mem_sort->lm,sum_div->ls,nonempty_iff_ne_empty->m5,mem_inter->m8
open Finset renaming prod_const_one->mb,prod_singleton->mc,sum_card_fiberwise_eq_card_filter->md,prod_dvd_prod_of_dvd->mg,sum_fiberwise_of_maps_to->mj,add_sum_erase->mm,filter_eq_empty_iff->mo,prod_eq_one->mq,prod_empty->na,measurable_sum->ng,sum_range_succ->nh,card_powersetCard->ni,insert_subset->nm,sum_le_univ_sum_of_nonneg->nw,card_le_univ->p4,prod_bij->p7,prod_pow->p8,card_insert_le->pd,card_union_of_disjoint->pu,prod_div_distrib->py,card_eq_zero->r6,card_sdiff_of_subset->ra,sum_neg_distrib->rb,card_image_of_injOn->rj,sum_ite_eq'->rk,prod_coe_sort->rv,sum_sigma'->rx,card_biUnion->sh,mem_powerset->sj,card_image_of_injective->sn
open Finset renaming eq_of_subset_of_card_le->so,prod_ne_zero_iff->sp,card_eq_one->t5,card_erase_of_mem->uc,card_le_one->ui,ne_of_mem_erase->un,prod_union->uo,card_singleton->x6,sum_union->x7,product_subset_product->xg,erase_subset->xq,filter_subset_filter->xu,sum_range_eq_add_Ico->xv,prod_image->aj,sum_ite_eq->ak,sum_boole->ax,card_filter_le->ef,prod_eq_single->eg,card_filter_add_card_filter_not->el,prod_biUnion->ew,prod_filter->ia,sum_Ico_sub->ib,sum_mul_sum->ic,card_eq_sum_card_fiberwise->ik,card_sdiff_add_card_inter->il,range_mono->io,sum_eq_single_of_mem->oe,sum_le_sum_of_subset->og,filter_mem_eq_inter->ol,card_erase_add_one->ot
open Finset renaming inter_subset_left->ow,univ_eq_empty_iff->ox,sum_filter_of_ne->j7,sum_sdiff_eq_sub->j8,disjoint_filter->jc,sum_range_succ'->jd,image_eq_empty->jo,sum_range_sub'->jp
open Fintype renaming card_fin->wn,sum_prod_type->yq,mem_piFinset->bc,prod_sum->dl,card_prod->l3,card_coe->lu,card_piFinset->pe,sum_equiv->ry,card_finset->u9,card_perm->uq,sum_prod_type'->ur,card_fun->x8,prod_prod_type->e7,card_pi->eb,sum_prod_type_right->oh
open Function renaming mem_support->xh
open Int renaming cast_natCast->zd,ofNat_dvd->yz,natAbs_of_nonneg->g8,mul_ediv_cancel_left->d7,dvd_natAbs->f7,isCoprime_iff_nat_coprime->km,toNat_of_nonneg->kr,natCast_natAbs->lb,mul_ediv_cancel'->lw,lt_floor_add_one->mr,cast_abs->n6,cast_neg->po,cast_mul->rc,floor_le->t6,fract_nonneg->x9,card_Icc->xw,cast_sub->xx,natAbs_mul->a8,natAbs_pos->a9,gcd_dvd_right->al,cast_ne_zero->ay,gcd_dvd_left->az,emod_nonneg->ec,ofNat_dvd_left->ie,ediv_one->iq,isCoprime_iff_gcd_eq_one->oa,one_le_abs->om,cast_zero->oy,cast_add->je,cast_sum->jf
open Int renaming fract_add_intCast->jq
open List renaming pairwise_iff_getElem->ku,mem_cons_self->ld,mem_cons_of_mem->mu,mem_ofFn->nt,mem_toFinset->tj,getD_eq_getElem->tp,map_cons->xc,prod_cons->aa,mem_map->e8,mem_filter->ed,mem_range->en,mem_iff_get->o2,ofFn_eq_map->o3,toFinset_card_of_nodup->oi,mem_cons->oz
open MeasureTheory renaming integral_const_mul->wf,Integrable->wl,volume->z0,integral_congr_ae->zq,IntegrableOn->ga,setIntegral_congr_fun->gp,norm_integral_le_integral_norm->gx,setIntegral_mono_on->bm,integral_mul_const->ck,integral_add->f8,measure_mono->kh,integral_add_right_eq_self->me,integral_nonneg->p9,integral_mono_of_nonneg->rt,integral_Iic_eq_integral_Iio->t7,integral_add_compl->us,integral_Icc_eq_integral_Ioc->e9,integral_add_left_eq_self->ek,setIntegral_le_integral->eu,setIntegral_congr_set->ez,integrable_zero->o6,integral_sub->on,ae_eq_univ->j3
open Metric renaming ball_mem_nhds->nn,mem_closedBall->eh
open MulChar renaming map_nonunit->r7
open Nat renaming cast_nonneg->qf,Coprime->qy,mul_div_cancel'->vd,Prime->vm,prime_of_mem_primeFactors->w5,factorial->wa,cast_pos->wc,mem_divisors->ww,pos_of_ne_zero->z6,cast_mul->zj,floor_le->zu,prime_dvd_prime_iff_eq->zz,eq_of_mul_eq_mul_left->yc,mul_le_mul_left->ye,mul_pos->yf,succ_pos->yn,gcd_dvd_right->yp,mul_le_mul_right->yw,gcd_dvd_left->g5,le_of_dvd->g6,lt_floor_add_one->gb,pow_le_pow_right->gc,mem_primeFactors->gu,cast_one->b8,gcd->bl,dvd_gcd->bo,dvd_of_mem_primeFactors->bq,sub_add_cancel->c5,add_le_add_right->c8,ceil_lt_add_one->cb
open Nat renaming coprime_of_dvd->ce,one_le_iff_ne_zero->cf,coprime_iff_gcd_eq_one->ci,mod_eq_of_lt->cn,div_lt_iff_lt_mul->cq,cast_prod->d4,choose->da,coprime_mul_iff_right->db,gcd_pos_of_pos_left->df,cast_sub->di,factorial_pos->dj,div_add_mod->dp,cast_ne_zero->ds,div_le_div_right->du,div_pos->dy,cast_sum->f9,lt_of_lt_of_eq->fa,mul_div_cancel_left->fd,log->fg,succ_le_of_lt->fh,div_le_self->fp,div_mul_le_self->fq,add_sub_cancel_left->fw,div_dvd_of_dvd->k4,cast_zero->k7,cast_pow->kj,cast_le->kn,cast_ofNat->l4,cast_add->li,mul_add_mod->ln
open Nat renaming card_Icc->m3,le_mul_of_pos_left->m4,totient_pos->m6,coprime_primes->mv,mul_le_mul->mw,pow_pos->mx,div_eq_of_lt->no,dvd_mul_left->np,pow_le_pow_left->p5,mul_add_div->pa,factorial_ne_zero->pj,coprime_mul_iff_left->pp,lt_pow_succ_log_self->ps,pow_log_le_self->r8,add_mul_mod_self_right->rl,add_sub_cancel->rm,mul_div_le->rn,one_le_two_pow->ro,le_div_iff_mul_le->rq,pos_of_dvd_of_pos->rr,two_pow_pos->ru,gcd_pos_of_pos_right->sf,add_le_add->ss,strong_induction_on->su,dvd_one->sy,card_Ioc->t8,ne_of_gt->t9,squarefree_mul->tc,coprime_prod_right_iff->tq,mul_dvd_mul_left->tr
open Nat renaming primeFactors_mul->ts,coprime_prod_left_iff->u8,add_le_add_left->ua,prod_primeFactors_of_squarefree->ud,ceil_le->uk,div_div_eq_div_mul->ut,dvd_of_mod_eq_zero->uu,gcd_comm->uw,totient_eq_mul_prod_factors->x4,le_of_not_lt->xa,succ_ne_zero->xb,lt_succ_iff->xp,prod_primeFactors_dvd->ag,dvd_add_right->am,card_eq_fintype_card->aq,floor_pos->ar,ceil_eq_zero->e0,dvd_add_left->e3,le_mul_of_pos_right->e4,coprime_one_right->ei,coprime_one_left->eo,floor_mono->ep,one_mem_divisors->er,lt_mul_div_succ->ex,div_mul_cancel->ig,mul_div_cancel->ii,zero_lt_succ->o4,exists_eq_succ_of_ne_zero->o7,mul_sub->o8,gcd_le_left->ob
open Nat renaming le_self_pow->oc,coprime_div_gcd_div_gcd->oj,eq_of_mul_eq_mul_right->oo,le_of_mul_le_mul_left->ou,sub_lt_left_of_lt_add->ov,choose_eq_zero_of_lt->j4,mul_dvd_mul_iff_left->j5,add_sub_add_right->jr
open Nat.Coprime renaming prod_right->n7,prod_left->pg
open Prod renaming ext->yk,swap_prod_mk->tk,fst_mul->ir,snd_mul->it
open Rat renaming cast_prod->j6,cast_inv->jg
open Real renaming log->q3,exp->qb,rpow_le_rpow_of_exponent_le->qg,rpow_natCast->qq,pi->v4,norm_eq_abs->vb,rpow_nonneg->vg,rpow_add->vh,sqrt->vq,log_nonneg->w7,exp_le_exp->w9,log_le_log->we,rpow_pos_of_pos->wx,exp_pos->z1,rpow_le_rpow->z2,rpow_mul->z3,rpow_neg->z8,rpow_one->za,one_le_rpow->y9,exp_nat_mul->gd,rpow_le_one_of_one_le_of_nonpos->gf,rpow_def_of_pos->gv,log_pow->bf,exp_one_lt_d9->bn,rpow_lt_one_of_one_lt_of_neg->bt,exp_add->bx,sqrt_nonneg->c6,rpow_zero->cj,exp_log->cl,log_exp->cm
open Real renaming rpow_le_rpow_of_nonpos->cw,tendsto_log_atTop->cx,add_one_le_exp->dg,log_le_sub_one_of_pos->dm,log_mul->dv,log_pos->fb,continuous_fourierChar->fi,rpow_two->k8,one_sub_inv_le_log_of_pos->ka,rpow_neg_one->ke,sqrt_le_sqrt->kf,sum_le_exp_of_nonneg->kv,log_div->l5,sq_sqrt->l6,norm_of_nonneg->lj,log_lt_log->lq,log_le_rpow_div->lx,rpow_sub->m9,sin->nx,exp_nonneg->pb,exp_mul->rz,exp_neg->s7,sqrt_mul->sg,one_le_exp->tf,pi_ne_zero->tg,sqrt_sq->u5,norm_fourier_le_integral_norm->uj,sqrt_eq_rpow->ux,log_rpow->xd,pi_pos->xj
open Real renaming continuous_sin->xr,cos->ac,sqrt_mul_self->ad,summable_nat_pow_inv->ah,sqrt_pos->au,log_le_iff_le_exp->ea,log_two_lt_d9->ij,log_inv->iu,rpow_intCast->iv,exp_lt_exp->od,summable_nat_rpow_inv->oq,exp_sum->jh,le_log_iff_exp_le->jj
open Set renaming Icc->wg,Ico->go,Ioi->be,mem_Ioi->k5,InjOn->ko,mem_Icc->l7,mem_Iio->lh,disjoint_left->mh,mem_setOf_eq->nq,PairwiseDisjoint->pv,mem_inter_iff->pz,mem_iUnion₂->s8,mem_union->th,MapsTo->tt,sdiff_subset->u6,mem_iUnion->uy,mem_Ico->xk,uIcc->xl,mem_compl_iff->an,mem_univ->jk,union_sdiff_cancel->jl
open Subtype renaming ext->y3,ext_iff->ee
open ZMod renaming intCast_zmod_eq_zero_iff_dvd->ze,stdAddChar->zw,isUnit_iff_coprime->ya,natCast_zmod_val->yl,castHom->yr,val_natCast_of_lt->g4,natCast_self->gy,natCast_eq_zero_iff->nj,intCast_surjective->nr,natCast_eq_natCast_iff'->r5,inv_mul_of_unit->s9,card_units_eq_totient->tu,cast_natCast->iw
open intervalIntegral renaming integral_congr->bd,integral_eq_sub_of_hasDerivAt->dn,integral_add_adjacent_intervals->kw,norm_integral_le_of_norm_le_const->my,integral_const_mul->rf,norm_integral_le_integral_norm_uIoc->xy,integral_mul_deriv_eq_deriv_mul->ai

noncomputable section
namespace GoldbachMod8bSubexp
section Mod8b3MinorSec6
open GoldbachMod8b
open scoped Real Classical FourierTransform
open Complex MeasureTheory Filter Topology
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
private lemma q3t {C α c β:ℝ} (h9:0<=C) (hc:0< c) (h4:0< β) :∃ L0:ℝ,2<=L0/\∀ L:ℝ,L0<=L->C*L^α<=qb (c*L^β):=by{
let N:ℕ:=⌈max α 0/β⌉₊+1;have hN_pos:0< N:=yn _
have h8:max α 0+β<=β*(N:ℝ):=by
 have h1:max α 0/β<=(⌈max α 0/β⌉₊:ℝ):=Nat.le_ceil _;have h2:max α 0<=β*(⌈max α 0/β⌉₊:ℝ):=(div_le_iff₀' h4).mp h1;dsimp only[N];push_cast;nlinarith
have o:∀ L:ℝ,1<=L->(c*L^β)^N/(N.factorial:ℝ)<=qb (c*L^β):=fun L hL=>by
 have hu:0<=c*L^β:=qs hc.le (vg (by linarith) _)
 exact (gn (f:=fun m=>(c*L^β)^m/(m.factorial:ℝ))
  (fun _ _=>by positivity) (vv.mpr (Nat.lt_succ_self N))).trans
  (kv hu (N+1))
let K:ℝ:=max 1 (C*(N.factorial:ℝ)/c^N);have ha:1<=K:=vk _ _;let L0:ℝ:=max 2 (K^(1/β));refine ⟨L0,vk _ _,fun L hL=>?_⟩;have hb:2<=L:=c9 (vk _ _) hL;have h3:1<=L:=by linarith
have i:0< L:=by linarith
have h0:K<=L^β:=by
 have h1:K^(1/β)<=L:=c9 (vf _ _) hL
 calc K=(K^(1/β))^β:=by rw[<-z3 (by linarith),pl h4.ne',za]
  _ <=L^β:=z2 (vg (by linarith) _) h1 h4.le
have z:C*(N.factorial:ℝ)<=c^N*L^β:=by
 have h1:C*(N.factorial:ℝ)/c^N<=K:=vf _ _;exact (vy (n8 hc N)).mp (h1.trans h0) |> fun h=>by linarith
have v:L^(max α 0)*L^β<=(L^β)^N:=by
 rw[<-vh i,<-qq (L^β),<-z3 i.le];exact qg h3 h8
have h6:L^α<=L^(max α 0):=qg h3 (vk _ _);have l:(0:ℝ)<(N.factorial:ℝ):=wc.mpr (dj N)
have h7:C*L^α<=(c*L^β)^N/(N.factorial:ℝ):=by{
rw[wd l,b6]
calc C*L^α*(N.factorial:ℝ)=(C*(N.factorial:ℝ))*L^α:=by ring
 _ <=(c^N*L^β)*L^(max α 0):=
      ql z h6 (vg i.le _) (by positivity)
 _ = c^N*(L^(max α 0)*L^β):=by ring
 _ <=c^N*(L^β)^N:=q5 v (gj hc.le N)}
exact h7.trans (o L h3)}
private lemma q3h {C α1 α2:ℝ} (o:0<=C) (h0:α1< α2) :∃ L0:ℝ,2<=L0/\∀ L:ℝ,L0<=L->C*L^α1<=L^α2:=by{
have l:0< α2 - α1:=by linarith
let L0:ℝ:=max 2 ((max C 1)^(1/(α2 - α1)));refine ⟨L0,vk _ _,fun L hL=>?_⟩;have i:0< L:=y6 (by norm_num) (c9 (vk _ _) hL)
have v:max C 1<=L^(α2 - α1):=by
 have z:(max C 1)^(1/(α2 - α1))<=L:=c9 (vf _ _) hL
 calc max C 1=((max C 1)^(1/(α2 - α1)))^(α2 - α1):=by{
rw[<-z3 (by positivity),pl l.ne',za]}
  _ <=L^(α2 - α1):=z2 (by positivity) z l.le
calc C*L^α1<=L^(α2 - α1)*L^α1:=q7 ((vk C 1).trans v) (vg i.le _)
 _ = L^α2:=by rw[<-vh i];congr 1;ring}
private lemma qnh {R:ℕ} (l:16<=R) :200000*(R:ℝ)<=(2:ℝ)^(2*R):=by{
have i:200000*R<=2^(2*R):=by
 induction R,l using Nat.le_induction with
 | base=>norm_num
 | succ n hn ih=>
  have o:2^(2*(n+1))=4*2^(2*n):=(by rw[sb,pow_add];norm_num;ring);omega
exact_mod_cast i}
private lemma qh0 (l:Mod8bDynCfg) (G:Mod8bGrid)
  (lam:Fin l.k->ℝ) (M0 κ0:ℕ) {E0 C_exp c_crude Δ lam1 C0 sup_f:ℝ}
  (hE0:0<=E0) (hg:0<=C_exp) (hc:0<=c_crude) (hΔ:0<=Δ) (hlam1:0< lam1)
  (z:0<=sup_f) (hv:1<=l.D*l.Y) (hf:16<=l.R)
  (he:1<=l.L^l.A0) (hn:1<=l.Y)
  (ha:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i)
  (hj:∀ i:Fin l.k,l.P.V i<=3)
  (hΔ_ge:∀ (i:Fin l.k) (p:q01 l.P i),q00 l.P i p.1<=Δ)
  (hcV_le:∀ v∈l.physGoodV,‖l.cV v‖<=sup_f)
  (hsup_le:sup_f<=l.L^(2*C_exp))
  (h7:(l.D*l.Y)^(1/(2*(l.R:ℝ)))<=2)
  (h_small_q:1*((q0y l:ℝ)^2)*Δ<=qb (-(lam1/2)))
  (h_half:qb (-(lam1/2))<=1/2)
  (h_κ0_hi:(C0*(2*(l.R:ℝ)*q3 l.L))/lam1<=(κ0:ℝ))
  (hC0:2*(2*c_crude+E0+5)<=C0)
  (h_κ0_lo:1<=κ0->((κ0:ℝ)*(2*q3 (max (q0y l:ℝ) 1)+2*(c_crude+(E0+5))*q3 l.L))+q3 (κ0:ℝ)<=2*(l.R:ℝ)*q3 l.L)
  (hb:(15:ℝ)<=l.L^c_crude)
  (o:((4:ℝ)^l.k)*((24:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*(l.L^l.A0)^3)<=l.L^c_crude)
  (h6:∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7w l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))
  (h3:∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7e l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))
  (h2:∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7d l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))
  (h9:|qbg l lam/(l.D*l.Y*(l.M:ℝ)*(l.N:ℝ)) - (∑ σ:ws (Fin (q0y l)),((Equiv.Perm.sign σ:ℤ):ℂ)*q6h l G lam M0 σ).re|<=1*l.L^(-(2*(l.R:ℝ))*(E0+4))) :
  ‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD
       (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)/(l.D:ℂ)‖<=
    1152*(l.Y*(l.M:ℝ)*(l.N:ℝ))*l.L^(4*C_exp-(E0+4)):=by
 have hi:0< l.L:=by linarith [l.hL]
 have hr:(0:ℝ)<(l.R:ℝ):=wc.mpr (ru l.R_pow);have h5:(0:ℝ)<2*(l.R:ℝ):=by positivity
 have h4:(200000*(l.R:ℝ))^(1/(2*(l.R:ℝ)))<=2:=by{
have h1:200000*(l.R:ℝ)<=(2:ℝ)^(2*l.R):=qnh hf
calc (200000*(l.R:ℝ))^(1/(2*(l.R:ℝ)))
     <= ((2:ℝ)^(2*l.R))^(1/(2*(l.R:ℝ))):=
      z2 (by positivity) h1 (by positivity)
  _ = ((2:ℝ)^(2*(l.R:ℝ)))^(1/(2*(l.R:ℝ))):=by rw[<-qq];push_cast;rfl
  _ = 2:=by rw[<-z3 (by norm_num),mul_one_div_cancel h5.ne',za]}
 have h8:∀ Q:G.Cell,q0x (jz l.P (ju l))
    (qbw l G Q lam (M0:=M0)) (l.L^(-(E0+5))):=fun Q=>by
  have hq:=q29 (J:=l.J_aux) (M0:=M0) l.P (ju l);have ht:=qb2 hq (h6 Q) (h3 Q);have hm:=qlb hq ht (h2 Q)
  have hp:l.L^(-(E0+5))/3+l.L^(-(E0+5))/3+l.L^(-(E0+5))/3=
       l.L^(-(E0+5)):=by ring
  have heq:qbw l G Q lam (M0:=M0)=fun s t=>q7w l G Q lam s t+q7e l G Q lam s t - q7d l G Q lam s t:=funext fun s=>funext fun t=>qmd l G Q lam s t;rw[heq];rwa[hp] at hm
 have h0:((4:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*(l.L^l.A0)^3)<=l.L^c_crude:=by{
have hu:(1:ℝ)<=(24:ℝ)^l.k:=gi (by norm_num)
have hy:0<=((4:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*
     (17+1496*(l.L^l.A0)^3):=by positivity
calc _ = 1*(((4:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*(l.L^l.A0)^3)):=(zf _).symm
  _ <=(24:ℝ)^l.k*(((4:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*(l.L^l.A0)^3)):=q7 hu hy
  _ = ((4:ℝ)^l.k)*((24:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*(l.L^l.A0)^3):=by ring
  _ <=l.L^c_crude:=o}
 let B:MinorOpBundle:=
  { State:=q73 l G M0
    μ:=q48 l G M0
    μ_nonneg:=qj7 l G M0
    nB:=q0y l
    R_pow:=l.R_pow
    κ0:=κ0
    L:=l.L
    D:=l.D
    Y:=l.Y
    M:=(l.M:ℝ)
    N:=(l.N:ℝ)
    E0:=E0
    C_exp:=C_exp
    c_crude:=c_crude
    C_atom:=1
    Δ:=Δ
    lam1:=lam1
    C0:=C0
    C_low:=15
    hL:=l.hL
    hD:=l.D_pos
    hY:=l.Y_pos
    hM:=wc.mpr l.hM
    hN:=wc.mpr l.hN
    hE0:=hE0
    hc:=hc
    hCatom:=wm
    hΔ:=hΔ
    hlam1:=hlam1
    hClow:=by norm_num
    h_small_q:=h_small_q
    h_half:=h_half
    h_κ0_hi:=h_κ0_hi
    hC0:=hC0
    h_κ0_lo:=h_κ0_lo
    E_unlink:=fun _=>q5o l G M0 (fun Q=>q7w l G Q lam)
    E_link_raw:=fun _=>q5o l G M0 (fun Q=>q7e l G Q lam)
    E_link_maj:=fun _=>q5o l G M0 (fun Q=>q7d l G Q lam)
    unlinked_minor_op_norm:=fun _=>q61 l G M0 _ (by positivity) h6
    linked_raw_op_norm:=fun _=>q61 l G M0 _ (by positivity) h3
    linked_maj_op_norm:=fun _=>q61 l G M0 _ (by positivity) h2
    T_R:=qbg l lam
    hTR_nonneg:=qmf l lam
    Iterm:=q6h l G lam M0
    C_avg:=1
    hCavg:=wm
    root_average_bridge:=h9
    h_high:=fun σ=>qoi l G lam M0 he hn hΔ hΔ_ge ha hb h0 σ
    h_low:=fun σ _=>qox l G lam M0 hE0 hc he hn ha hj h8 o σ
    pair_val:=q2c (fun _ : l.PhysState=>l.κ_J) l.fD
       (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)
    f_norm:=q26 (fun _ : l.PhysState=>l.κ_J) l.fD
    sup_f:=sup_f
    C_interp:=2
    C_DY:=2
    C_f:=4
    hf_norm_nn:=q2q _ _
    hsup_f_nn:=z
    hCinterp:=by norm_num
    hCDY:=by norm_num
    hCf:=by norm_num
    h_f_norm_le:=(l.fD_norm_le z hcV_le).trans
       (q5 hsup_le (by positivity))
    h_sup_f_le:=hsup_le
    h_DY_rpow:=h7
    h_block_interp:=(qgz l lam z hv hcV_le).trans
       (q7 (q7 h4 (vg (q2q _ _) _))
        (vg (by have:=l.D_pos;have:=l.Y_pos;have:=qmf l lam;positivity) _)) }
 have hl:=qii B (by norm_num) hg
 have hd:((2+15+1:ℝ)^(1/(2*(l.R:ℝ))))<=18:=by{
have ho:1/(2*(l.R:ℝ))<=1:=by
  rw[gm h5];have hw:(16:ℝ)<=(l.R:ℝ):=(by exact_mod_cast hf);linarith
calc ((2+15+1:ℝ)^(1/(2*(l.R:ℝ))))
     <= (18:ℝ)^(1:ℝ):=by{
rw[show (2+15+1:ℝ)=18 by norm_num]
exact qg (by norm_num) ho}
  _ = 18:=za 18}
 rw[iz,ve,vb,wi l.D_pos,vy l.D_pos]
 calc ‖B.pair_val‖<=(2:ℝ)*4^2*2*((2+15+1:ℝ)^(1/(2*(l.R:ℝ))))*(l.D*l.Y*(l.M:ℝ)*(l.N:ℝ))*l.L^(4*C_exp-(E0+4)):=hl
  _ <=(2:ℝ)*4^2*2*18*(l.D*l.Y*(l.M:ℝ)*(l.N:ℝ))*l.L^(4*C_exp-(E0+4)):=by{
refine q7 (q7 (q5 hd (by norm_num))
 (by have:=l.D_pos;have:=l.Y_pos;positivity)) (vg hi.le _)}
  _ = 1152*(l.Y*(l.M:ℝ)*(l.N:ℝ))*l.L^(4*C_exp-(E0+4))*l.D:=by ring
private lemma qca {x h k M N:ℕ}
  (hx:1<=x) (hh:1<=h) (hM:1<=M) (hN:1<=N)
  (J:Finset ℕ) (α β:ℕ->ℂ) (j:ℤ) (A0:ℝ)
  (i:∀ a∈jx x h k J,jv j a=0) :
  q5c x h k J M N α β j A0=0:=by
 have l:=q74 (k:=k) hx hh hM hN J α β j A0;dsimp only at l;rw[l]
 have o:(∑ a∈jx x h k J,∑ b∈jx x h k J,if qy a b then ∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),∑ r∈q8 M (2*M),∑ s∈q8 N (2*N),(jv j a:ℂ)*(jv j b:ℂ)*α m*starRingEnd ℂ (α r)*β n*starRingEnd ℂ (β s)*q4z h A0 (q3 ((M*N:ℕ):ℝ)) ((2:ℝ)^j) ((b*m*n:ℤ)-(a*r*s:ℤ)) (a:ℤ) (b:ℤ) else 0)=0:=qx fun a ha=>qx fun b _=>by
   split_ifs <;> simp[i a ha]
 have v:(∑ a∈jx x h k J,∑ b∈jx x h k J,if ¬ qy a b then (jv j a:ℂ)*(jv j b:ℂ)*∑ q∈q9 1 (⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1),∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),∑ r∈q8 M (2*M),∑ s∈q8 N (2*N),if m*n+h=a*q/\r*s+h=b*q then α m*starRingEnd ℂ (α r)*β n*starRingEnd ℂ (β s) else 0 else 0)=0:=qx fun a ha=>qx fun b _=>by
   split_ifs <;> simp[i a ha]
 have z:(∑ a∈jx x h k J,∑ b∈jx x h k J,if ¬ qy a b then ∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),∑ r∈q8 M (2*M),∑ s∈q8 N (2*N),(jv j a:ℂ)*(jv j b:ℂ)*α m*starRingEnd ℂ (α r)*β n*starRingEnd ℂ (β s)*q5f h A0 (q3 ((M*N:ℕ):ℝ)) ((2:ℝ)^j) ((b*m*n:ℤ)-(a*r*s:ℤ)) (a:ℤ) (b:ℤ) else 0)=0:=qx fun a ha=>qx fun b _=>by
   split_ifs <;> simp[i a ha]
 rw[o,v,z];ring
private lemma q6e {x h i p:ℕ} (hx:16<=x) (h2:i< q6j x)
  (hp:p∈q02 x h i) :
  qb (q12 x i)<=(p:ℝ)/\
  (p:ℝ)<=qb (2*q12 x i)/\
  qb ((q3 (x:ℝ))^(1/10:ℝ))<=(p:ℝ)/\
  (p:ℝ)<=qb ((q3 (x:ℝ))^(1/5:ℝ)):=by
 have v:=qr.mp (q4.mp hp).1
 have h0:qb (q12 x i)<=(p:ℝ):=by
  have h5:=gb (qb (q12 x i));have h7:(⌊qb (q12 x i)⌋₊+1:ℝ)<=(p:ℝ):=by exact_mod_cast v.1
  linarith
 have z:(p:ℝ)<=qb (2*q12 x i):=(kn.mpr v.2).trans (zu (z1 _).le)
 have o:(q3 (x:ℝ))^(1/10:ℝ)<=q12 x i:=by{
unfold q12;have h1:(1:ℝ)<=(2:ℝ)^i:=gi (by norm_num)
have h3:0<=(q3 (x:ℝ))^(1/10:ℝ):=
 vg (w7 (by exact_mod_cast (by omega:1<=x))) _
linarith [q7 h1 h3]}
 have l:2*q12 x i<=(q3 (x:ℝ))^(1/5:ℝ):=q57 hx h2;exact ⟨h0,z,(w9.mpr o).trans h0,z.trans (w9.mpr l)⟩
private lemma qg6 {x h k:ℕ} (hx:16<=x)
  (J:Finset ℕ) (l:(q0i J k).card=k)
  (v:∀ j0∈q0i J k,j0< q6j x)
  (h0:∀ j0∈q0i J k,0< ∑ p∈q02 x h j0,(1/(p:ℝ)))
  {j:ℤ} {a0:ℕ} (h1:a0∈jx x h k J) (h2:jv j a0≠0) :
  (1/4:ℝ)*qb ((k:ℝ)*(q3 (x:ℝ))^(1/10:ℝ))<=(2:ℝ)^j/\
  (2:ℝ)^j<=qb ((k:ℝ)*(q3 (x:ℝ))^(1/5:ℝ)):=by
 have o:=q0v h2;rw[q8g (by omega:1<=x) J l h0] at h1
 obtain ⟨z,_,h3⟩:=vl.mp h1;rw[<-h3] at o
 have h5:qb ((k:ℝ)*(q3 (x:ℝ))^(1/10:ℝ))<=((∏ i:Fin k,(z i).1:ℕ):ℝ):=by{
rw[d4]
calc qb ((k:ℝ)*(q3 (x:ℝ))^(1/10:ℝ))
  = (qb ((q3 (x:ℝ))^(1/10:ℝ)))^k:=by rw[<-gd]
 _ = ∏ _i:Fin k,qb ((q3 (x:ℝ))^(1/10:ℝ)):=by rw[zr,wj,wn]
 _ <=∏ i:Fin k,((z i).1:ℝ):=f0 (fun _ _=>(z1 _).le) fun i _=>(q6e hx (v _ (q4v J l i)) (z i).2).2.2.1}
 have h4:((∏ i:Fin k,(z i).1:ℕ):ℝ)<=qb ((k:ℝ)*(q3 (x:ℝ))^(1/5:ℝ)):=by{
rw[d4]
calc (∏ i:Fin k,((z i).1:ℝ))
  <= ∏ _i:Fin k,qb ((q3 (x:ℝ))^(1/5:ℝ)):=f0 (fun _ _=>qf _) fun i _=>(q6e hx (v _ (q4v J l i)) (z i).2).2.2.2
 _ = (qb ((q3 (x:ℝ))^(1/5:ℝ)))^k:=by rw[zr,wj,wn]
 _ = qb ((k:ℝ)*(q3 (x:ℝ))^(1/5:ℝ)):=(gd _ _).symm}
 exact ⟨by linarith [o.2.2],by linarith [o.2.1]⟩
private lemma qov (i:Mod8bDynCfg) {Cα Cβ:ℝ} (l:0<=Cα) (o:0<=Cβ)
  (z:∀ m∈q8 i.M (2*i.M),‖i.α m‖<=Cα)
  (h0:∀ n∈q8 i.N (2*i.N),‖i.β n‖<=Cβ)
  (v:i.PhysBaseV):‖i.cV v‖<=Cα*Cβ:=by
 unfold Mod8bDynCfg.cV;dsimp only;split_ifs with hc
 . rw[vn,kc];exact ql (z _ hc.2.2.2.1) (h0 _ hc.2.2.2.2) (v7 _) l
 . rw[gr];exact qs l o
private lemma qes (x h l:ℕ) :((q02 x h l).card:ℝ)<=qb (2*q12 x l):=by
 have o:q02 x h l⊆q8 ⌊qb (q12 x l)⌋₊ ⌊qb (2*q12 x l)⌋₊:=zp _ _
 have i:(q02 x h l).card<=⌊qb (2*q12 x l)⌋₊:=
  (wk o).trans (by rw[t8];omega)
 exact (kn.mpr i).trans (zu (z1 _).le)
private lemma qnv {x M N:ℕ} (hx:16<=x)
  (v:x<=4*(M*N)) (o:M*N<=2*x)
  (h4:8<=q3 (x:ℝ)) :
  (1/2:ℝ)*q3 (x:ℝ)<=q3 ((M*N:ℕ):ℝ)/\
  q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ):=by
 have l:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have i:(0:ℝ)<((M*N:ℕ):ℝ):=by
  have : 1<=M*N:=by omega
  exact_mod_cast this
 have h0:q3 2<1:=by
  rw[Real.log_lt_iff_lt_exp (by norm_num)];linarith [Real.add_one_lt_exp (by norm_num:(1:ℝ)≠0)]
 have h3:q3 4<2:=by
  have : q3 4=2*q3 2:=by rw[show (4:ℝ)=2^2 by norm_num,bf];ring
  linarith
 have h1:q3 (x:ℝ)-q3 4<=q3 ((M*N:ℕ):ℝ):=by
  have z:(x:ℝ)<=4*((M*N:ℕ):ℝ):=by exact_mod_cast v
  have h:=we l z;rw[dv (by norm_num) i.ne'] at h;linarith
 have h2:q3 ((M*N:ℕ):ℝ)<=q3 (x:ℝ)+q3 2:=by
  have z:((M*N:ℕ):ℝ)<=2*(x:ℝ):=by exact_mod_cast o
  have h:=we i z;rw[dv (by norm_num) l.ne'] at h;linarith
 exact ⟨by linarith,by linarith⟩
private lemma qh2 {x a:ℝ} (hx:0<=x) (l:0<=a) (i:a<=1) :(2*x)^a<=2*x^a:=by{
rw[Real.mul_rpow (by norm_num) hx]
have o:(2:ℝ)^a<=2:=by
 calc (2:ℝ)^a<=(2:ℝ)^(1:ℝ):=qg (by norm_num) i
  _ = 2:=za 2
exact q7 o (vg hx a)}
private lemma qj8 {x a:ℝ} (hx:0<=x) (l:0<=a) (i:a<=1) :(1/2:ℝ)*x^a<=((1/2:ℝ)*x)^a:=by{
rw[Real.mul_rpow (by norm_num) hx]
have o:(1/2:ℝ)<=(1/2:ℝ)^a:=by
 calc (1/2:ℝ)=(1/2:ℝ)^(1:ℝ):=(za _).symm
  _ <=(1/2:ℝ)^a:=Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) i
exact q7 o (vg hx a)}
private lemma qnx (l:Mod8bDynCfg) (G:Mod8bGrid) (lam:Fin l.k->ℝ)
   (M0:ℕ) {E0 p_min lamMin:ℝ}
   (h0:1<=l.L^l.A0) (hY_big:4*(l.L^l.A0)^5<=l.Y)
   (h2:0< p_min) (h1:∀ (i:Fin l.k) (p:q01 l.P i),p_min<=(p.1:ℝ))
   (v:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i) (h5:∀ i:Fin l.k,l.P.V i<=3)
   (z:∀ (i:Fin l.k) (p:q01 l.P i),qb (lam i)<=(p.1:ℝ))
   (h3:∀ i:Fin l.k,lamMin<=lam i)
   (hU1:(3*(10:ℝ)^(18:ℕ))*(8:ℝ)^l.k*l.b.C_hat*(1+q3 (l.Y+1))/l.L^l.A0<=l.L^(-(E0+5))/6)
   (hU2:(l.k:ℝ)*(8/p_min)*(17+1496*(l.L^l.A0)^3)<=l.L^(-(E0+5))/6)
   (h8:(24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ)/((l.J_aux+1:ℝ)^l.k)+17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))<=min 1 ((l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*17)))
   (hM1:(24:ℝ)^l.k*69696*(l.L^l.A0)^3*(8*max (M0:ℝ) 1)^l.k*(p_min⁻¹+l.Y^(-(1/10:ℝ)))<=min 1 ((l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*1496*(l.L^l.A0)^3))) :
   (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7w l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))/\
   (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7e l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))/\
   (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7d l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3)):=by
 have h7:=q29 (J:=l.J_aux) (M0:=M0) l.P (ju l);have hb:1<=l.Y:=by have : (1:ℝ)<=(l.L^l.A0)^5:=gi h0;linarith
 have h4:0< l.L:=by linarith [l.hL]
 have ha:(1:ℝ)<=(24:ℝ)^l.k:=gi (by norm_num)
 have o:∀ {C eps T:ℝ},1<=C->0<=eps->0<=T->eps<=1->eps<=(T/(3*(2:ℝ)^(2*l.k)))^2/C->(2:ℝ)^(2*l.k)*vq (max C eps*eps)<=T/3:=fun {C eps T} hC he hT he1 hbd=>by{
have h9:max C eps=C:=ul (he1.trans hC);rw[h9]
have h6:C*eps<=(T/(3*(2:ℝ)^(2*l.k)))^2:=by
 rwa[le_div_iff₀' (by linarith:(0:ℝ)< C)] at hbd
have hd:vq (C*eps)<=T/(3*(2:ℝ)^(2*l.k)):=
 (kf h6).trans_eq (u5 (by positivity))
calc (2:ℝ)^(2*l.k)*vq (C*eps)
  <= (2:ℝ)^(2*l.k)*(T/(3*(2:ℝ)^(2*l.k))):=
      q5 hd (by positivity)
 _ = T/3:=by field_simp [(by positivity:(2:ℝ)^(2*l.k)≠0)]}
 refine ⟨fun Q=>q5u h7 (qls l G Q lam h0 hY_big h2 h1 v) (by linarith),
   fun Q=>q5u h7 (qk0 l G Q lam v h5 z h3) ?_,
   fun Q=>q5u h7 (qjy l G Q lam h0 hb h2 h1 v h5) ?_⟩
 . exact o (by nlinarith) (by positivity) (vg h4.le _)
    (h8.trans (la _ _)) (h8.trans (fx _ _))
 {
exact o (by have : (1:ℝ)<=(l.L^l.A0)^3:=gi h0;nlinarith)
 (by have:=l.Y_pos;positivity) (vg h4.le _)
 (hM1.trans (la _ _)) (hM1.trans (fx _ _))}
private lemma qng {L E0 c_crude lam1:ℝ} {nB R:ℕ}
  (hL:2<=L) (hE0:0<=E0) (hc:0<=c_crude) (hlam1:0< lam1) (hR:1<=R)
  (hnB_le:(nB:ℝ)<=L)
  (v:(2*(2*c_crude+E0+5)*(2*(R:ℝ)*q3 L)/lam1+1)*((2+2*(c_crude+(E0+5)))*q3 L+1)<=2*(R:ℝ)*q3 L) :
  let C0:ℝ:=2*(2*c_crude+E0+5);let κ0:ℕ:=⌈C0*(2*(R:ℝ)*q3 L)/lam1⌉₊
  (C0*(2*(R:ℝ)*q3 L))/lam1<=(κ0:ℝ)/\
  (1<=κ0->((κ0:ℝ)*(2*q3 (max (nB:ℝ) 1)+2*(c_crude+(E0+5))*q3 L))+q3 (κ0:ℝ)<=2*(R:ℝ)*q3 L):=by
 intro C0 κ0;refine ⟨Nat.le_ceil _,fun hκ1=>?_⟩;have h0:0< L:=by linarith
 have h1:0<=q3 L:=w7 (by linarith)
 have i:(0:ℝ)<(κ0:ℝ):=wc.mpr (by omega)
 have o:(κ0:ℝ)<=C0*(2*(R:ℝ)*q3 L)/lam1+1:=
  (cb (by dsimp[C0];positivity)).le
 have z:q3 (max (nB:ℝ) 1)<=q3 L:=
  we (y6 zero_lt_one (vf _ _)) (ty hnB_le (by linarith))
 have l:q3 (κ0:ℝ)<=(κ0:ℝ):=by have:=dm i;linarith
 calc (κ0:ℝ)*(2*q3 (max (nB:ℝ) 1)+2*(c_crude+(E0+5))*q3 L)+q3 (κ0:ℝ)
   <= (κ0:ℝ)*(2*q3 L+2*(c_crude+(E0+5))*q3 L)+(κ0:ℝ):=zb
       (q5 (by linarith) i.le) l
  _ = (κ0:ℝ)*((2+2*(c_crude+(E0+5)))*q3 L+1):=by ring
  _ <=(C0*(2*(R:ℝ)*q3 L)/lam1+1)*((2+2*(c_crude+(E0+5)))*q3 L+1):=
       q7 o (by positivity)
  _ <=2*(R:ℝ)*q3 L:=v
private def q65 (x_ag δ0:ℝ):Mod8bGrid:=
 let c:=δ0/100;let h1:=x_ag^(-(c/5));let h3:=x_ag^(-(c/10))
 { N1:=⌈15/h1⌉₊+1
   N2:=⌈1/h1⌉₊+1
   N3:=⌈1/h3⌉₊+1
   hN1:=yn _
   hN2:=yn _
   hN3:=yn _ }
private lemma qbz {x_ag δ0:ℝ} (hx:16<=x_ag) (hf:0< δ0) :
   let G:=q65 x_ag δ0;let c:=δ0/100;let h1:=x_ag^(-(c/5));let h3:=x_ag^(-(c/10))
   15/(G.N1:ℝ)<=h1/\1/(G.N2:ℝ)<=h1/\1/(G.N3:ℝ)<=h3/\
   x_ag^(c/10)<=(G.N3:ℝ)/\
   1/(G.N1:ℝ)+1/(G.N2:ℝ)+1/(G.N3:ℝ)<=3*h3/\
   ((G.N1*G.N2*G.N3:ℕ):ℝ)*(h1^2*h3)<=153/\
   ((G.N1*G.N2*G.N3:ℕ):ℝ)<=153*x_ag^(c/2):=by
 intro G c h1 h3;have o:0< x_ag:=by linarith
 have he:1<=x_ag:=by linarith
 have ho:0< c:=by dsimp[c];linarith
 have i:0< h1:=wx o _;have l:0< h3:=wx o _;have hm:h1<=1:=gf he (by linarith)
 have hn:h3<=1:=gf he (by linarith)
 have hd:h1<=h3:=qg he (by linarith)
 have h8:15/h1<=(G.N1:ℝ):=(Nat.le_ceil _).trans (by dsimp[G,q65];push_cast;linarith)
 have ha:1/h1<=(G.N2:ℝ):=(Nat.le_ceil _).trans (by dsimp[G,q65];push_cast;linarith)
 have h5:1/h3<=(G.N3:ℝ):=(Nat.le_ceil _).trans (by dsimp[G,q65];push_cast;linarith)
 have h7:(G.N1:ℝ)<=17/h1:=by{
have hg:(⌈15/h1⌉₊:ℝ)<15/h1+1:=cb (by positivity)
have hi:(1:ℝ)<=1/h1:=(wd i).mpr (by linarith)
dsimp[G,q65];push_cast;have hj:15/h1+2*(1/h1)=17/h1:=(by ring);linarith}
 have h9:(G.N2:ℝ)<=3/h1:=by{
have hg:(⌈1/h1⌉₊:ℝ)<1/h1+1:=cb (by positivity)
have hi:(1:ℝ)<=1/h1:=(wd i).mpr (by linarith)
dsimp[G,q65];push_cast;have hj:1/h1+2*(1/h1)=3/h1:=(by ring);linarith}
 have hb:(G.N3:ℝ)<=3/h3:=by{
have hg:(⌈1/h3⌉₊:ℝ)<1/h3+1:=cb (by positivity)
have hi:(1:ℝ)<=1/h3:=(wd l).mpr (by linarith)
dsimp[G,q65];push_cast;have hj:1/h3+2*(1/h3)=3/h3:=(by ring);linarith}
 have z:(0:ℝ)<(G.N1:ℝ):=wc.mpr G.hN1;have h0:(0:ℝ)<(G.N2:ℝ):=wc.mpr G.hN2;have h2:(0:ℝ)<(G.N3:ℝ):=wc.mpr G.hN3;have hl:15/(G.N1:ℝ)<=h1:=(vy z).mpr (by have:=(vy i).mp h8;linarith)
 have hp:1/(G.N2:ℝ)<=h1:=(vy h0).mpr (by have:=(vy i).mp ha;linarith)
 have hq:1/(G.N3:ℝ)<=h3:=(vy h2).mpr (by have:=(vy l).mp h5;linarith)
 have hr:1/(G.N1:ℝ)<=h1:=(qm (by norm_num:(1:ℝ)<=15) z.le).trans hl
 have h6:1/h3=x_ag^(c/10):=by dsimp[h3];rw[z8 o.le,de,inv_inv]
 have v:((G.N1*G.N2*G.N3:ℕ):ℝ)<=153/(h1^2*h3):=by{
push_cast
calc (G.N1:ℝ)*(G.N2:ℝ)*(G.N3:ℝ)
  <= (17/h1)*(3/h1)*(3/h3):=
      ql (ql h7 h9 h0.le (by positivity)) hb h2.le (by positivity)
 _ = 153/(h1^2*h3):=by field_simp [i.ne',l.ne'];ring}
 have h4:1/(h1^2*h3)=x_ag^(c/2):=by
   dsimp[h1,h3];rw[<-qq (x_ag^(-(c/5))) 2,<-z3 o.le,<-vh o,de,<-z8 o.le];congr 1;push_cast;ring
 refine ⟨hl,hp,hq,h6 ▸ h5,by linarith,?_,?_⟩
 . exact (q7 v (by positivity)).trans_eq
    (by field_simp [i.ne',l.ne'])
 . rwa[show 153/(h1^2*h3)=153*(1/(h1^2*h3)) by ring,h4] at v
private lemma qkx {L Y MN pMin activeV_val Cα Cβ A0 A_pos:ℝ} {k J_aux:ℕ}
  (hl:2<=L) (vc:1<=Y) (ug:1<=MN) (i:0< pMin)
  (ji:0<=Cα) (js:0<=Cβ) (uf:1<=L^A0) (ja:0<=A_pos)
  (hr:(1/8:ℝ)^k<=activeV_val)
  (h8:Y<=MN^(1/4:ℝ))
  (h0:1+q3 (4*MN)<=4*L)
  (he:(J_aux:ℝ)<=L)
  (hp:((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*((10:ℝ)^(9:ℕ))*L^(3*A0+6+A_pos)<=pMin) :
  ∀ S:ℝ,0<=S->S<=3*(k:ℝ)/pMin->16*Y^2*(((k*J_aux^2+k*J_aux*(2*k):ℕ):ℝ)*(1/(pMin*(1/8:ℝ))))*(Cα^2*Cβ^2*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2)+(8*(L^A0)^2*L^A0/Y)*(88*MN*(1+q3 (4*MN))^3)))+activeV_val^(-2:ℝ)*(16*Y^2*S*(Cα^2*Cβ^2*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2))))+11264*((k:ℝ)/(pMin*(1/8:ℝ)))*MN*Y*Cα^2*Cβ^2*((L^A0)^2*L^A0)*(1+q3 (4*MN))^3<=(1/4:ℝ)*MN*Y*L^(-A_pos):=by
 intro S hS_nn hS_le;have l:0< L:=by linarith
 have h9:0< Y:=by linarith
 have z:0< MN:=by linarith
 have j0:0<4*MN:=by linarith
 have h5:0<=1+q3 (4*MN):=by linarith [w7 (by linarith:(1:ℝ)<=4*MN)]
 have ha:(1+q3 (4*MN))^3<=64*L^3:=
  (qp h5 h0 3).trans_eq (by ring)
 have hw:(1+q3 (4*MN))^2<=16*L^3:=by{
have h1:=(qp h5 h0 2).trans_eq (by ring:(4*L)^2=16*L^2)
have h2:L^2<=L^3:=by nlinarith [z4 L]
nlinarith}
 have hq:Y*(4*MN)^(3/4:ℝ)<=4*MN:=by{
have h4:(4:ℝ)^(3/4:ℝ)<=4:=by
 calc (4:ℝ)^(3/4:ℝ)<=(4:ℝ)^(1:ℝ):=qg (by norm_num) (by norm_num)
     _ = 4:=za 4
have hy:MN^(1/4:ℝ)*MN^(3/4:ℝ)=MN:=by rw[<-vh z];norm_num
rw[Real.mul_rpow (by norm_num) z.le]
calc Y*((4:ℝ)^(3/4:ℝ)*MN^(3/4:ℝ))
     <= MN^(1/4:ℝ)*(4*MN^(3/4:ℝ)):=
      ql h8 (q7 h4 (vg z.le _)) (by positivity) (by positivity)
 _ = 4*(MN^(1/4:ℝ)*MN^(3/4:ℝ)):=by ring
 _ = 4*MN:=by rw[hy]}
 have hf:(L^A0)^2*L^A0=L^(3*A0):=by
  rw[show (L^A0)^2*L^A0=(L^A0)^(3:ℕ) by ring,<-qq,<-z3 l.le];congr 1;ring
 have o:(1:ℝ)<=L^(3*A0):=by rw[<-hf];nlinarith
 have ho:Y*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2))<=1280*MN*L^3:=by{
have h1:Y*((4*MN/Y)*(1+q3 (4*MN))^3)<=256*MN*L^3:=by
 rw[show Y*((4*MN/Y)*(1+q3 (4*MN))^3)=4*MN*(1+q3 (4*MN))^3 by field_simp [h9.ne']]
 nlinarith [q5 ha (by positivity:(0:ℝ)<=4*MN)]
have h2:Y*((4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2)<=64*MN*L^3:=by
 calc Y*((4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2)
      = (Y*(4*MN)^(3/4:ℝ))*(1+q3 (4*MN))^2:=by ring
     _ <=(4*MN)*(16*L^3):=ql hq hw (by positivity) (by positivity)
     _ = 64*MN*L^3:=by ring
linarith}
 have jb:Y*((8*(L^A0)^2*L^A0/Y)*(88*MN*(1+q3 (4*MN))^3))<=45056*MN*L^(3*A0)*L^3:=by{
have heq:Y*((8*(L^A0)^2*L^A0/Y)*(88*MN*(1+q3 (4*MN))^3))=
     704*MN*((L^A0)^2*L^A0)*(1+q3 (4*MN))^3:=by field_simp [h9.ne'];ring
rw[heq,hf]
calc 704*MN*L^(3*A0)*(1+q3 (4*MN))^3
     <= 704*MN*L^(3*A0)*(64*L^3):=
      q5 ha (by positivity)
 _ = 45056*MN*L^(3*A0)*L^3:=by ring}
 have hg:Y*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2)+(8*(L^A0)^2*L^A0/Y)*(88*MN*(1+q3 (4*MN))^3))<=46336*MN*L^(3*A0)*L^3:=by{
rw[sb]
have up:1280*MN*L^3<=1280*MN*L^(3*A0)*L^3:=by
 have:=q5 o (by positivity:(0:ℝ)<=1280*MN*L^3);linarith
linarith}
 have k1:((k*J_aux^2+k*J_aux*(2*k):ℕ):ℝ)<=3*(1+(k:ℝ))^2*L^2:=by{
push_cast;have k0:(J_aux:ℝ)^2<=L^2:=qp (qf _) he 2;have jt:(J_aux:ℝ)<=L^2:=he.trans (by nlinarith only [hl])
have hi:(0:ℝ)<=(k:ℝ):=qf k;have u2:(k:ℝ)*(J_aux:ℝ)^2<=(k:ℝ)*L^2:=q5 k0 hi
have u3:(k:ℝ)*(J_aux:ℝ)*(2*(k:ℝ))<=2*(k:ℝ)^2*L^2:=by
 have:=q5 jt (by positivity:(0:ℝ)<=2*(k:ℝ)^2)
 linarith only [this]
have hu:(k:ℝ)+2*(k:ℝ)^2<=3*(1+(k:ℝ))^2:=by nlinarith only [hi]
calc (k:ℝ)*(J_aux:ℝ)^2+(k:ℝ)*(J_aux:ℝ)*(2*(k:ℝ))
     <= ((k:ℝ)+2*(k:ℝ)^2)*L^2:=by linarith only [u2,u3]
 _ <=3*(1+(k:ℝ))^2*L^2:=q7 hu (z4 L)}
 have ht:activeV_val^(-2:ℝ)<=(64:ℝ)^k:=by{
have hz:(0:ℝ)<(1/8:ℝ)^k:=by positivity
calc activeV_val^(-2:ℝ)<=((1/8:ℝ)^k)^(-2:ℝ):=
      cw hz hr (by norm_num)
 _ = (64:ℝ)^k:=by{
rw[<-qq ((1/8:ℝ)) k,<-z3 (by norm_num),
 show (k:ℝ)*(-2:ℝ)=(-2:ℝ)*(k:ℝ) by ring,z3 (by norm_num),
 show (1/8:ℝ)^(-2:ℝ)=(64:ℝ) by norm_num,qq]}}
 have v:L^(3*A0)*L^3*L^2<=L^(3*A0+6):=by{
have h1:L^(3*A0)*L^3*L^2=L^(3*A0+5):=by
 rw[<-qq L 3,<-qq L 2,<-vh l,<-vh l];congr 1;push_cast;ring
rw[h1];exact qg (by linarith) (by linarith)}
 have hn:L^3<=L^(3*A0+6):=by{
have h3:L^3=L^(3:ℝ):=by rw[<-qq L 3];norm_num
rw[h3];exact qg (by linarith only [hl]) (by
 have hA0_nn:0<=3*A0:=by{
by_contra hlt;push Not at hlt;have j2:L^(3*A0)<1:=bt (by linarith only [hl]) hlt
linarith only [j2,o]}
 linarith only [hA0_nn])}
 have h7:L^(3*A0)*L^3<=L^(3*A0+6):=by{
have h1:(1:ℝ)<=L^2:=by nlinarith only [hl]
have hm:=q5 h1 (by positivity:(0:ℝ)<=L^(3*A0)*L^3)
linarith only [hm,v]}
 have hd:Cα^2*Cβ^2<=1+Cα^2*Cβ^2:=by linarith only
 have hv:(k:ℝ)<=(1+(k:ℝ))^2:=by nlinarith only [qf (α:=ℝ) k]
 have k2:16*Y^2*(((k*J_aux^2+k*J_aux*(2*k):ℕ):ℝ)*(1/(pMin*(1/8:ℝ))))*(Cα^2*Cβ^2*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2)+(8*(L^A0)^2*L^A0/Y)*(88*MN*(1+q3 (4*MN))^3)))<=128*3*46336*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0+6)/pMin*(MN*Y):=by{
have h6:16*Y^2*(((k*J_aux^2+k*J_aux*(2*k):ℕ):ℝ)*(1/(pMin*(1/8:ℝ))))*(Cα^2*Cβ^2*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2)+(8*(L^A0)^2*L^A0/Y)*(88*MN*(1+q3 (4*MN))^3)))=(128/pMin)*Y*((k*J_aux^2+k*J_aux*(2*k):ℕ):ℝ)*(Cα^2*Cβ^2)*(Y*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2)+(8*(L^A0)^2*L^A0/Y)*(88*MN*(1+q3 (4*MN))^3))):=by field_simp [i.ne'];ring
rw[h6]
calc _ <=(128/pMin)*Y*(3*(1+(k:ℝ))^2*L^2)*(1+Cα^2*Cβ^2)*(46336*MN*L^(3*A0)*L^3):=
       ql (ql (q5 k1 (by positivity)) hd (by positivity) (by positivity))
        hg (by positivity) (by positivity)
 _ = 128*3*46336*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*(L^(3*A0)*L^3*L^2)/pMin*(MN*Y):=by ring
 _ <=_:=q7 (qm
       (q5 v (by positivity)) i.le) (by positivity)}
 have kd:activeV_val^(-2:ℝ)*(16*Y^2*S*(Cα^2*Cβ^2*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2))))<=(64:ℝ)^k*61440*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0+6)/pMin*(MN*Y):=by{
have h6:activeV_val^(-2:ℝ)*(16*Y^2*S*(Cα^2*Cβ^2*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2))))=activeV_val^(-2:ℝ)*16*Y*S*(Cα^2*Cβ^2)*
      (Y*(4*((4*MN/Y)*(1+q3 (4*MN))^3+(4*MN)^(3/4:ℝ)*(1+q3 (4*MN))^2))):=by ring
rw[h6]
calc _ <=(64:ℝ)^k*16*Y*(3*(1+(k:ℝ))^2/pMin)*(1+Cα^2*Cβ^2)*(1280*MN*L^3):=
       ql (ql (ql (q7 (q7 ht (by norm_num)) h9.le)
        (hS_le.trans (qm (by linarith) i.le)) hS_nn (by positivity))
        hd (by positivity) (by positivity)) ho (by positivity) (by positivity)
 _ = (64:ℝ)^k*61440*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^3/pMin*(MN*Y):=by ring
 _ <=_:=q7 (qm
       (q5 hn (by positivity)) i.le) (by positivity)}
 have u1:11264*((k:ℝ)/(pMin*(1/8:ℝ)))*MN*Y*Cα^2*Cβ^2*((L^A0)^2*L^A0)*(1+q3 (4*MN))^3<=5767168*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0+6)/pMin*(MN*Y):=by{
have h6:11264*((k:ℝ)/(pMin*(1/8:ℝ)))*MN*Y*Cα^2*Cβ^2*((L^A0)^2*L^A0)*(1+q3 (4*MN))^3=(90112/pMin)*(k:ℝ)*(Cα^2*Cβ^2)*L^(3*A0)*(1+q3 (4*MN))^3*(MN*Y):=by rw[hf];field_simp [i.ne'];ring
rw[h6]
calc _ <=(90112/pMin)*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0)*(64*L^3)*(MN*Y):=q7 (ql (q7
        (ql (q5 hv (by positivity)) hd (by positivity) (by positivity))
        (vg l.le _)) ha (by positivity) (by positivity)) (by positivity)
 _ = 5767168*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*(L^(3*A0)*L^3)/pMin*(MN*Y):=by ring
 _ <=_:=q7 (qm
       (q5 h7 (by positivity)) i.le) (by positivity)}
 have hb:(128*3*46336+5767168+(64:ℝ)^k*61440)*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0+6)/pMin<=(1/4:ℝ)*L^(-A_pos):=by{
rw[vy i];have hj:L^(-A_pos)*L^(3*A0+6+A_pos)=L^(3*A0+6):=by rw[<-vh l];congr 1;ring
have va:(1:ℝ)<=(64:ℝ)^k:=gi (by norm_num)
calc (128*3*46336+5767168+(64:ℝ)^k*61440)*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0+6)
     <= ((1/4:ℝ)*((10:ℝ)^(9:ℕ))*((64:ℝ)^k+1))*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0+6):=by{
refine q7 (q7 (q7 ?_ (by positivity)) (by positivity)) (by positivity)
norm_num;linarith}
 _ = (1/4:ℝ)*L^(-A_pos)*(((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*((10:ℝ)^(9:ℕ))*L^(3*A0+6+A_pos)):=by rw[<-hj];ring
 _ <=(1/4:ℝ)*L^(-A_pos)*pMin:=q5 hp (by positivity)}
 calc _ <=(128*3*46336+5767168+(64:ℝ)^k*61440)*(1+(k:ℝ))^2*(1+Cα^2*Cβ^2)*L^(3*A0+6)/pMin*(MN*Y):=
       (zb (zb k2 kd) u1).trans_eq (by ring)
  _ <=((1/4:ℝ)*L^(-A_pos))*(MN*Y):=q7 hb (by positivity)
  _ = (1/4:ℝ)*MN*Y*L^(-A_pos):=by ring
private structure Mod8bSec6EBds (cfg:Mod8bDynCfg) (G:Mod8bGrid) (x_ag δ0 E0:ℝ) (pMax:ℕ):Prop where
 h10DY_N3:10*cfg.D*cfg.Y/(G.N3:ℝ)<=1/16
 hWbd_N3:(q1c cfg:ℝ)/(G.N3:ℝ)<=1/64
 hx_inv10:x_ag^(-(δ0/100/10))<=(qb (cfg.L^(7/10:ℝ))^20)⁻¹
 hx_inv_half:x_ag^(δ0/100/2)*x_ag^(-(δ0/100))<=(qb (cfg.L^(7/10:ℝ))^20)⁻¹
 h1_N3_le:1/(G.N3:ℝ)<=(qb (cfg.L^(7/10:ℝ))^20)⁻¹
 hWbd_E:(q1c cfg:ℝ)<=qb (cfg.L^(7/10:ℝ))
 hR_E:(cfg.R:ℝ)<=qb (cfg.L^(7/10:ℝ))
 hVinv_E:1/cfg.V_tot<=qb (cfg.L^(7/10:ℝ))
 hκ_E:cfg.κ_J<=qb (cfg.L^(7/10:ℝ))
 hSmax_br_E:(pMax:ℝ)^((2*cfg.R+1)*cfg.k*(cfg.J_aux+1))<=qb (cfg.L^(7/10:ℝ))
 hPcard_J2:((∏ i:Fin cfg.k,(cfg.P.pool i).card:ℕ):ℝ)^(cfg.J_aux+2)<=qb (cfg.L^(7/10:ℝ))
 hW1_E:((2*(16+⌊10*cfg.D*cfg.Y⌋₊+1)+1:ℕ):ℝ)<=55*qb (cfg.L^(7/10:ℝ))
 hSrem_E:2*cfg.D*(4*cfg.Y)^2<=32*qb (cfg.L^(7/10:ℝ))^2
 hBndMax_E:((4*((cfg.J_aux+1)^cfg.k*⌊cfg.Y^(1/5:ℝ)⌋₊*(⌈((⌊cfg.Y^(1/5:ℝ)⌋₊*(⌊8*cfg.D*cfg.Y⌋₊+1):ℕ):ℝ)⌉₊+2)+2^cfg.k*((cfg.J_aux+1)^cfg.k*(∏ i:Fin cfg.k,(cfg.P.pool i).card))^2*(∏ i:Fin cfg.k,(cfg.P.pool i).card)*(⌈(((⌊8*cfg.D*cfg.Y⌋₊+1)*pMax^cfg.k:ℕ):ℝ)⌉₊+2)):ℕ):ℝ)<=100*qb (cfg.L^(7/10:ℝ))^8
 hBndG_E:((4*((cfg.J_aux+1)^cfg.k*⌊cfg.Y^(1/5:ℝ)⌋₊*(⌈((⌊cfg.Y^(1/5:ℝ)⌋₊*pMax^(cfg.k*cfg.J_aux):ℕ):ℝ)*4096⌉₊+2)+2^cfg.k*((cfg.J_aux+1)^cfg.k*(∏ i:Fin cfg.k,(cfg.P.pool i).card))^2*(∏ i:Fin cfg.k,(cfg.P.pool i).card)*(⌈((pMax^(cfg.k*cfg.J_aux)*pMax^cfg.k:ℕ):ℝ)*4096⌉₊+2)):ℕ):ℝ)<=400000*qb (cfg.L^(7/10:ℝ))^8
 hWtot_E:((((2*q1c cfg+1:ℕ):ℝ)^2*((∏ i:Fin cfg.k,(cfg.P.pool i).card:ℕ):ℝ)^(cfg.J_aux+1))^(2*cfg.R+1))*(cfg.κ_J*(1/cfg.V_tot)^(2*cfg.R))*((1+8*(cfg.L^cfg.A0)^3)^(2*cfg.R))<=qb (cfg.L^(7/10:ℝ))^4
 hL2RE_le:cfg.L^((2*(cfg.R:ℝ))*(E0+4))<=qb (cfg.L^(7/10:ℝ))
private lemma qm0 (l:Mod8bDynCfg) {E0:ℝ}
  (ht:2<=l.L) (hE0:0<=E0) (j1:1<=l.L^l.A0)
  (ha:1/l.V_tot<=(8:ℝ)^l.k)
  (hκ_E:l.κ_J<=qb (l.L^(7/10:ℝ)))
  (hL_exp10:l.L<=qb (l.L^(1/10:ℝ)))
  (hr:(l.J_aux+1:ℝ)<=2*l.L^(1/10:ℝ))
  (hR_le:(l.R:ℝ)<=l.L^(7/20:ℝ))
  (hg:((q1c l:ℕ):ℝ)<=qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)))
  (h5:((∏ i:Fin l.k,(l.P.pool i).card:ℕ):ℝ)<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (hsub_env:(100*(l.k:ℝ)+40*(E0+4)+20*(max l.A0 0+2)+400)*l.L^(13/20:ℝ)<=l.L^(7/10:ℝ)) :
  ((((2*q1c l+1:ℕ):ℝ)^2*((∏ i:Fin l.k,(l.P.pool i).card:ℕ):ℝ)^(l.J_aux+1))^(2*l.R+1))*(l.κ_J*(1/l.V_tot)^(2*l.R))*((1+8*(l.L^l.A0)^3)^(2*l.R))<=qb (l.L^(7/10:ℝ))^4/\
  l.L^((2*(l.R:ℝ))*(E0+4))<=qb (l.L^(7/10:ℝ)):=by
 have z:0< l.L:=by linarith only [ht]
 have h7:1<=l.L:=by linarith only [ht]
 set E:ℝ:=qb (l.L^(7/10:ℝ));have he:0< E:=z1 _;set Pcard:ℕ:=∏ i:Fin l.k,(l.P.pool i).card;have o:(1:ℝ)<=l.L^(13/20:ℝ):=y9 h7 (by norm_num)
 have hf:l.L^(7/20:ℝ)<=l.L^(13/20:ℝ):=qg h7 (by norm_num)
 have h4:l.L^(9/20:ℝ)<=l.L^(13/20:ℝ):=qg h7 (by norm_num)
 have h0:(0:ℝ)<=(l.k:ℝ):=qf _;have v:0<=max l.A0 0:=vf _ _;have h6:100*(l.k:ℝ)*l.L^(13/20:ℝ)<=l.L^(7/10:ℝ):=by nlinarith only [hsub_env,o,h0,hE0,v]
 have hWtot_E:((((2*q1c l+1:ℕ):ℝ)^2*(Pcard:ℝ)^(l.J_aux+1))^(2*l.R+1))*(l.κ_J*(1/l.V_tot)^(2*l.R))*((1+8*(l.L^l.A0)^3)^(2*l.R))<=E^4:=by{
have hd:(2*(l.R:ℝ)+1)<=3*l.L^(7/20:ℝ):=by
 have j0:(1:ℝ)<=l.L^(7/20:ℝ):=y9 h7 (by norm_num)
 linarith only [hR_le,j0]
have hb:l.L^(7/20:ℝ)*l.L^(3/10:ℝ)=l.L^(13/20:ℝ):=by rw[<-vh z];congr 1;norm_num
have js:((((2*q1c l+1:ℕ):ℝ)^2*(Pcard:ℝ)^(l.J_aux+1))^(2*l.R+1))<=E:=by{
have hz:((2*q1c l+1:ℕ):ℝ)<=qb (11*(l.k:ℝ)*l.L^(3/10:ℝ)):=by{
push_cast;have u1:(1:ℝ)<=(l.k:ℝ):=(by exact_mod_cast l.hk)
have h3:(3:ℝ)<=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ)):=by{
have jb:(1:ℝ)<=l.L^(3/10:ℝ):=y9 h7 (by norm_num)
have kd:=dg (2*(l.k:ℝ)*l.L^(3/10:ℝ));nlinarith only [u1,jb,kd]}
calc 2*(q1c l:ℝ)+1<=3*(q1c l:ℝ):=by{
have k2:(1:ℝ)<=(q1c l:ℝ):=by
 unfold q1c;push_cast;linarith only [qf (α:=ℝ) ⌊82000*(l.R:ℝ)*l.D*l.Y⌋₊]
linarith only [k2]}
    _ <=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ))*qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)):=
      ql h3 hg (qf _) (by positivity)
    _ = qb (11*(l.k:ℝ)*l.L^(3/10:ℝ)):=by rw[<-bx];congr 1;ring}
have k1:(Pcard:ℝ)^(l.J_aux+1)<=qb (4*(l.k:ℝ)*l.L^(3/10:ℝ)):=by{
calc (Pcard:ℝ)^(l.J_aux+1)<=(qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))^(l.J_aux+1):=qp (qf _) h5 _
    _ = qb (((l.J_aux+1:ℕ):ℝ)*(2*(l.k:ℝ)*l.L^(1/5:ℝ))):=(gd _ _).symm
    _ <=_:=by{
apply w9.mpr;push_cast;have hw:l.L^(1/10:ℝ)*l.L^(1/5:ℝ)=l.L^(3/10:ℝ):=(by rw[<-vh z];congr 1;norm_num)
have hp:(l.J_aux+1:ℝ)*l.L^(1/5:ℝ)<=2*l.L^(3/10:ℝ):=by
 calc _ <=(2*l.L^(1/10:ℝ))*l.L^(1/5:ℝ):=q7 hr (by positivity)
     _ = 2*l.L^(3/10:ℝ):=by rw[w8,hw]
have hm:=q5 hp h0;linarith only [hm]}}
have hu:((2*q1c l+1:ℕ):ℝ)^2*(Pcard:ℝ)^(l.J_aux+1)<=qb (26*(l.k:ℝ)*l.L^(3/10:ℝ)):=by
 calc _ <=(qb (11*(l.k:ℝ)*l.L^(3/10:ℝ)))^2*qb (4*(l.k:ℝ)*l.L^(3/10:ℝ)):=ql (qp (qf _) hz 2) k1
        (gj (qf _) _) (gj (z1 _).le _)
     _ = qb (26*(l.k:ℝ)*l.L^(3/10:ℝ)):=by rw[<-gd,<-bx];congr 1;norm_num;ring
calc _ <=(qb (26*(l.k:ℝ)*l.L^(3/10:ℝ)))^(2*l.R+1):=qp (qs (gj (qf _) _) (gj (qf _) _)) hu _
 _ = qb (((2*l.R+1:ℕ):ℝ)*(26*(l.k:ℝ)*l.L^(3/10:ℝ))):=(gd _ _).symm
 _ <=E:=by{
apply w9.mpr;push_cast
have h2:(2*(l.R:ℝ)+1)*l.L^(3/10:ℝ)<=3*l.L^(13/20:ℝ):=by
 calc _ <=(3*l.L^(7/20:ℝ))*l.L^(3/10:ℝ):=q7 hd (by positivity)
  _ = 3*l.L^(13/20:ℝ):=by rw[w8,hb]
have hm:=q5 h2 h0;nlinarith only [hm,h6,o,h0]}}
have jt:(1/l.V_tot)^(2*l.R)<=E:=by{
have h8:(8:ℝ)<=qb 8:=by linarith only [dg (8:ℝ)]
calc (1/l.V_tot)^(2*l.R)<=((8:ℝ)^l.k)^(2*l.R):=
      qp (by have:=l.V_tot_pos;positivity) ha _
 _ = (8:ℝ)^(l.k*(2*l.R)):=(pow_mul _ _ _).symm
 _ <=(qb 8)^(l.k*(2*l.R)):=qp (by norm_num) h8 _
 _ = qb (((l.k*(2*l.R):ℕ):ℝ)*8):=(gd _ _).symm
 _ <=E:=by{
apply w9.mpr;push_cast;have j2:(l.R:ℝ)<=l.L^(13/20:ℝ):=hR_le.trans hf;nlinarith only [j2,h6,o,h0]}}
have k0:(1+8*(l.L^l.A0)^3)^(2*l.R)<=E:=by{
have ji:1+8*(l.L^l.A0)^3<=l.L^(3*max l.A0 0+4):=by{
have hl:l.L^l.A0<=l.L^(max l.A0 0):=qg h7 (vk _ _)
have h9:(9:ℝ)<=l.L^(4:ℝ):=by{
rw[show (4:ℝ)=((4:ℕ):ℝ) by norm_num,qq]
have hy:(2:ℝ)^4<=l.L^4:=qp (by norm_num) ht 4
norm_num at hy;linarith only [hy]}
have ja:(l.L^l.A0)^3<=l.L^(3*max l.A0 0):=by{
calc (l.L^l.A0)^3<=(l.L^(max l.A0 0))^3:=qp (by positivity) hl 3
 _ = l.L^(3*max l.A0 0):=by rw[<-qq,<-z3 z.le];congr 1;push_cast;ring}
have hq:(1:ℝ)<=(l.L^l.A0)^3:=gi j1
calc 1+8*(l.L^l.A0)^3<=9*(l.L^l.A0)^3:=by linarith only [hq]
    _ <=l.L^(4:ℝ)*l.L^(3*max l.A0 0):=ql h9 ja (by positivity) (by positivity)
    _ = l.L^(3*max l.A0 0+4):=by rw[<-vh z];congr 1;ring}
have h1:l.L^(7/20:ℝ)*l.L^(1/10:ℝ)=l.L^(9/20:ℝ):=(by rw[<-vh z];congr 1;norm_num);have hn:20*(max l.A0 0+2)*l.L^(13/20:ℝ)<=l.L^(7/10:ℝ):=(by nlinarith only [hsub_env,o,h0,hE0,v])
calc (1+8*(l.L^l.A0)^3)^(2*l.R)
     <= (l.L^(3*max l.A0 0+4))^(2*l.R):=qp (by positivity) ji _
 _ <=((qb (l.L^(1/10:ℝ)))^(3*max l.A0 0+4))^(2*l.R):=
      qp (by positivity) (z2 z.le hL_exp10 (by positivity)) _
 _ = qb (((2*l.R:ℕ):ℝ)*((3*max l.A0 0+4)*l.L^(1/10:ℝ))):=by rw[<-rz,<-gd];congr 1;ring
 _ <=E:=by{
apply w9.mpr;push_cast
have h2:(2*(l.R:ℝ))*l.L^(1/10:ℝ)<=2*l.L^(9/20:ℝ):=by
 calc _ <=(2*l.L^(7/20:ℝ))*l.L^(1/10:ℝ):=
       q7 (by linarith only [hR_le]) (by positivity)
  _ = 2*l.L^(9/20:ℝ):=by rw[w8,h1]
have ho:(2*(l.R:ℝ))*l.L^(1/10:ℝ)<=2*l.L^(13/20:ℝ):=h2.trans (by linarith only [h4])
have hm:=q5 ho (by linarith only [v]:0<=3*max l.A0 0+4)
have hi:(2*(l.R:ℝ))*((3*max l.A0 0+4)*l.L^(1/10:ℝ))=
  (3*max l.A0 0+4)*((2*(l.R:ℝ))*l.L^(1/10:ℝ)):=by ring
rw[hi];nlinarith only [hm,hn,o,v]}}
calc _ <=E*(E*E)*E:=
      ql (ql js (ql hκ_E jt (by have:=l.V_tot_pos;positivity) he.le)
       (by have:=l.κ_J_pos;have:=l.V_tot_pos;positivity) he.le) k0 (by positivity) (by positivity)
 _ = E^4:=by ring}
 have hL2RE_le:l.L^((2*(l.R:ℝ))*(E0+4))<=E:=by{
have h1:l.L^(7/20:ℝ)*l.L^(1/10:ℝ)=l.L^(9/20:ℝ):=by rw[<-vh z];congr 1;norm_num
have hj:40*(E0+4)*l.L^(13/20:ℝ)<=l.L^(7/10:ℝ):=by nlinarith only [hsub_env,o,h0,hE0,v]
calc l.L^((2*(l.R:ℝ))*(E0+4))
  <= (qb (l.L^(1/10:ℝ)))^((2*(l.R:ℝ))*(E0+4)):=
      z2 z.le hL_exp10 (by positivity)
 _ = qb ((2*(l.R:ℝ))*(E0+4)*l.L^(1/10:ℝ)):=by rw[<-rz];congr 1;ring
 _ <=E:=by{
apply w9.mpr
have h2:(2*(l.R:ℝ))*l.L^(1/10:ℝ)<=2*l.L^(9/20:ℝ):=by
 calc _ <=(2*l.L^(7/20:ℝ))*l.L^(1/10:ℝ):=
       q7 (by linarith only [hR_le]) (by positivity)
  _ = 2*l.L^(9/20:ℝ):=by rw[w8,h1]
have ho:(2*(l.R:ℝ))*l.L^(1/10:ℝ)<=2*l.L^(13/20:ℝ):=h2.trans (by linarith only [h4])
have hm:=q5 ho (by linarith only [hE0]:0<=E0+4)
have hi:(2*(l.R:ℝ))*(E0+4)*l.L^(1/10:ℝ)=
  (E0+4)*((2*(l.R:ℝ))*l.L^(1/10:ℝ)):=by ring
rw[hi];nlinarith only [hm,hj,o,hE0]}}
 exact ⟨hWtot_E,hL2RE_le⟩
private lemma qmk (l:Mod8bDynCfg) (G:Mod8bGrid) (x_ag δ0:ℝ)
  {pMax:ℕ} {C_rem C_br E0 A_pos:ℝ}
  (u1:2<=l.L) (hE0:0<=E0) (bb:0<=A_pos)
  (up:0< C_rem) (wt:0< C_br) (hi:0< δ0) (a0:1<=l.L^l.A0)
  (b0:1<=l.Y) (bi:1<=l.D)
  (uv:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i)
  (kd:G=q65 x_ag δ0) (j0:16<=x_ag)
  (hL_exp10:l.L<=qb (l.L^(1/10:ℝ)))
  (h4:(l.J_aux+1:ℝ)<=2*l.L^(1/10:ℝ))
  (hR_le:(l.R:ℝ)<=l.L^(7/20:ℝ))
  (k1:l.D*l.Y<=qb (7*(l.k:ℝ)*l.L^(3/10:ℝ)))
  (hq:((q1c l:ℕ):ℝ)<=qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)))
  (ha:(pMax:ℝ)<=qb (2*l.L^(1/5:ℝ)))
  (h5:((∏ i:Fin l.k,(l.P.pool i).card:ℕ):ℝ)<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (hsub_env:(100*(l.k:ℝ)+40*(E0+4)+20*(max l.A0 0+2)+400)*l.L^(13/20:ℝ)<=l.L^(7/10:ℝ))
  (hconst_env:((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(1+l.L^A_pos)*l.L<=qb (l.L^(7/10:ℝ)))
  (hxag_beat:qb (20*l.L^(7/10:ℝ))<=x_ag^(δ0/1000)) :
  Mod8bSec6EBds l G x_ag δ0 E0 pMax:=by
 have h7:0< l.L:=by linarith only [u1]
 have hn:1<=l.L:=by linarith only [u1]
 have j1:0< x_ag:=by linarith only [j0]
 have cs:1<=x_ag:=by linarith only [j0]
 have wv:=qbz j0 hi;rw[<-kd] at wv
 rcases wv with ⟨_,_,hN3_le,_,_,_,_⟩
 set E:ℝ:=qb (l.L^(7/10:ℝ));have ja:1<=E:=tf (by positivity)
 have h0:0< E:=z1 _;have o:(1:ℝ)<=l.L^(13/20:ℝ):=y9 hn (by norm_num)
 have h2:l.L^(3/10:ℝ)<=l.L^(13/20:ℝ):=qg hn (by norm_num)
 have hd:l.L^(1/5:ℝ)<=l.L^(13/20:ℝ):=qg hn (by norm_num)
 have jb:l.L^(1/10:ℝ)<=l.L^(13/20:ℝ):=qg hn (by norm_num)
 have jt:l.L^(7/20:ℝ)<=l.L^(13/20:ℝ):=qg hn (by norm_num)
 have vw:l.L^(9/20:ℝ)<=l.L^(13/20:ℝ):=qg hn (by norm_num)
 have hw:l.L^(13/20:ℝ)<=l.L^(7/10:ℝ):=qg hn (by norm_num)
 have v:(0:ℝ)<=(l.k:ℝ):=qf _;have hy:0<=max l.A0 0:=vf _ _;have z:100*(l.k:ℝ)*l.L^(13/20:ℝ)<=l.L^(7/10:ℝ):=by nlinarith only [hsub_env,o,v,hE0,hy]
 have hx_inv10:x_ag^(-(δ0/100/10))<=(E^20)⁻¹:=by{
have heq:δ0/100/10=δ0/1000:=by ring
rw[heq,z8 j1.le,inv_le_inv₀ (wx j1 _) (n8 h0 20)]
calc E^20=qb ((20:ℕ)*l.L^(7/10:ℝ)):=(gd _ 20).symm
  _ = qb (20*l.L^(7/10:ℝ)):=by norm_num
  _ <=x_ag^(δ0/1000):=hxag_beat}
 have hx_inv_half:x_ag^(δ0/100/2)*x_ag^(-(δ0/100))<=(E^20)⁻¹:=by
  rw[<-vh j1];exact (qg cs (by linarith only [hi])).trans hx_inv10
 have h1_N3_le:1/(G.N3:ℝ)<=(E^20)⁻¹:=hN3_le.trans hx_inv10;have hb:l.D*l.Y<=E:=k1.trans (w9.mpr (by nlinarith only [h2,z,o,v]))
 have uf:l.Y<=E:=(by nlinarith only [bi,b0]:l.Y<=l.D*l.Y).trans hb
 have hWbd_E:(q1c l:ℝ)<=E:=hq.trans (w9.mpr (by nlinarith only [h2,z,o,v]))
 have hR_E:(l.R:ℝ)<=E:=
  hR_le.trans (jt.trans (by linarith only [dg (l.L^(7/10:ℝ)),hw]))
 have hg:(200:ℝ)<=E:=by{
have a4:0<=l.L^A_pos:=vg h7.le A_pos;have k0:(1:ℝ)<=(1+C_rem+C_br)*(1+l.L^A_pos):=by nlinarith only [up,wt,a4]
have ug:(200:ℝ)<=((10:ℝ)^(13:ℕ)):=by norm_num
exact (by nlinarith only [k0,ug,u1]:(200:ℝ)<=_).trans hconst_env}
 have h10DY_N3:10*l.D*l.Y/(G.N3:ℝ)<=1/16:=by{
rw[z7,<-de];have w0:(160:ℝ)<=E^19:=(by linarith only [hg]:(160:ℝ)<=E).trans (le_self_pow₀ ja (by norm_num))
calc 10*l.D*l.Y*(1/(G.N3:ℝ))<=10*E*(E^20)⁻¹:=
      ql (by linarith only [hb]) h1_N3_le (by positivity) (by positivity)
  _ = 10/E^19:=by field_simp [h0.ne']
  _ <=10/160:=yd (by norm_num) (by norm_num) w0
  _ = 1/16:=by norm_num}
 have hWbd_N3:(q1c l:ℝ)/(G.N3:ℝ)<=1/64:=by{
rw[z7,<-de];have b4:(64:ℝ)<=E^19:=(by linarith only [hg]:(64:ℝ)<=E).trans (le_self_pow₀ ja (by norm_num))
calc (q1c l:ℝ)*(1/(G.N3:ℝ))<=E*(E^20)⁻¹:=ql hWbd_E h1_N3_le (by positivity) h0.le
  _ = 1/E^19:=by field_simp [h0.ne']
  _ <=1/64:=yd (by norm_num) (by norm_num) b4}
 have h9:1/l.V_tot<=(8:ℝ)^l.k:=by{
unfold Mod8bDynCfg.V_tot
have c3:(1/8:ℝ)^l.k<=∏ i:Fin l.k,l.P.V i:=by
  calc (1/8:ℝ)^l.k=∏ _i:Fin l.k,(1/8:ℝ):=by rw[zr,wj,wn]
   _ <=∏ i:Fin l.k,l.P.V i:=f0 (fun _ _=>by norm_num) fun i _=>uv i
have c2:0< ∏ i:Fin l.k,l.P.V i:=l.V_tot_pos;rw[vy c2]
calc (1:ℝ)=(8:ℝ)^l.k*(1/8:ℝ)^l.k:=by rw[<-b6];norm_num
  _ <=(8:ℝ)^l.k*∏ i:Fin l.k,l.P.V i:=q5 c3 (by positivity)}
 have hVinv_E:1/l.V_tot<=E:=by{
have h8:(8:ℝ)<=qb 8:=by linarith only [dg (8:ℝ)]
calc 1/l.V_tot<=(8:ℝ)^l.k:=h9
  _ <=(qb 8)^l.k:=qp (by norm_num) h8 _
  _ = qb ((l.k:ℝ)*8):=(gd 8 l.k).symm
  _ <=E:=w9.mpr (by nlinarith only [z,o,v])}
 have hκ_E:l.κ_J<=E:=by{
unfold Mod8bDynCfg.κ_J;have k0:((l.J_aux+1).factorial:ℝ)<=(l.J_aux+1:ℝ)^(l.J_aux+1):=by exact_mod_cast Nat.factorial_le_pow (l.J_aux+1)
have v1:l.V_tot^(-((l.J_aux+1:ℕ):ℝ))<=((8:ℝ)^l.k)^(l.J_aux+1):=by
  rw[z8 l.V_tot_pos.le,qq,<-inv_pow,<-de];exact qp (by have:=l.V_tot_pos;positivity) h9 _
have u2:(l.J_aux+1:ℝ)*8<=qb (16*l.L^(1/10:ℝ)):=by linarith only [h4,dg (16*l.L^(1/10:ℝ))]
calc (((l.J_aux+1).factorial:ℝ)^l.k)*l.V_tot^(-((l.J_aux+1:ℕ):ℝ))
   <= (((l.J_aux+1:ℝ)^(l.J_aux+1))^l.k)*((8:ℝ)^l.k)^(l.J_aux+1):=
      ql (qp (qf _) k0 l.k) v1 (by have:=l.V_tot_pos;positivity) (by positivity)
  _ = ((l.J_aux+1:ℝ)*8)^(l.k*(l.J_aux+1)):=by rw[b6,<-pow_mul,<-pow_mul,wy l.k (l.J_aux+1)]
  _ <=(qb (16*l.L^(1/10:ℝ)))^(l.k*(l.J_aux+1)):=
      qp (by positivity) u2 _
  _ = qb (((l.k*(l.J_aux+1):ℕ):ℝ)*(16*l.L^(1/10:ℝ))):=(gd _ _).symm
  _ <=E:=by{
apply w9.mpr;push_cast
have h1:(l.J_aux+1:ℝ)*l.L^(1/10:ℝ)<=2*l.L^(1/5:ℝ):=by{
calc (l.J_aux+1:ℝ)*l.L^(1/10:ℝ)
  <= (2*l.L^(1/10:ℝ))*l.L^(1/10:ℝ):=q7 h4 (by positivity)
 _ = 2*l.L^((1/10:ℝ)+(1/10:ℝ)):=by rw[w8,<-vh h7]
 _ = 2*l.L^(1/5:ℝ):=by norm_num}
have ji:((l.J_aux:ℝ)+1)*l.L^(1/10:ℝ)<=2*l.L^(13/20:ℝ):=h1.trans (by linarith only [hd])
have hm:=q5 ji v;nlinarith only [hm,z,o,v]}}
 have hSmax_br_E:(pMax:ℝ)^((2*l.R+1)*l.k*(l.J_aux+1))<=E:=by{
calc (pMax:ℝ)^((2*l.R+1)*l.k*(l.J_aux+1))
   <= (qb (2*l.L^(1/5:ℝ)))^((2*l.R+1)*l.k*(l.J_aux+1)):=qp (qf _) ha _
  _ = qb ((((2*l.R+1)*l.k*(l.J_aux+1):ℕ):ℝ)*(2*l.L^(1/5:ℝ))):=(gd _ _).symm
  _ <=E:=by{
apply w9.mpr;push_cast
have w1:(2*(l.R:ℝ)+1)<=3*l.L^(7/20:ℝ):=by
  have w2:(1:ℝ)<=l.L^(7/20:ℝ):=y9 hn (by norm_num)
  linarith only [hR_le,w2]
have u3:l.L^(7/20:ℝ)*l.L^(1/10:ℝ)*l.L^(1/5:ℝ)=l.L^(13/20:ℝ):=by rw[<-vh h7,<-vh h7];congr 1;norm_num
have hf:(2*(l.R:ℝ)+1)*(l.J_aux+1:ℝ)*(2*l.L^(1/5:ℝ))<=12*l.L^(13/20:ℝ):=by{
calc _ <=(3*l.L^(7/20:ℝ))*(2*l.L^(1/10:ℝ))*(2*l.L^(1/5:ℝ)):=
      ql (ql w1 h4 (by positivity) (by positivity)) zo (by positivity) (by positivity)
 _ = 12*l.L^(13/20:ℝ):=by rw[<-u3];ring}
have hm:=q5 hf v
have ht:(2*(l.R:ℝ)+1)*(l.k:ℝ)*((l.J_aux:ℝ)+1)*(2*l.L^(1/5:ℝ))=
   (l.k:ℝ)*((2*(l.R:ℝ)+1)*((l.J_aux:ℝ)+1)*(2*l.L^(1/5:ℝ))):=by ring
rw[ht];nlinarith only [hm,z,o,v]}}
 set Pcard:ℕ:=∏ i:Fin l.k,(l.P.pool i).card
 have hPcard_J2:(Pcard:ℝ)^(l.J_aux+2)<=E:=by{
calc (Pcard:ℝ)^(l.J_aux+2)
   <= (qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))^(l.J_aux+2):=qp (qf _) h5 _
  _ = qb (((l.J_aux+2:ℕ):ℝ)*(2*(l.k:ℝ)*l.L^(1/5:ℝ))):=(gd _ _).symm
  _ <=E:=by{
apply w9.mpr;push_cast
have c1:(l.J_aux:ℝ)+2<=3*l.L^(1/10:ℝ):=by
  have ug:(1:ℝ)<=l.L^(1/10:ℝ):=y9 hn (by norm_num)
  linarith only [h4,ug]
have hz:l.L^(1/10:ℝ)*l.L^(1/5:ℝ)=l.L^(3/10:ℝ):=by rw[<-vh h7];congr 1;norm_num
have hf:((l.J_aux:ℝ)+2)*l.L^(1/5:ℝ)<=3*l.L^(3/10:ℝ):=by
  calc _ <=(3*l.L^(1/10:ℝ))*l.L^(1/5:ℝ):=q7 c1 (by positivity)
   _ = 3*l.L^(3/10:ℝ):=by rw[w8,hz]
have ji:(l.k:ℝ)*(((l.J_aux:ℝ)+2)*l.L^(1/5:ℝ))<=(l.k:ℝ)*(3*l.L^(13/20:ℝ)):=
  q5 (hf.trans (by linarith only [h2])) v
have ht:((l.J_aux:ℝ)+2)*(2*(l.k:ℝ)*l.L^(1/5:ℝ))=
   2*((l.k:ℝ)*(((l.J_aux:ℝ)+2)*l.L^(1/5:ℝ))):=by ring
rw[ht];nlinarith only [ji,z,o,v]}}
 have h3:(Pcard:ℝ)<=E:=
  h5.trans (w9.mpr (by nlinarith only [hd,z,o,v]))
 have he:(pMax:ℝ)^l.k<=E:=by{
calc (pMax:ℝ)^l.k<=(qb (2*l.L^(1/5:ℝ)))^l.k:=qp (qf _) ha _
  _ = qb ((l.k:ℝ)*(2*l.L^(1/5:ℝ))):=(gd _ _).symm
  _ <=E:=w9.mpr (by nlinarith only [hd,z,o,v])}
 set dMax:ℕ:=pMax^(l.k*l.J_aux)
 have hr:(dMax:ℝ)<=E:=by{
dsimp[dMax];push_cast
calc (pMax:ℝ)^(l.k*l.J_aux)<=(qb (2*l.L^(1/5:ℝ)))^(l.k*l.J_aux):=qp (qf _) ha _
  _ = qb (((l.k*l.J_aux:ℕ):ℝ)*(2*l.L^(1/5:ℝ))):=(gd _ _).symm
  _ <=E:=by{
apply w9.mpr;push_cast;have hz:l.L^(1/10:ℝ)*l.L^(1/5:ℝ)=l.L^(3/10:ℝ):=(by rw[<-vh h7];congr 1;norm_num)
have hf:(l.J_aux:ℝ)*l.L^(1/5:ℝ)<=2*l.L^(3/10:ℝ):=by{
calc _ <=(2*l.L^(1/10:ℝ))*l.L^(1/5:ℝ):=
      q7 (by linarith only [h4]) (by positivity)
 _ = 2*l.L^(3/10:ℝ):=by rw[w8,hz]}
have ji:(l.k:ℝ)*((l.J_aux:ℝ)*l.L^(1/5:ℝ))<=(l.k:ℝ)*(2*l.L^(13/20:ℝ)):=
  q5 (hf.trans (by linarith only [h2])) v
have ht:(l.k:ℝ)*(l.J_aux:ℝ)*(2*l.L^(1/5:ℝ))=
   2*((l.k:ℝ)*((l.J_aux:ℝ)*l.L^(1/5:ℝ))):=by ring
rw[ht];nlinarith only [ji,z,o,v]}}
 have j2:((2*(l.J_aux+1):ℝ)^l.k)<=E:=by{
have v3:2*(l.J_aux+1:ℝ)<=qb (4*l.L^(1/10:ℝ)):=by linarith only [h4,dg (4*l.L^(1/10:ℝ))]
calc (2*(l.J_aux+1:ℝ))^l.k<=(qb (4*l.L^(1/10:ℝ)))^l.k:=
      qp (by positivity) v3 _
  _ = qb ((l.k:ℝ)*(4*l.L^(1/10:ℝ))):=(gd _ _).symm
  _ <=E:=w9.mpr (by nlinarith only [jb,z,o,v])}
 have hl:(((l.J_aux+1:ℝ))^l.k)<=E:=
  (qp (by positivity) (by linarith only [qf (α:=ℝ) l.J_aux]:(l.J_aux+1:ℝ)<=2*(l.J_aux+1:ℝ)) l.k).trans j2
 have js:((2:ℝ)^l.k)<=E:=
  (qp (by norm_num) (by linarith only [qf (α:=ℝ) l.J_aux]:(2:ℝ)<=2*(l.J_aux+1:ℝ)) l.k).trans j2
 set Lmax:ℕ:=⌊l.Y^(1/5:ℝ)⌋₊;set Dmax:ℕ:=⌊8*l.D*l.Y⌋₊+1
 have h6:(Lmax:ℝ)<=E:=
  (zu (by positivity)).trans ((qg b0 (by norm_num:(1/5:ℝ)<=1)).trans (by rw[za];exact uf))
 have ho:(Dmax:ℝ)<=9*E:=by
  dsimp[Dmax];push_cast;have vi:=zu (by positivity:(0:ℝ)<=8*l.D*l.Y)
  linarith only [vi,hb,ja]
 have hW1_E:((2*(16+⌊10*l.D*l.Y⌋₊+1)+1:ℕ):ℝ)<=55*E:=by
  push_cast;have vi:=zu (by positivity:(0:ℝ)<=10*l.D*l.Y)
  linarith only [vi,hb,ja]
 have hSrem_E:2*l.D*(4*l.Y)^2<=32*E^2:=by{
calc 2*l.D*(4*l.Y)^2=32*(l.D*l.Y)*l.Y:=by ring
  _ <=32*E*E:=ql (by linarith only [hb]) uf (by positivity) (by positivity)
  _ = 32*E^2:=by ring}
 have k2:1<=E^2:=gi ja;have hp:E^4<=E^8:=gg ja (by norm_num)
 have hBndMax_E:((4*((l.J_aux+1)^l.k*Lmax*(⌈((Lmax*Dmax:ℕ):ℝ)⌉₊+2)+2^l.k*((l.J_aux+1)^l.k*Pcard)^2*Pcard*(⌈((Dmax*pMax^l.k:ℕ):ℝ)⌉₊+2)):ℕ):ℝ)<=100*E^8:=by{
push_cast
have va:(⌈((Lmax:ℝ)*(Dmax:ℝ))⌉₊:ℝ)+2<=12*E^2:=by
  have hu:=cb (by positivity:(0:ℝ)<=(Lmax:ℝ)*(Dmax:ℝ))
  have hv:(Lmax:ℝ)*(Dmax:ℝ)<=E*(9*E):=ql h6 ho (qf _) h0.le;nlinarith only [hu,hv,k2]
have vc:(⌈((Dmax:ℝ)*(pMax:ℝ)^l.k)⌉₊:ℝ)+2<=12*E^2:=by{
have hu:=cb (by positivity:(0:ℝ)<=(Dmax:ℝ)*(pMax:ℝ)^l.k)
have hv:(Dmax:ℝ)*(pMax:ℝ)^l.k<=(9*E)*E:=ql ho he (by positivity) (by positivity)
nlinarith only [hu,hv,k2]}
have vt:((l.J_aux:ℝ)+1)^l.k*(Lmax:ℝ)*((⌈((Lmax:ℝ)*(Dmax:ℝ))⌉₊:ℝ)+2)<=12*E^4:=by
  calc _ <=(E*E)*(12*E^2):=ql (ql hl h6 (qf _) h0.le) va (by positivity) (by positivity)
   _ = 12*E^4:=by ring
have vu:(2:ℝ)^l.k*(((l.J_aux:ℝ)+1)^l.k*(Pcard:ℝ))^2*(Pcard:ℝ)*((⌈((Dmax:ℝ)*(pMax:ℝ)^l.k)⌉₊:ℝ)+2)<=12*E^8:=by{
have vs:(((l.J_aux:ℝ)+1)^l.k*(Pcard:ℝ))^2<=E^4:=
 (qp (by positivity) (ql hl h3 (qf _) h0.le) 2).trans_eq (by ring)
calc _ <=E*E^4*E*(12*E^2):=
      ql (ql (ql js vs (by positivity) h0.le) h3 (qf _) (by positivity))
       vc (by positivity) (by positivity)
 _ = 12*E^8:=by ring}
have hj:0<=E^8:=by positivity
linarith only [vt,vu,hp,hj]}
 have hBndG_E:((4*((l.J_aux+1)^l.k*Lmax*(⌈((Lmax*dMax:ℕ):ℝ)*4096⌉₊+2)+2^l.k*((l.J_aux+1)^l.k*Pcard)^2*Pcard*(⌈((dMax*pMax^l.k:ℕ):ℝ)*4096⌉₊+2)):ℕ):ℝ)<=400000*E^8:=by{
push_cast
have va:(⌈((Lmax:ℝ)*(dMax:ℝ))*4096⌉₊:ℝ)+2<=4100*E^2:=by
  have hu:=cb (by positivity:(0:ℝ)<=(Lmax:ℝ)*(dMax:ℝ)*4096)
  have hv:(Lmax:ℝ)*(dMax:ℝ)<=E*E:=ql h6 hr (qf _) h0.le;nlinarith only [hu,hv,k2]
have vc:(⌈((dMax:ℝ)*(pMax:ℝ)^l.k)*4096⌉₊:ℝ)+2<=4100*E^2:=by{
have hu:=cb (by positivity:(0:ℝ)<=(dMax:ℝ)*(pMax:ℝ)^l.k*4096)
have hv:(dMax:ℝ)*(pMax:ℝ)^l.k<=E*E:=ql hr he (by positivity) (by positivity)
nlinarith only [hu,hv,k2]}
have vt:((l.J_aux:ℝ)+1)^l.k*(Lmax:ℝ)*((⌈((Lmax:ℝ)*(dMax:ℝ))*4096⌉₊:ℝ)+2)<=4100*E^4:=by
  calc _ <=(E*E)*(4100*E^2):=ql (ql hl h6 (qf _) h0.le) va (by positivity) (by positivity)
   _ = 4100*E^4:=by ring
have vu:(2:ℝ)^l.k*(((l.J_aux:ℝ)+1)^l.k*(Pcard:ℝ))^2*(Pcard:ℝ)*((⌈((dMax:ℝ)*(pMax:ℝ)^l.k)*4096⌉₊:ℝ)+2)<=4100*E^8:=by{
have vs:(((l.J_aux:ℝ)+1)^l.k*(Pcard:ℝ))^2<=E^4:=
 (qp (by positivity) (ql hl h3 (qf _) h0.le) 2).trans_eq (by ring)
calc _ <=E*E^4*E*(4100*E^2):=
      ql (ql (ql js vs (by positivity) h0.le) h3 (qf _) (by positivity))
       vc (by positivity) (by positivity)
 _ = 4100*E^8:=by ring}
have hj:0<=E^8:=by positivity
linarith only [vt,vu,hp,hj]}
 have ab:=qm0 l u1 hE0 a0 h9 hκ_E hL_exp10 h4 hR_le hq h5 hsub_env
 exact
  { h10DY_N3:=h10DY_N3,hWbd_N3:=hWbd_N3,hx_inv10:=hx_inv10,hx_inv_half:=hx_inv_half,
    h1_N3_le:=h1_N3_le,hWbd_E:=hWbd_E,hR_E:=hR_E,hVinv_E:=hVinv_E,hκ_E:=hκ_E,
    hSmax_br_E:=hSmax_br_E,hPcard_J2:=hPcard_J2,hW1_E:=hW1_E,hSrem_E:=hSrem_E,
    hBndMax_E:=hBndMax_E,hBndG_E:=hBndG_E,hWtot_E:=ab.1,hL2RE_le:=ab.2 }
private lemma qnf (l:Mod8bDynCfg) (G:Mod8bGrid) (x_ag δ0:ℝ)
  {pMax:ℕ} {C_rem C_br E0 A_pos sup_f lamMin:ℝ}
  (hv:2<=l.L) (hE0:0<=E0) (js:0<=A_pos) (u1:0<=sup_f)
  (h5:0< C_rem) (h0:0< C_br) (h4:0< δ0) (up:1<=l.L^l.A0)
  (w1:1<=l.Y) (vi:1<=l.D)
  (k2:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i)
  (hb:G=q65 x_ag δ0) (hq:16<=x_ag)
  (hL_exp10:l.L<=qb (l.L^(1/10:ℝ)))
  (jt:(l.J_aux+1:ℝ)<=2*l.L^(1/10:ℝ))
  (hR_le:(l.R:ℝ)<=l.L^(7/20:ℝ))
  (ht:l.D*l.Y<=qb (7*(l.k:ℝ)*l.L^(3/10:ℝ)))
  (hm:((q1c l:ℕ):ℝ)<=qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)))
  (hf:(pMax:ℝ)<=qb (2*l.L^(1/5:ℝ)))
  (ha:((∏ i:Fin l.k,(l.P.pool i).card:ℕ):ℝ)<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (hsup2_LA3:2*sup_f^2*(1+88*l.L^l.A0*(l.L^l.A0)^2)<=qb (l.L^(7/10:ℝ)))
  (hsub_env:(100*(l.k:ℝ)+40*(E0+4)+20*(max l.A0 0+2)+400)*l.L^(13/20:ℝ)<=l.L^(7/10:ℝ))
  (hconst_env:((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(1+l.L^A_pos)*l.L<=qb (l.L^(7/10:ℝ)))
  (hBad_le:270*(2*(((l.J_aux+1)^l.k:ℕ):ℝ)*(⌊l.Y^(1/5:ℝ)⌋₊:ℝ)*l.Y^(-(7/10:ℝ))+(2^l.k:ℝ)*200*(((l.J_aux+1)^l.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin))<=(1/8:ℝ)*l.L^(-A_pos-1)/(2*sup_f^2*(1+88*l.L^l.A0*(l.L^l.A0)^2)+1))
  (hxag_beat:qb (20*l.L^(7/10:ℝ))<=x_ag^(δ0/1000)) :
  let c:=δ0/100;let h1:=x_ag^(-(c/5));let h3:=x_ag^(-(c/10));let Dmax:ℕ:=⌊8*l.D*l.Y⌋₊+1;let Lmax:ℕ:=⌊l.Y^(1/5:ℝ)⌋₊;let Pcard:ℕ:=∏ i:Fin l.k,(l.P.pool i).card;let BndMax:ℕ:=4*((l.J_aux+1)^l.k*Lmax*(⌈((Lmax*Dmax:ℕ):ℝ)⌉₊+2)+2^l.k*((l.J_aux+1)^l.k*Pcard)^2*Pcard*(⌈((Dmax*pMax^l.k:ℕ):ℝ)⌉₊+2));let BadMeas:ℝ:=2*(((l.J_aux+1)^l.k:ℕ):ℝ)*(Lmax:ℝ)*l.Y^(-(7/10:ℝ))+(2^l.k:ℝ)*200*(((l.J_aux+1)^l.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin);let Smax_rem:ℝ:=2*l.D*(4*l.Y)^2;let W1max:ℕ:=16+⌊10*l.D*l.Y⌋₊+1;let Wbd:ℕ:=q1c l;let dMax:ℕ:=pMax^(l.k*l.J_aux);let BndG:ℕ:=4*((l.J_aux+1)^l.k*Lmax*(⌈((Lmax*dMax:ℕ):ℝ)*4096⌉₊+2)+2^l.k*((l.J_aux+1)^l.k*Pcard)^2*Pcard*(⌈((dMax*pMax^l.k:ℕ):ℝ)*4096⌉₊+2));let Smax_br:ℝ:=(pMax:ℝ)^((2*l.R+1)*l.k*(l.J_aux+1));let Wtot:ℝ:=((((2*Wbd+1:ℕ):ℝ)^2*(Pcard:ℝ)^(l.J_aux+1))^(2*l.R+1))*(l.κ_J*(1/l.V_tot)^(2*l.R))*((1+8*(l.L^l.A0)^3)^(2*l.R))
  10*l.D*l.Y/(G.N3:ℝ)<=1/16/\
  (Wbd:ℝ)/(G.N3:ℝ)<=1/64/\
  2*sup_f^2*(1+88*l.L^l.A0*(l.L^l.A0)^2)*(270*BadMeas+810*((BndMax:ℝ)/(G.N3:ℝ))+8*C_rem*l.κ_J*(1/l.V_tot)*(Pcard:ℝ)^(l.J_aux+2)*((2*W1max+1:ℕ):ℝ)*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_rem^3*(Smax_rem^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10))))<=(1/4:ℝ)*l.L^(-A_pos-1)/\
  Wtot*(30*((2*l.R+1:ℝ)*(11000*(Wbd:ℝ)*(1/(G.N1:ℝ)+1/(G.N2:ℝ)+1/(G.N3:ℝ))+(BndG:ℝ)/(G.N3:ℝ)))+8*C_br*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_br^3*(Smax_br^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10))))<=1*l.L^(-(2*(l.R:ℝ))*(E0+4)):=by
 intro c h1 h3 Dmax Lmax Pcard BndMax BadMeas Smax_rem W1max Wbd dMax BndG Smax_br Wtot
 have v:=qmk l G x_ag δ0 (pMax:=pMax) (C_rem:=C_rem) (C_br:=C_br)
  (E0:=E0) (A_pos:=A_pos) hv hE0 js h5 h0 h4 up w1 vi k2 hb hq
  hL_exp10 jt hR_le ht hm hf ha hsub_env hconst_env hxag_beat
 have ug:=qbz hq h4;rw[<-hb] at ug
 rcases ug with ⟨_,_,_,_,hsumN,hNprod_h,hNprod_x⟩
 have z:0< l.L:=by linarith only [hv]
 set E:ℝ:=qb (l.L^(7/10:ℝ));have h8:1<=E:=tf (by positivity)
 have o:0< E:=z1 _;have h6:((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(1+l.L^A_pos)*l.L<=E:=hconst_env
 have hn:2*sup_f^2*(1+88*l.L^l.A0*(l.L^l.A0)^2)*(270*BadMeas+810*((BndMax:ℝ)/(G.N3:ℝ))+8*C_rem*l.κ_J*(1/l.V_tot)*(Pcard:ℝ)^(l.J_aux+2)*((2*W1max+1:ℕ):ℝ)*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_rem^3*(Smax_rem^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10))))<=(1/4:ℝ)*l.L^(-A_pos-1):=by{
set Pref:=2*sup_f^2*(1+88*l.L^l.A0*(l.L^l.A0)^2);have h2:0<=Pref:=by positivity
have hy:Pref*(270*BadMeas)<=(1/8:ℝ)*l.L^(-A_pos-1):=by
 calc Pref*(270*BadMeas)<=(Pref+1)*((1/8:ℝ)*l.L^(-A_pos-1)/(Pref+1)):=
       ql (by linarith only) hBad_le (by positivity) (by linarith only [h2])
  _ = (1/8:ℝ)*l.L^(-A_pos-1):=by field_simp [(by linarith only [h2]:Pref+1≠0)]
have hz:810*((BndMax:ℝ)/(G.N3:ℝ))<=81000*(E^12)⁻¹:=by
 rw[z7,<-de]
 calc 810*((BndMax:ℝ)*(1/(G.N3:ℝ)))<=810*((100*E^8)*(E^20)⁻¹):=
       q5 (ql v.hBndMax_E v.h1_N3_le (by positivity) (by positivity)) (by norm_num)
  _ = 81000*(E^12)⁻¹:=by field_simp [o.ne'];ring
have he:((G.N1*G.N2*G.N3:ℕ):ℝ)*(Smax_rem^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))<=160000*E^4*(E^20)⁻¹:=by{
rw[sb]
have hA:((G.N1*G.N2*G.N3:ℕ):ℝ)*(Smax_rem^2*x_ag^(-c))<=153*1024*E^4*(E^20)⁻¹:=by{
have k1:Smax_rem^2<=1024*E^4:=(qp (by positivity) v.hSrem_E 2).trans_eq (by ring)
calc _ <=(153*x_ag^(c/2))*(1024*E^4*x_ag^(-c)):=
      ql hNprod_x (q7 k1 (by positivity)) (by positivity) (by positivity)
    _ = 153*1024*E^4*(x_ag^(c/2)*x_ag^(-c)):=by ring
    _ <=153*1024*E^4*(E^20)⁻¹:=q5 v.hx_inv_half (by positivity)}
have hB:((G.N1*G.N2*G.N3:ℕ):ℝ)*(h1^2*h3*x_ag^(-(c/10)))<=153*E^4*(E^20)⁻¹:=by
 have vt:1<=E^4:=gi h8
 calc _ = (((G.N1*G.N2*G.N3:ℕ):ℝ)*(h1^2*h3))*x_ag^(-(c/10)):=by ring
     _ <=153*(E^20)⁻¹:=ql hNprod_h v.hx_inv10 (by positivity) (by norm_num)
     _ <=153*E^4*(E^20)⁻¹:=by nlinarith only [vt,fl.mpr (gj o.le 20)]
have kd:0<=E^4*(E^20)⁻¹:=(by positivity);linarith only [hA,hB,kd]}
have j0:8*C_rem*l.κ_J*(1/l.V_tot)*(Pcard:ℝ)^(l.J_aux+2)*((2*W1max+1:ℕ):ℝ)*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_rem^3*(Smax_rem^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))<=3*((10:ℝ)^(12:ℕ))*C_rem*(E^6)⁻¹:=by{
have w0:Smax_rem^3<=32768*E^6:=(qp (by positivity) v.hSrem_E 3).trans_eq (by ring)
calc _ = (8*C_rem*l.κ_J*(1/l.V_tot)*(Pcard:ℝ)^(l.J_aux+2)*((2*W1max+1:ℕ):ℝ)*Smax_rem^3)*
       (((G.N1*G.N2*G.N3:ℕ):ℝ)*(Smax_rem^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))):=by ring
 _ <=(8*C_rem*E*E*E*(55*E)*(32768*E^6))*(160000*E^4*(E^20)⁻¹):=ql
       (ql (ql (ql (ql (q5 v.hκ_E (by positivity))
           v.hVinv_E (by have:=l.V_tot_pos;positivity) (by positivity)) v.hPcard_J2 (by positivity) (by positivity))
           v.hW1_E (qf _) (by positivity)) w0 (by positivity) (by positivity))
       he (by positivity) (by positivity)
 _ = (8*55*32768*160000:ℝ)*C_rem*(E^6)⁻¹:=by field_simp [o.ne']
 _ <=3*((10:ℝ)^(12:ℕ))*C_rem*(E^6)⁻¹:=by{
have h7:0<=C_rem*(E^6)⁻¹:=(by positivity);nlinarith only [h7]}}
have hd:(E^12)⁻¹<=(E^6)⁻¹:=inv_anti₀ (n8 o 6) (gg h8 (by norm_num))
have hl:Pref*(810*((BndMax:ℝ)/(G.N3:ℝ))+8*C_rem*l.κ_J*(1/l.V_tot)*(Pcard:ℝ)^(l.J_aux+2)*((2*W1max+1:ℕ):ℝ)*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_rem^3*(Smax_rem^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10))))<=(1/8:ℝ)*l.L^(-A_pos-1):=by{
have hp:810*((BndMax:ℝ)/(G.N3:ℝ))+8*C_rem*l.κ_J*(1/l.V_tot)*(Pcard:ℝ)^(l.J_aux+2)*((2*W1max+1:ℕ):ℝ)*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_rem^3*(Smax_rem^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))<=3*((10:ℝ)^(12:ℕ))*(1+C_rem)*(E^6)⁻¹:=by
 have h7:0<=(E^6)⁻¹:=(by positivity);nlinarith only [hz,j0,hd,h7]
have hw:l.L^(A_pos+1)<=(1+l.L^A_pos)*l.L:=by rw[vh z,za];nlinarith only [z]
have h9:24*((10:ℝ)^(12:ℕ))*(1+C_rem)*l.L^(A_pos+1)<=E^5:=by{
have hj:0<=l.L^A_pos:=vg z.le A_pos
have ja:24*((10:ℝ)^(12:ℕ))*(1+C_rem)*l.L^(A_pos+1)<=24*(((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(1+l.L^A_pos)*l.L):=by{
have ji:1+C_rem<=1+C_rem+C_br:=by linarith only [h0]
have v1:(1+C_rem)*l.L^(A_pos+1)<=(1+C_rem+C_br)*((1+l.L^A_pos)*l.L):=
 ql ji hw (by positivity) (by linarith only [h5,h0])
have ho:0<=(1+C_rem+C_br)*((1+l.L^A_pos)*l.L):=(by positivity);nlinarith only [v1,ho]}
have v3:(24:ℝ)<=E^4:=by{
have uv:(1:ℝ)<=(1+C_rem+C_br)*(1+l.L^A_pos):=by nlinarith only [h5,h0,hj]
have uf:(24:ℝ)<=E:=by
 have jb:(24:ℝ)<=((10:ℝ)^(13:ℕ)):=(by norm_num);exact (by nlinarith only [uv,jb,hv]:(24:ℝ)<=_).trans h6
exact uf.trans (le_self_pow₀ h8 (by norm_num))}
calc _ <=24*E:=ja.trans (q5 h6 (by norm_num))
    _ <=E^4*E:=q7 v3 o.le
    _ = E^5:=by ring}
calc Pref*_ <=E*(3*((10:ℝ)^(12:ℕ))*(1+C_rem)*(E^6)⁻¹):=
      ql hsup2_LA3 hp (by have:=l.κ_J_pos;have:=l.V_tot_pos;positivity) o.le
 _ = 3*((10:ℝ)^(12:ℕ))*(1+C_rem)/E^5:=by field_simp [o.ne']
 _ <=(1/8:ℝ)*l.L^(-A_pos-1):=by{
rw[show -A_pos-1=-(A_pos+1) by ring,z8 z.le,<-z7,
 gs (n8 o 5) (by positivity)]
linarith only [h9]}}
calc Pref*(270*BadMeas+810*((BndMax:ℝ)/(G.N3:ℝ))+_)
  = Pref*(270*BadMeas)+Pref*(810*((BndMax:ℝ)/(G.N3:ℝ))+_):=by ring
 _ <=(1/8:ℝ)*l.L^(-A_pos-1)+(1/8:ℝ)*l.L^(-A_pos-1):=zb hy hl
 _ = (1/4:ℝ)*l.L^(-A_pos-1):=by ring}
 have j2:Wtot*(30*((2*l.R+1:ℝ)*(11000*(Wbd:ℝ)*(1/(G.N1:ℝ)+1/(G.N2:ℝ)+1/(G.N3:ℝ))+(BndG:ℝ)/(G.N3:ℝ)))+8*C_br*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_br^3*(Smax_br^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10))))<=1*l.L^(-(2*(l.R:ℝ))*(E0+4)):=by{
have vu:30*((2*l.R+1:ℝ)*(11000*(Wbd:ℝ)*(1/(G.N1:ℝ)+1/(G.N2:ℝ)+1/(G.N3:ℝ))+(BndG:ℝ)/(G.N3:ℝ)))<=4*((10:ℝ)^(7:ℕ))*(E^11)⁻¹:=by{
have hr:(2*(l.R:ℝ)+1)<=3*E:=by linarith only [v.hR_E,h8]
have j1:11000*(Wbd:ℝ)*(1/(G.N1:ℝ)+1/(G.N2:ℝ)+1/(G.N3:ℝ))<=33000*E^8*(E^20)⁻¹:=by{
have hi:E<=E^8:=le_self_pow₀ h8 (by norm_num)
calc _ <=11000*E*(3*(E^20)⁻¹):=
      ql (by linarith only [v.hWbd_E]) (hsumN.trans (q5 v.hx_inv10 (by norm_num)))
          (by positivity) (by positivity)
    _ = 33000*E*(E^20)⁻¹:=by ring
    _ <=33000*E^8*(E^20)⁻¹:=by nlinarith only [hi,fl.mpr (gj o.le 20)]}
have vc:(BndG:ℝ)/(G.N3:ℝ)<=400000*E^8*(E^20)⁻¹:=by
 rw[z7,<-de];exact ql v.hBndG_E v.h1_N3_le (by positivity) (by positivity)
calc _ <=30*((3*E)*(433000*E^8*(E^20)⁻¹)):=
      q5 (ql hr (by linarith only [j1,vc]) (by positivity) (by positivity)) (by norm_num)
 _ = 38970000*(E^11)⁻¹:=by field_simp [o.ne'];ring
 _ <=4*((10:ℝ)^(7:ℕ))*(E^11)⁻¹:=by{
have h7:0<=(E^11)⁻¹:=(by positivity);nlinarith only [h7]}}
have vw:8*C_br*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_br^3*(Smax_br^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))<=3000*C_br*(E^15)⁻¹:=by{
have k0:((G.N1*G.N2*G.N3:ℕ):ℝ)*(Smax_br^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))<=306*E^2*(E^20)⁻¹:=by{
rw[sb]
have hA:((G.N1*G.N2*G.N3:ℕ):ℝ)*(Smax_br^2*x_ag^(-c))<=153*E^2*(E^20)⁻¹:=by{
have k1:Smax_br^2<=E^2:=qp (by positivity) v.hSmax_br_E 2
calc _ <=(153*x_ag^(c/2))*(E^2*x_ag^(-c)):=
      ql hNprod_x (q7 k1 (by positivity)) (by positivity) (by positivity)
 _ = 153*E^2*(x_ag^(c/2)*x_ag^(-c)):=by ring
 _ <=153*E^2*(E^20)⁻¹:=q5 v.hx_inv_half (by positivity)}
have hB:((G.N1*G.N2*G.N3:ℕ):ℝ)*(h1^2*h3*x_ag^(-(c/10)))<=153*E^2*(E^20)⁻¹:=by{
have vs:1<=E^2:=gi h8
calc _ = (((G.N1*G.N2*G.N3:ℕ):ℝ)*(h1^2*h3))*x_ag^(-(c/10)):=by ring
 _ <=153*(E^20)⁻¹:=ql hNprod_h v.hx_inv10 (by positivity) (by norm_num)
 _ <=153*E^2*(E^20)⁻¹:=by nlinarith only [vs,fl.mpr (gj o.le 20)]}
linarith only [hA,hB]}
calc _ = (8*C_br*Smax_br^3)*(((G.N1*G.N2*G.N3:ℕ):ℝ)*(Smax_br^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))):=by ring
 _ <=(8*C_br*E^3)*(306*E^2*(E^20)⁻¹):=
      ql (q5 (qp (by positivity) v.hSmax_br_E 3) (by positivity))
       k0 (by positivity) (by positivity)
 _ = 2448*C_br*(E^15)⁻¹:=by field_simp [o.ne'];ring
 _ <=3000*C_br*(E^15)⁻¹:=by{
have h7:0<=C_br*(E^15)⁻¹:=(by positivity);nlinarith only [h7]}}
have hg:(E^15)⁻¹<=(E^11)⁻¹:=inv_anti₀ (n8 o 11) (gg h8 (by norm_num))
have hp:30*((2*l.R+1:ℝ)*(11000*(Wbd:ℝ)*(1/(G.N1:ℝ)+1/(G.N2:ℝ)+1/(G.N3:ℝ))+(BndG:ℝ)/(G.N3:ℝ)))+8*C_br*((G.N1*G.N2*G.N3:ℕ):ℝ)*Smax_br^3*(Smax_br^2*x_ag^(-c)+h1^2*h3*x_ag^(-(c/10)))<=4*((10:ℝ)^(7:ℕ))*(1+C_br)*(E^11)⁻¹:=by
 have h7:0<=(E^11)⁻¹:=(by positivity);have u3:0<=C_br:=h0.le;nlinarith only [vu,vw,hg,h7,u3]
have hu:4*((10:ℝ)^(7:ℕ))*(1+C_br)<=E^6:=by{
have hj:0<=l.L^A_pos:=vg z.le A_pos
have ja:4*((10:ℝ)^(7:ℕ))*(1+C_br)<=E:=by
 have ji:1+C_br<=(1+C_rem+C_br)*(1+l.L^A_pos)*l.L:=by{
have hA:(1:ℝ)<=(1+l.L^A_pos)*l.L:=(by nlinarith only [hj,hv]);nlinarith only [h5,h0,hA]}
 have jb:4*((10:ℝ)^(7:ℕ))<=((10:ℝ)^(13:ℕ)):=(by norm_num);exact (by nlinarith only [ji,jb,h0]:4*((10:ℝ)^(7:ℕ))*(1+C_br)<=_).trans h6
exact ja.trans (le_self_pow₀ h8 (by norm_num))}
rw[zf,show -(2*(l.R:ℝ))*(E0+4)=-((2*(l.R:ℝ))*(E0+4)) by ring,
 z8 z.le,<-de]
calc Wtot*_ <=E^4*(4*((10:ℝ)^(7:ℕ))*(1+C_br)*(E^11)⁻¹):=
      ql v.hWtot_E hp (by positivity) (by positivity)
 _ = 4*((10:ℝ)^(7:ℕ))*(1+C_br)/E^7:=by field_simp [o.ne']
 _ <=E^6/E^7:=qm hu (by positivity)
 _ = 1/E:=by field_simp [o.ne']
 _ <=1/l.L^((2*(l.R:ℝ))*(E0+4)):=gh (wx z _) v.hL2RE_le}
 exact ⟨v.h10DY_N3,v.hWbd_N3,hn,j2⟩
private structure Mod8bSec6Asym (k Ch:ℕ)
  (δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat L:ℝ):Prop where
 hL64:64<=L
 hδL:2<=δ0*L
 hL10_ge4:4<=L^(1/10:ℝ)
 hY_big:16*L^(5*A0)+16*(Ch:ℝ)+4<=qb (5*L^(1/10:ℝ))
 hZ_cut:4*((k:ℝ)+1)*L^(1/5:ℝ)<=L^(3/10:ℝ)
 hY_log:8*(k:ℝ)*L^(1/5:ℝ)<=L
 hD_cnt:(4*(k:ℝ)+2)*L^(3/10:ℝ)<=L
 hR_le:(56*(k:ℝ)+36)*L^(3/10:ℝ)<=L^(7/20:ℝ)
 hM0_le:2*(k:ℝ)*L^(7/20:ℝ)<=L^(2/5:ℝ)
 hnB_le:4*(k:ℝ)*L^(7/20:ℝ)<=L
 hWbd_pref:82032*L^(7/20:ℝ)<=qb (2*L^(3/10:ℝ))
 hsmall_q:8*L^(2:ℝ)<=qb ((1/4:ℝ)*L^(1/10:ℝ))
 hsup_le:max C_alpha 1*L^C_beta<=L^(2*C_exp)
 hCrude:(768:ℝ)^k*1513*L^((2/5:ℝ)*(k:ℝ)+3*A0)<=L^c_crude
 hU1:18*((10:ℝ)^(18:ℕ))*(8:ℝ)^k*C_hat*L^(1:ℝ)<=L^(2:ℝ)
 hU2:6*(k:ℝ)*8*1513*L^(3*A0+E0+5)<=qb ((1/2:ℝ)*L^(1/10:ℝ))
 hR1a:(2*9*(16:ℝ)^k*(24:ℝ)^k*17*(24:ℝ)^k*17*(8:ℝ)^k)*L^(2/5+2*(E0+5))<=L^((k:ℝ)/10)
 hR1b:(2*9*(16:ℝ)^k*(24:ℝ)^k*17*(24:ℝ)^k*17*(8:ℝ)^k)*L^((2/5:ℝ)*(k:ℝ)+2*(E0+5))<=qb ((1/8:ℝ)*L^(1/10:ℝ))
 hM1:(9*(16:ℝ)^k*(24:ℝ)^k*1496*(24:ℝ)^k*69696*(8:ℝ)^k*3)*L^((2/5:ℝ)*(k:ℝ)+6*A0+2*(E0+5))<=qb ((1/2:ℝ)*L^(1/10:ℝ))
 hκ_dom:40*(2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5)))*L^(1/20:ℝ)<=L^(1/10:ℝ)
 hL_exp10:L^(1:ℝ)<=qb (L^(1/10:ℝ))
 hsup2_LA3:2*(max C_alpha 1)^2*89*L^(2*C_beta+3*A0)<=qb (L^(7/10:ℝ))
 hsub_env:(100*(k:ℝ)+40*(E0+4)+20*(max A0 0+2)+400)*L^(13/20:ℝ)<=L^(7/10:ℝ)
 hconst_env:2*((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*L^(A_pos+1)<=qb (L^(7/10:ℝ))
 hBad_le:8*270*(4*(2:ℝ)^k+200*(8:ℝ)^k)*(178*(max C_alpha 1)^2+1)*L^((k:ℝ)/5+2*C_beta+3*A0+A_pos+1)<=qb ((1/12:ℝ)*L^(1/10:ℝ))
 hxag_beat:(40000/δ0)*L^(7/10:ℝ)<=L^(1:ℝ)
 hRecon:((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+(max C_alpha 1)^2)*((10:ℝ)^(9:ℕ))*L^(2*C_beta+3*A0+6+A_pos)<=qb ((1/2:ℝ)*L^(1/10:ℝ))
private lemma qne {k Ch:ℕ}
  {δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat:ℝ}
  (hi:0< δ0) (hd:0<=C_beta) (hj:0<=A_pos) (hb:C_beta<2*C_exp)
  (hE0:0<=E0) (ja:0<=A0) (hf:(2/5:ℝ)*(k:ℝ)+3*A0< c_crude)
  (z:2/5+2*(E0+5)<(k:ℝ)/10)
  (ji:0< C_rem) (jt:0< C_br) (jb:0<=C_hat) :
  ∃ L0:ℝ,64<=L0/\∀ L:ℝ,L0<=L->Mod8bSec6Asym k Ch δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat L:=by
 obtain ⟨L1,_,h1⟩:=q3t (C:=20+16*(Ch:ℝ)) (α:=5*A0) (c:=5) (β:=1/10)
  (by positivity) (by norm_num) (by norm_num)
 obtain ⟨L2,_,h2⟩:=q3h (C:=4*((k:ℝ)+1)) (α1:=1/5) (α2:=3/10)
  (by positivity) (by norm_num)
 obtain ⟨L3,_,h3⟩:=q3h (C:=8*(k:ℝ)) (α1:=1/5) (α2:=1)
  (by positivity) (by norm_num)
 obtain ⟨L4,_,h4⟩:=q3h (C:=4*(k:ℝ)+2) (α1:=3/10) (α2:=1)
  (by positivity) (by norm_num)
 obtain ⟨L5,_,h5⟩:=q3h (C:=56*(k:ℝ)+36) (α1:=3/10) (α2:=7/20)
  (by positivity) (by norm_num)
 obtain ⟨L6,_,h6⟩:=q3h (C:=2*(k:ℝ)) (α1:=7/20) (α2:=2/5)
  (by positivity) (by norm_num)
 obtain ⟨L7,_,h7⟩:=q3h (C:=4*(k:ℝ)) (α1:=7/20) (α2:=1)
  (by positivity) (by norm_num)
 obtain ⟨L8,_,h8⟩:=q3t (C:=82032) (α:=7/20) (c:=2) (β:=3/10)
  (by norm_num) (by norm_num) (by norm_num)
 obtain ⟨L9,_,h9⟩:=q3t (C:=8) (α:=2) (c:=1/4) (β:=1/10)
  (by norm_num) (by norm_num) (by norm_num)
 obtain ⟨L10,_,hm⟩:=q3h (C:=max C_alpha 1) (α1:=C_beta) (α2:=2*C_exp)
  (by positivity) hb
 obtain ⟨L11,_,hn⟩:=q3h (C:=(768:ℝ)^k*1513)
  (α1:=(2/5:ℝ)*(k:ℝ)+3*A0) (α2:=c_crude) (by positivity) hf
 obtain ⟨L12,_,ho⟩:=q3h
  (C:=18*((10:ℝ)^(18:ℕ))*(8:ℝ)^k*C_hat) (α1:=1) (α2:=2) (by positivity) (by norm_num)
 obtain ⟨L13,_,hp⟩:=q3t (C:=6*(k:ℝ)*8*1513)
  (α:=3*A0+E0+5) (c:=1/2) (β:=1/10) (by positivity) (by norm_num) (by norm_num)
 obtain ⟨L14,_,hq⟩:=q3h
  (C:=2*9*(16:ℝ)^k*(24:ℝ)^k*17*(24:ℝ)^k*17*(8:ℝ)^k)
  (α1:=2/5+2*(E0+5)) (α2:=(k:ℝ)/10) (by positivity) z
 obtain ⟨L15,_,hr⟩:=q3t
  (C:=2*9*(16:ℝ)^k*(24:ℝ)^k*17*(24:ℝ)^k*17*(8:ℝ)^k)
  (α:=(2/5:ℝ)*(k:ℝ)+2*(E0+5)) (c:=1/8) (β:=1/10)
  (by positivity) (by norm_num) (by norm_num)
 obtain ⟨L16,_,ht⟩:=q3t
  (C:=9*(16:ℝ)^k*(24:ℝ)^k*1496*(24:ℝ)^k*69696*(8:ℝ)^k*3)
  (α:=(2/5:ℝ)*(k:ℝ)+6*A0+2*(E0+5)) (c:=1/2) (β:=1/10)
  (by positivity) (by norm_num) (by norm_num)
 have hl:0<=c_crude:=c9 (by positivity) hf.le
 obtain ⟨L17,_,hu⟩:=q3h
  (C:=40*(2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5))))
  (α1:=1/20) (α2:=1/10) (by positivity) (by norm_num)
 obtain ⟨L18,_,hv⟩:=q3t (C:=1) (α:=1) (c:=1) (β:=1/10)
  (by norm_num) (by norm_num) (by norm_num)
 obtain ⟨L19,_,hw⟩:=q3t (C:=2*(max C_alpha 1)^2*89)
  (α:=2*C_beta+3*A0) (c:=1) (β:=7/10) (by positivity) (by norm_num) (by norm_num)
 obtain ⟨L20,_,hy⟩:=q3h
  (C:=100*(k:ℝ)+40*(E0+4)+20*(max A0 0+2)+400)
  (α1:=13/20) (α2:=7/10) (by positivity) (by norm_num)
 obtain ⟨L21,_,hz⟩:=q3t
  (C:=2*((10:ℝ)^(13:ℕ))*(1+C_rem+C_br))
  (α:=A_pos+1) (c:=1) (β:=7/10) (by positivity) (by norm_num) (by norm_num)
 obtain ⟨L22,_,j0⟩:=q3t
  (C:=8*270*(4*(2:ℝ)^k+200*(8:ℝ)^k)*(178*(max C_alpha 1)^2+1))
  (α:=(k:ℝ)/5+2*C_beta+3*A0+A_pos+1) (c:=1/12) (β:=1/10)
  (by positivity) (by norm_num) (by norm_num)
 obtain ⟨L23,_,j1⟩:=q3h (C:=40000/δ0) (α1:=7/10) (α2:=1)
  (by positivity) (by norm_num)
 obtain ⟨L24,_,j2⟩:=q3t
  (C:=((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+(max C_alpha 1)^2)*((10:ℝ)^(9:ℕ)))
  (α:=2*C_beta+3*A0+6+A_pos) (c:=1/2) (β:=1/10)
  (by positivity) (by norm_num) (by norm_num)
 let B0:ℝ:=max (max 1048576 (2/δ0)) (max (max (max L1 L2) (max L3 L4)) (max (max L5 L6) (max L7 L8)));let B1:ℝ:=max (max (max L9 L10) (max L11 L12)) (max (max L13 L14) (max L15 L16));let B2:ℝ:=max (max (max L17 L18) (max L19 L20)) (max (max L21 L22) (max L23 L24));let L0:ℝ:=max B0 (max B1 B2);have ha:1048576<=B0:=(vk _ _).trans (vk _ _);refine ⟨L0,c9 (by norm_num) (ha.trans (vk _ _)),fun L hL=>?_⟩
 have i:B0<=L:=(vk _ _).trans hL;have l:B1<=L:=((vk _ _).trans (vf _ _)).trans hL;have o:B2<=L:=((vf _ _).trans (vf _ _)).trans hL;have hL64:64<=L:=c9 (by norm_num) (ha.trans i)
 have js:1<=L:=by linarith only [hL64]
 have v:(1048576:ℝ)<=L:=ha.trans i
 have hL10_ge4:4<=L^(1/10:ℝ):=by{
have h4:(4:ℝ)=(1048576:ℝ)^(1/10:ℝ):=by
  have hg:(4:ℝ)^(10:ℕ)=1048576:=(by norm_num);rw[<-hg,<-qq,<-z3 (by norm_num)];norm_num
rw[h4];exact z2 (by norm_num) v (by norm_num)}
 have hδL:2<=δ0*L:=by
  have h0:2/δ0<=L:=((vf _ _).trans (vk _ _)).trans i;exact (div_le_iff₀' hi).mp h0
 have he:1<=L^(5*A0):=y9 js (by linarith only [ja])
 have hY_big:16*L^(5*A0)+16*(Ch:ℝ)+4<=qb (5*L^(1/10:ℝ)):=by{
have h0:=h1 L (((((vk _ _).trans (vk _ _)).trans (vk _ _)).trans (vf _ _)).trans i)
calc 16*L^(5*A0)+16*(Ch:ℝ)+4
   <= (20+16*(Ch:ℝ))*L^(5*A0):=by nlinarith only [he,qf (α:=ℝ) Ch]
  _ <=qb (5*L^(1/10:ℝ)):=h0}
 exact
  { hL64:=hL64
    hδL:=hδL
    hL10_ge4:=hL10_ge4
    hY_big:=hY_big
    hZ_cut:=h2 L (((((vf _ _).trans (vk _ _)).trans (vk _ _)).trans (vf _ _)).trans i)
    hY_log:=by simpa only [za] using h3 L (((((vk _ _).trans (vf _ _)).trans (vk _ _)).trans (vf _ _)).trans i)
    hD_cnt:=by simpa only [za] using h4 L (((((vf _ _).trans (vf _ _)).trans (vk _ _)).trans (vf _ _)).trans i)
    hR_le:=h5 L (((((vk _ _).trans (vk _ _)).trans (vf _ _)).trans (vf _ _)).trans i)
    hM0_le:=h6 L (((((vf _ _).trans (vk _ _)).trans (vf _ _)).trans (vf _ _)).trans i)
    hnB_le:=by simpa only [za] using h7 L (((((vk _ _).trans (vf _ _)).trans (vf _ _)).trans (vf _ _)).trans i)
    hWbd_pref:=h8 L (((((vf _ _).trans (vf _ _)).trans (vf _ _)).trans (vf _ _)).trans i)
    hsmall_q:=h9 L ((((vk _ _).trans (vk _ _)).trans (vk _ _)).trans l)
    hsup_le:=hm L ((((vf _ _).trans (vk _ _)).trans (vk _ _)).trans l)
    hCrude:=hn L ((((vk _ _).trans (vf _ _)).trans (vk _ _)).trans l)
    hU1:=ho L ((((vf _ _).trans (vf _ _)).trans (vk _ _)).trans l)
    hU2:=hp L ((((vk _ _).trans (vk _ _)).trans (vf _ _)).trans l)
    hR1a:=hq L ((((vf _ _).trans (vk _ _)).trans (vf _ _)).trans l)
    hR1b:=hr L ((((vk _ _).trans (vf _ _)).trans (vf _ _)).trans l)
    hM1:=ht L ((((vf _ _).trans (vf _ _)).trans (vf _ _)).trans l)
    hκ_dom:=hu L ((((vk _ _).trans (vk _ _)).trans (vk _ _)).trans o)
    hL_exp10:=by have:=hv L ((((vf _ _).trans (vk _ _)).trans (vk _ _)).trans o);simpa using this
    hsup2_LA3:=by have:=hw L ((((vk _ _).trans (vf _ _)).trans (vk _ _)).trans o);simpa using this
    hsub_env:=hy L ((((vf _ _).trans (vf _ _)).trans (vk _ _)).trans o)
    hconst_env:=by have:=hz L ((((vk _ _).trans (vk _ _)).trans (vf _ _)).trans o);simpa using this
    hBad_le:=j0 L ((((vf _ _).trans (vk _ _)).trans (vf _ _)).trans o)
    hxag_beat:=j1 L ((((vk _ _).trans (vf _ _)).trans (vf _ _)).trans o)
    hRecon:=j2 L ((((vf _ _).trans (vf _ _)).trans (vf _ _)).trans o) }
private lemma qoj (i:Mod8bDynCfg) {Ch:ℕ}
  {δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br lamMin:ℝ}
  (h0:Mod8bSec6Asym i.k Ch δ0 C_alpha C_beta A_pos C_exp E0 i.A0 c_crude C_rem C_br i.b.C_hat i.L)
  (h5:0<=C_beta) (he:0<=i.A0)
  (h9:(i.J_aux+1:ℝ)<=2*i.L^(1/10:ℝ))
  (hb:(1/4:ℝ)*qb (5*i.L^(1/10:ℝ))<=i.Y)
  (v:(1/2:ℝ)*i.L^(1/10:ℝ)<=lamMin) :
  let sup_f:ℝ:=max C_alpha 1*i.L^C_beta
  270*(2*(((i.J_aux+1)^i.k:ℕ):ℝ)*(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))+(2^i.k:ℝ)*200*(((i.J_aux+1)^i.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin))<=(1/8:ℝ)*i.L^(-A_pos-1)/(2*sup_f^2*(1+88*i.L^i.A0*(i.L^i.A0)^2)+1):=by
 intro sup_f;have hL64:64<=i.L:=h0.hL64;have ha:1<=i.L:=by linarith only [hL64]
 have l:0< i.L:=by linarith only [hL64]
 have hf:(((i.J_aux+1)^i.k:ℕ):ℝ)<=(2:ℝ)^i.k*i.L^((i.k:ℝ)/10):=by{
push_cast
calc ((i.J_aux:ℝ)+1)^i.k<=(2*i.L^(1/10:ℝ))^i.k:=qp (by positivity) h9 _
 _ = (2:ℝ)^i.k*(i.L^(1/10:ℝ))^i.k:=b6 _ _ _
 _ = (2:ℝ)^i.k*i.L^((i.k:ℝ)/10):=by rw[<-qq (i.L^(1/10:ℝ)),<-z3 l.le];congr 2;ring}
 have hg:(((i.J_aux+1)^i.k:ℕ):ℝ)^2<=(4:ℝ)^i.k*i.L^((i.k:ℝ)/5):=by{
calc (((i.J_aux+1)^i.k:ℕ):ℝ)^2
     <= ((2:ℝ)^i.k*i.L^((i.k:ℝ)/10))^2:=qp (qf _) hf 2
 _ = ((2:ℝ)^2)^i.k*(i.L^((i.k:ℝ)/10))^2:=by rw[b6,<-pow_mul,wy i.k 2,pow_mul]
 _ = (4:ℝ)^i.k*i.L^((i.k:ℝ)/5):=by{
rw[show (2:ℝ)^2=4 by norm_num,<-qq (i.L^((i.k:ℝ)/10)) 2,
 ← z3 l.le,show ((i.k:ℝ)/10)*((2:ℕ):ℝ)=(i.k:ℝ)/5 by push_cast;ring]}}
 have h2:(((i.J_aux+1)^i.k:ℕ):ℝ)<=(2:ℝ)^i.k*i.L^((i.k:ℝ)/5):=
  hf.trans (q5 (qg ha (by linarith only [qf (α:=ℝ) i.k])) (by positivity))
 have h3:(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))<=2*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by{
have h8:(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))<=i.Y^(-(1/2:ℝ)):=by
 calc _ <=i.Y^(1/5:ℝ)*i.Y^(-(7/10:ℝ)):=
       q7 (zu (by have:=i.Y_pos;positivity)) (by have:=i.Y_pos;positivity)
     _ = i.Y^(-(1/2:ℝ)):=by rw[<-vh i.Y_pos];congr 1;norm_num
have hl:i.Y^(-(1/2:ℝ))<=2*qb (-(5/2:ℝ)*i.L^(1/10:ℝ)):=by{
calc i.Y^(-(1/2:ℝ))
     <= ((1/4:ℝ)*qb (5*i.L^(1/10:ℝ)))^(-(1/2:ℝ)):=
      cw (by positivity) hb (by norm_num)
    _ = (1/4:ℝ)^(-(1/2:ℝ))*(qb (5*i.L^(1/10:ℝ)))^(-(1/2:ℝ)):=
      Real.mul_rpow (by norm_num) (z1 _).le
    _ = 2*qb (-(5/2:ℝ)*i.L^(1/10:ℝ)):=by{
rw[show (1/4:ℝ)^(-(1/2:ℝ))=2 by
 rw[de,Real.inv_rpow (by norm_num),z8 (by norm_num),inv_inv,
  show (4:ℝ)=2^(2:ℕ) by norm_num,<-qq,<-z3 (by norm_num)];norm_num,
 ← rz];congr 2;ring}}
exact h8.trans (hl.trans (q5
 (w9.mpr (by nlinarith only [vg l.le (1/10:ℝ)])) (by norm_num)))}
 have z:qb (-(5/28:ℝ)*lamMin)<=qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=
  w9.mpr (by nlinarith only [v,vg l.le (1/10:ℝ)])
 have h4:270*(2*(((i.J_aux+1)^i.k:ℕ):ℝ)*(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))+(2^i.k:ℝ)*200*(((i.J_aux+1)^i.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin))<=270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by{
have hm:2*(((i.J_aux+1)^i.k:ℕ):ℝ)*(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))<=4*(2:ℝ)^i.k*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by
 calc _ = 2*(((i.J_aux+1)^i.k:ℕ):ℝ)*((⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))):=by ring
     _ <=2*((2:ℝ)^i.k*i.L^((i.k:ℝ)/5))*(2*qb (-(1/12:ℝ)*i.L^(1/10:ℝ))):=
       ql (q5 h2 (by norm_num)) h3 (by have:=i.Y_pos;positivity) (by positivity)
     _ = _:=by ring
have hn:(2^i.k:ℝ)*200*(((i.J_aux+1)^i.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin)<=200*(8:ℝ)^i.k*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by
 calc _ <=(2:ℝ)^i.k*200*((4:ℝ)^i.k*i.L^((i.k:ℝ)/5))*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=
       ql (q5 hg (by positivity)) z (by positivity) (by positivity)
     _ = 200*((2:ℝ)^i.k*(4:ℝ)^i.k)*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by ring
     _ = 200*(8:ℝ)^i.k*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by rw[<-b6];norm_num
linarith only [hm,hn]}
 have h1:2*sup_f^2*(1+88*i.L^i.A0*(i.L^i.A0)^2)+1<=(178*(max C_alpha 1)^2+1)*i.L^(2*C_beta+3*i.A0):=by{
have hi:i.L^i.A0*(i.L^i.A0)^2=i.L^(3*i.A0):=by
 rw[show i.L^i.A0*(i.L^i.A0)^2=(i.L^i.A0)^(3:ℕ) by ring,
     ← qq,<-z3 l.le];congr 1;push_cast;ring
have hd:sup_f^2=(max C_alpha 1)^2*i.L^(2*C_beta):=by dsimp[sup_f];rw[b6,<-qq (i.L^C_beta) 2,<-z3 l.le];congr 2;push_cast;ring
have h7:1<=i.L^(2*C_beta+3*i.A0):=y9 ha (by linarith only [h5,he])
have h6:1<=i.L^(3*i.A0):=y9 ha (by linarith only [he])
rw[hd,w8 88,hi]
have h8:2*((max C_alpha 1)^2*i.L^(2*C_beta))*(1+88*i.L^(3*i.A0))<=178*(max C_alpha 1)^2*i.L^(2*C_beta+3*i.A0):=by
 calc _ <=2*((max C_alpha 1)^2*i.L^(2*C_beta))*(89*i.L^(3*i.A0)):=
       q5 (by linarith only [h6]) (by positivity)
     _ = 178*(max C_alpha 1)^2*(i.L^(2*C_beta)*i.L^(3*i.A0)):=by ring
     _ = 178*(max C_alpha 1)^2*i.L^(2*C_beta+3*i.A0):=by rw[<-vh l]
linarith only [h8,h7]}
 have o:0<2*sup_f^2*(1+88*i.L^i.A0*(i.L^i.A0)^2)+1:=by positivity
 rw[wd o]
 calc _ <=(270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)))*((178*(max C_alpha 1)^2+1)*i.L^(2*C_beta+3*i.A0)):=
       ql h4 h1 o.le (by positivity)
  _ = (1/8:ℝ)*i.L^(-A_pos-1)*((8*270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*(178*(max C_alpha 1)^2+1)*i.L^((i.k:ℝ)/5+2*C_beta+3*i.A0+A_pos+1))*qb (-(1/12:ℝ)*i.L^(1/10:ℝ))):=by{
have hj:i.L^(-A_pos-1)*i.L^((i.k:ℝ)/5+2*C_beta+3*i.A0+A_pos+1)=i.L^((i.k:ℝ)/5)*i.L^(2*C_beta+3*i.A0):=by rw[<-vh l,<-vh l];congr 1;ring
calc _ = 270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*(178*(max C_alpha 1)^2+1)*(i.L^((i.k:ℝ)/5)*i.L^(2*C_beta+3*i.A0))*
      qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by ring
 _ = _:=by rw[<-hj];ring}
  _ <=(1/8:ℝ)*i.L^(-A_pos-1)*1:=by{
refine q5 ?_ (by positivity)
calc _ <=qb ((1/12:ℝ)*i.L^(1/10:ℝ))*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=q7 h0.hBad_le (z1 _).le
 _ = 1:=by rw[<-bx];simp}
  _ = (1/8:ℝ)*i.L^(-A_pos-1):=wh _
private lemma qkw (l:Mod8bDynCfg) (G:Mod8bGrid) (lam:Fin l.k->ℝ)
  {Ch M0:ℕ} {δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin:ℝ}
  (v:Mod8bSec6Asym l.k Ch δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
  (hE0:0<=E0) (uf:0<=l.A0) (hl:l.A0=E0+7)
  (k1:1<=l.L^l.A0) (k2:1<=l.Y) (hY_big:4*(l.L^l.A0)^5<=l.Y)
  (js:(1/4:ℝ)*qb (5*l.L^(1/10:ℝ))<=l.Y)
  (ji:l.Y<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (hi:1<=M0) (hM0_le:(M0:ℝ)<=l.L^(2/5:ℝ))
  (j1:l.L^(1/10:ℝ)<=(l.J_aux+1:ℝ))
  (h0:qb ((1/2:ℝ)*l.L^(1/10:ℝ))<=pMin)
  (hb:∀ (i:Fin l.k) (p:q01 l.P i),pMin<=(p.1:ℝ))
  (jb:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i)
  (ja:∀ i:Fin l.k,l.P.V i<=3)
  (h8:∀ (i:Fin l.k) (p:q01 l.P i),qb (lam i)<=(p.1:ℝ))
  (h5:∀ i,lamMin<=lam i) (h6:(1/2:ℝ)*l.L^(1/10:ℝ)<=lamMin) :
  (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7w l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))/\
  (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7e l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))/\
  (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7d l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3)):=by
 have hL64:64<=l.L:=v.hL64;have j2:1<=l.L:=by linarith only [hL64]
 have o:0< l.L:=by linarith only [hL64]
 have h9:0< pMin:=y6 (z1 _) h0;have hu:max (M0:ℝ) 1=(M0:ℝ):=ul (by exact_mod_cast hi)
 have hg:(l.L^l.A0)^3=l.L^(3*l.A0):=by rw[<-qq,<-z3 o.le];congr 1;push_cast;ring
 have ha:1<=l.L^(3*l.A0):=y9 j2 (by linarith only [uf])
 have hr:(3*((10:ℝ)^(18:ℕ)))*(8:ℝ)^l.k*l.b.C_hat*(1+q3 (l.Y+1))/l.L^l.A0<=l.L^(-(E0+5))/6:=by{
have jt:1+q3 (l.Y+1)<=l.L:=by{
have ug:l.Y+1<=qb (2+2*(l.k:ℝ)*l.L^(1/5:ℝ)):=by
 have u3:(2:ℝ)<=qb 2:=by linarith only [dg (2:ℝ)]
 calc l.Y+1<=2*l.Y:=by linarith only [k2]
     _ <=qb 2*qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)):=ql u3 ji l.Y_pos.le (by positivity)
     _ = qb (2+2*(l.k:ℝ)*l.L^(1/5:ℝ)):=(bx _ _).symm
have kd:=we (by linarith only [k2]) ug
rw[cm] at kd;linarith only [kd,v.hY_log,hL64]}
have k0:l.L^(-(E0+5))*l.L^l.A0=l.L^(2:ℝ):=by rw[<-vh o,hl];congr 1;ring
rw[gs (by positivity) (by norm_num),k0]
calc (3*((10:ℝ)^(18:ℕ)))*(8:ℝ)^l.k*l.b.C_hat*(1+q3 (l.Y+1))*6
  <= 18*((10:ℝ)^(18:ℕ))*(8:ℝ)^l.k*l.b.C_hat*l.L^(1:ℝ):=by{
rw[za];have up:0<=18*((10:ℝ)^(18:ℕ))*(8:ℝ)^l.k*l.b.C_hat:=(by have:=l.b.hC_hat;positivity);have u1:=q5 jt up;linarith only [u1]}
 _ <=l.L^(2:ℝ):=v.hU1}
 have ht:(l.k:ℝ)*(8/pMin)*(17+1496*(l.L^l.A0)^3)<=l.L^(-(E0+5))/6:=by{
rw[hg,wd (by norm_num),z8 o.le,<-de,
 wd (wx o _)]
have hv:1/pMin<=qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by
 rw[s7,<-de];exact gh (z1 _) h0
have h1:l.L^(3*l.A0)*l.L^(E0+5)=l.L^(3*l.A0+E0+5):=
 by rw[<-vh o];congr 1;ring
calc (l.k:ℝ)*(8/pMin)*(17+1496*l.L^(3*l.A0))*6*l.L^(E0+5)
  <= (l.k:ℝ)*(8*(1/pMin))*(1513*l.L^(3*l.A0))*6*l.L^(E0+5):=by{
rw[pw]
refine q7 (q7
 (q5 (by linarith only [ha]) (by positivity)) (by norm_num)) (by positivity)}
 _ = (6*(l.k:ℝ)*8*1513*l.L^(3*l.A0+E0+5))*(1/pMin):=by rw[<-h1];ring
 _ <=qb ((1/2:ℝ)*l.L^(1/10:ℝ))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=
      ql v.hU2 hv (by positivity) (by positivity)
 _ = 1:=by rw[<-bx];simp}
 have h2:((2:ℝ)^(2*l.k))^2=(16:ℝ)^l.k:=by rw[<-pow_mul,wy (2*l.k) 2,<-w8,pow_mul];norm_num
 have h4:(l.L^(-(E0+5)))^2=l.L^(-(2*(E0+5))):=by rw[<-qq (l.L^(-(E0+5))) 2,<-z3 o.le];congr 1;push_cast;ring
 have hf:(8*max (M0:ℝ) 1)^l.k<=(8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)):=by{
rw[hu,b6];refine q5 ?_ (by positivity)
calc (M0:ℝ)^l.k<=(l.L^(2/5:ℝ))^l.k:=qp (qf _) hM0_le _
 _ = l.L^((2/5:ℝ)*(l.k:ℝ)):=by rw[<-qq,<-z3 o.le]}
 have hq:(24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ)/((l.J_aux+1:ℝ)^l.k)+17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))<=min 1 ((l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*17)):=by{
set T_R:ℝ:=(l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*17);have z:T_R=l.L^(-(2*(E0+5)))/(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17):=by dsimp[T_R];rw[ev,b6,h2,h4,div_div];norm_num;ring
have h3:T_R<=1:=by{
rw[z,gm (by positivity)]
have he:l.L^(-(2*(E0+5)))<=1:=gf j2 (by linarith only [hE0])
have hy:(1:ℝ)<=(16:ℝ)^l.k:=gi (by norm_num)
have hz:(1:ℝ)<=(24:ℝ)^l.k:=gi (by norm_num)
nlinarith only [he,hy,hz]}
have hm:l.L^((l.k:ℝ)/10)<=(l.J_aux+1:ℝ)^l.k:=by
 calc l.L^((l.k:ℝ)/10)=(l.L^(1/10:ℝ))^l.k:=by{
rw[<-qq,<-z3 o.le];congr 1;ring}
  _ <=(l.J_aux+1:ℝ)^l.k:=qp (by positivity) j1 _
have ho:(24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ)/((l.J_aux+1:ℝ)^l.k))<=T_R/2:=by{
rw[z,div_div,<-fe,gs (by positivity) (by positivity)]
have h1:l.L^(2/5:ℝ)*l.L^(2*(E0+5))=l.L^(2/5+2*(E0+5)):=
 by rw[<-vh o]
calc (24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2)
     <= (24:ℝ)^l.k*(17*(8:ℝ)^l.k*l.L^(2/5:ℝ))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2):=
      q7 (q5 (q5 hM0_le (by positivity)) (by positivity)) (by positivity)
 _ = l.L^(-(2*(E0+5)))*((2*9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*(24:ℝ)^l.k*17*(8:ℝ)^l.k)*l.L^(2/5+2*(E0+5))):=by rw[<-h1,z8 o.le];field_simp [(wx o _).ne']
 _ <=l.L^(-(2*(E0+5)))*l.L^((l.k:ℝ)/10):=
       q5 v.hR1a (by positivity)
 _ <=l.L^(-(2*(E0+5)))*(l.J_aux+1:ℝ)^l.k:=
       q5 hm (by positivity)}
have hp:(24:ℝ)^l.k*(17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))<=T_R/2:=by{
rw[z,div_div,wd (by positivity)]
have hj:qb (-lamMin/4)<=qb (-((1/8:ℝ)*l.L^(1/10:ℝ))):=
 w9.mpr (by linarith only [h6])
have h1:l.L^((2/5:ℝ)*(l.k:ℝ))*l.L^(2*(E0+5))=
     l.L^((2/5:ℝ)*(l.k:ℝ)+2*(E0+5)):=by rw[<-vh o]
calc (24:ℝ)^l.k*(17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2)
     <= (24:ℝ)^l.k*(17*((8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)))*qb (-((1/8:ℝ)*l.L^(1/10:ℝ))))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2):=q7 (q5
       (ql (q5 hf (by norm_num)) hj (z1 _).le (by positivity))
       (by positivity)) (by positivity)
 _ = l.L^(-(2*(E0+5)))*(((2*9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*(24:ℝ)^l.k*17*(8:ℝ)^l.k)*l.L^((2/5:ℝ)*(l.k:ℝ)+2*(E0+5)))*qb (-((1/8:ℝ)*l.L^(1/10:ℝ)))):=by rw[<-h1,z8 o.le];field_simp [(wx o _).ne']
 _ <=l.L^(-(2*(E0+5)))*(qb ((1/8:ℝ)*l.L^(1/10:ℝ))*qb (-((1/8:ℝ)*l.L^(1/10:ℝ)))):=
      q5 (q7 v.hR1b (z1 _).le) (by positivity)
 _ = l.L^(-(2*(E0+5))):=by rw[<-bx];simp}
have h7:(24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ)/((l.J_aux+1:ℝ)^l.k)+17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))<=T_R:=by rw[sb];linarith only [ho,hp]
exact tx (h7.trans h3) h7}
 have hn:(24:ℝ)^l.k*69696*(l.L^l.A0)^3*(8*max (M0:ℝ) 1)^l.k*(pMin⁻¹+l.Y^(-(1/10:ℝ)))<=min 1 ((l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*1496*(l.L^l.A0)^3)):=by{
set T_M:ℝ:=(l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*1496*(l.L^l.A0)^3);have z:T_M=l.L^(-(2*(E0+5)))/(9*(16:ℝ)^l.k*(24:ℝ)^l.k*1496*l.L^(3*l.A0)):=by dsimp[T_M];rw[ev,b6,h2,h4,hg,div_div];norm_num;ring
have h3:T_M<=1:=by{
rw[z,gm (by positivity)]
have he:l.L^(-(2*(E0+5)))<=1:=gf j2 (by linarith only [hE0])
have hy:(1:ℝ)<=(16:ℝ)^l.k:=gi (by norm_num)
have hz:(1:ℝ)<=(24:ℝ)^l.k:=gi (by norm_num)
have hw:(1:ℝ)<=(16:ℝ)^l.k*(24:ℝ)^l.k:=ql hy hz wm (by positivity) |> fun h=>by simpa using h
nlinarith only [he,hw,ha]}
have hd:pMin⁻¹+l.Y^(-(1/10:ℝ))<=3*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by{
have he:pMin⁻¹<=qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by rw[s7];exact inv_anti₀ (z1 _) h0
have u2:l.Y^(-(1/10:ℝ))<=2*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by{
have j0:(1/4:ℝ)^(-(1/10:ℝ))<=2:=by{
rw[de,Real.inv_rpow (by norm_num),z8 (by norm_num),inv_inv]
calc (4:ℝ)^(1/10:ℝ)<=(4:ℝ)^(1/2:ℝ):=
      qg (by norm_num) (by norm_num)
 _ = 2:=by{
rw[show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,<-qq,<-z3 (by norm_num)]
norm_num}}
calc l.Y^(-(1/10:ℝ))
     <= ((1/4:ℝ)*qb (5*l.L^(1/10:ℝ)))^(-(1/10:ℝ)):=
      cw (by positivity) js (by norm_num)
    _ = (1/4:ℝ)^(-(1/10:ℝ))*(qb (5*l.L^(1/10:ℝ)))^(-(1/10:ℝ)):=
      Real.mul_rpow (by norm_num) (z1 _).le
    _ = (1/4:ℝ)^(-(1/10:ℝ))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by rw[<-rz];congr 2;ring
    _ <=2*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=q7 j0 (z1 _).le}
linarith only [he,u2]}
have h7:(24:ℝ)^l.k*69696*(l.L^l.A0)^3*(8*max (M0:ℝ) 1)^l.k*(pMin⁻¹+l.Y^(-(1/10:ℝ)))<=T_M:=by{
rw[z,hg,wd (by positivity)]
have h1:l.L^((2/5:ℝ)*(l.k:ℝ))*l.L^(3*l.A0)*l.L^(3*l.A0)*l.L^(2*(E0+5))=l.L^((2/5:ℝ)*(l.k:ℝ)+6*l.A0+2*(E0+5)):=by rw[<-vh o,<-vh o,<-vh o];congr 1;ring
calc _ <=(24:ℝ)^l.k*69696*l.L^(3*l.A0)*((8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)))*(3*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*1496*l.L^(3*l.A0)):=q7
       (ql (q5 hf (by positivity)) hd (by positivity) (by positivity))
       (by positivity)
 _ = l.L^(-(2*(E0+5)))*(((9*(16:ℝ)^l.k*(24:ℝ)^l.k*1496*(24:ℝ)^l.k*69696*(8:ℝ)^l.k*3)*l.L^((2/5:ℝ)*(l.k:ℝ)+6*l.A0+2*(E0+5)))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ)))):=by rw[<-h1,z8 o.le];field_simp [(wx o _).ne']
 _ <=l.L^(-(2*(E0+5)))*(qb ((1/2:ℝ)*l.L^(1/10:ℝ))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ)))):=
      q5 (q7 v.hM1 (z1 _).le) (by positivity)
 _ = l.L^(-(2*(E0+5))):=by rw[<-bx];simp}
exact tx (h7.trans h3) h7}
 exact qnx l G lam M0 k1 hY_big h9 hb jb ja h8 h5
  hr ht hq hn
private lemma qh4 (l:Mod8bDynCfg) (G:Mod8bGrid)
  (lam:Fin l.k->ℝ) {Ch pMax:ℕ}
  {x_ag δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin:ℝ}
  (o:Mod8bSec6Asym l.k Ch δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
  (h6:0< δ0) (dq:δ0<=1)
  (d3:0<=C_alpha) (vi:0<=C_beta) (u1:0<=A_pos) (wv:0<=C_exp)
  (hE0:0<=E0) (kd:0<=l.A0) (g2:0<=c_crude) (a0:0< C_rem) (e2:0< C_br)
  (vs:E0=A_pos+4*C_exp+2) (vc:l.A0=E0+7)
  (hy:G=q65 x_ag δ0)
  (h2:16<=x_ag) (k0:qb (l.L/2)<=x_ag)
  (w1:(l.h:ℝ)<=2*x_ag) (dt:2<=l.A_box) (e1:2<=l.B_box)
  (hxA:x_ag^δ0<=l.A_box) (hxB:x_ag^δ0<=l.B_box)
  (w2:(l.h:ℝ)< l.A_box*l.B_box)
  (w0:16<=l.R) (hR_le:(l.R:ℝ)<=l.L^(7/20:ℝ))
  (bi:l.L^(1/10:ℝ)<=(l.R:ℝ))
  (ab:l.L^(1/10:ℝ)<=(l.J_aux+1:ℝ))
  (ho:(l.J_aux+1:ℝ)<=2*l.L^(1/10:ℝ))
  (a4:1<=l.D) (ht:(1/4:ℝ)*qb (5*l.L^(1/10:ℝ))<=l.Y)
  (c1:l.Y<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (hw:l.D*l.Y<=qb (7*(l.k:ℝ)*l.L^(3/10:ℝ)))
  (ja:(l.D*l.Y)^(1/(2*(l.R:ℝ)))<=2)
  (hb:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i)
  (uv:∀ i:Fin l.k,l.P.V i<=3)
  (h4:qb ((1/2:ℝ)*l.L^(1/10:ℝ))<=pMin)
  (hf:∀ (i:Fin l.k) (p:q01 l.P i),pMin<=(p.1:ℝ))
  (jt:(pMax:ℝ)<=qb (2*l.L^(1/5:ℝ)))
  (h9:∀ i:Fin l.k,∀ p∈l.P.pool i,p<=pMax)
  (hp:((∏ i:Fin l.k,(l.P.pool i).card:ℕ):ℝ)<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (v3:∀ i,0<=lam i) (ji:∀ i1 i2:Fin l.k,i1< i2->8*lam i1<=lam i2)
  (hu:∀ i,((l.P.pool i).card:ℝ)<=qb (2*lam i))
  (hv:∀ (i:Fin l.k) (p:q01 l.P i),qb (lam i)<=(p.1:ℝ))
  (h7:∀ i,lamMin<=lam i) (h8:(1/2:ℝ)*l.L^(1/10:ℝ)<=lamMin)
  (hz:∀ v∈l.physGoodV,‖l.cV v‖<=max C_alpha 1*l.L^C_beta)
  (g1:∀ (G':Mod8bGrid) (cfg':Mod8bDynCfg) (x_ag':ℝ) (lam':Fin cfg'.k->ℝ) {lamMin' sup_f':ℝ} {pMax':ℕ},
   let c:=δ0/100;let h1:=x_ag'^(-(c/5));let h3:=x_ag'^(-(c/10))
   16<=x_ag'->(cfg'.h:ℝ)<=2*x_ag'->2<=cfg'.A_box->2<=cfg'.B_box->
   x_ag'^δ0<=cfg'.A_box->x_ag'^δ0<=cfg'.B_box->(cfg'.h:ℝ)< cfg'.A_box*cfg'.B_box->
   15/(G'.N1:ℝ)<=h1->1/(G'.N2:ℝ)<=h1->1/(G'.N3:ℝ)<=h3->
   0<=sup_f'->(∀ v∈cfg'.physGoodV,‖cfg'.cV v‖<=sup_f')->
   1<=cfg'.L^cfg'.A0->1<=cfg'.Y->
   (∀ i,0<=lam' i)->(∀ i1 i2:Fin cfg'.k,i1< i2->8*lam' i1<=lam' i2)->
   (∀ i,((cfg'.P.pool i).card:ℝ)<=qb (2*lam' i))->
   (∀ i,lamMin'<=lam' i)->(∀ i:Fin cfg'.k,∀ p∈cfg'.P.pool i,p<=pMax')->
   10*cfg'.D*cfg'.Y/(G'.N3:ℝ)<=1/16->
   let Dmax:ℕ:=⌊8*cfg'.D*cfg'.Y⌋₊+1;let Lmax:ℕ:=⌊cfg'.Y^(1/5:ℝ)⌋₊;let Pcard:ℕ:=∏ i:Fin cfg'.k,(cfg'.P.pool i).card;let BndMax:ℕ:=4*((cfg'.J_aux+1)^cfg'.k*Lmax*(⌈((Lmax*Dmax:ℕ):ℝ)⌉₊+2)+2^cfg'.k*((cfg'.J_aux+1)^cfg'.k*Pcard)^2*Pcard*(⌈((Dmax*pMax'^cfg'.k:ℕ):ℝ)⌉₊+2));let BadMeas:ℝ:=2*(((cfg'.J_aux+1)^cfg'.k:ℕ):ℝ)*(Lmax:ℝ)*cfg'.Y^(-(7/10:ℝ))+(2^cfg'.k:ℝ)*200*(((cfg'.J_aux+1)^cfg'.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin');let Smax:ℝ:=2*cfg'.D*(4*cfg'.Y)^2;let W1max:ℕ:=16+⌊10*cfg'.D*cfg'.Y⌋₊+1
   ‖q2c (fun _ : cfg'.PhysState=>cfg'.κ_J) cfg'.fD
        (q0k (fun _ : cfg'.PhysState=>cfg'.κ_J) cfg'.TD cfg'.fD) -
    q2c (fun _ : cfg'.PhysState=>cfg'.κ_J) cfg'.fD
        (q0k (fun _ : cfg'.PhysState=>cfg'.κ_J) (q5q cfg' lam') cfg'.fD)‖/
        (cfg'.A_box*cfg'.B_box)<=
    2*sup_f'^2*(1+88*cfg'.L^cfg'.A0*(cfg'.L^cfg'.A0)^2)*(270*BadMeas+810*((BndMax:ℝ)/(G'.N3:ℝ))+8*C_rem*cfg'.κ_J*(1/cfg'.V_tot)*(Pcard:ℝ)^(cfg'.J_aux+2)*((2*W1max+1:ℕ):ℝ)*((G'.N1*G'.N2*G'.N3:ℕ):ℝ)*Smax^3*(Smax^2*x_ag'^(-c)+h1^2*h3*x_ag'^(-(c/10)))))
  (hBr:∀ (G':Mod8bGrid) (cfg':Mod8bDynCfg) (x_ag':ℝ) (lam':Fin cfg'.k->ℝ) {M0' pMax':ℕ},
   let c:=δ0/100;let h1:=x_ag'^(-(c/5));let h3:=x_ag'^(-(c/10))
   16<=x_ag'->(cfg'.h:ℝ)<=2*x_ag'->2<=cfg'.A_box->2<=cfg'.B_box->
   x_ag'^δ0<=cfg'.A_box->x_ag'^δ0<=cfg'.B_box->(cfg'.h:ℝ)< cfg'.A_box*cfg'.B_box->
   15/(G'.N1:ℝ)<=h1->1/(G'.N2:ℝ)<=h1->1/(G'.N3:ℝ)<=h3->
   2*cfg'.R*cfg'.k<=M0'->1<=cfg'.L^cfg'.A0->1<=cfg'.Y->
   (∀ i:Fin cfg'.k,∀ p∈cfg'.P.pool i,p<=pMax')->
   (q1c cfg':ℝ)/(G'.N3:ℝ)<=1/64->
   let Wbd:ℕ:=q1c cfg';let Pcard:ℕ:=∏ i:Fin cfg'.k,(cfg'.P.pool i).card;let dMax:ℕ:=pMax'^(cfg'.k*cfg'.J_aux);let Lmax:ℕ:=⌊cfg'.Y^(1/5:ℝ)⌋₊;let BndG:ℕ:=4*((cfg'.J_aux+1)^cfg'.k*Lmax*(⌈((Lmax*dMax:ℕ):ℝ)*4096⌉₊+2)+2^cfg'.k*((cfg'.J_aux+1)^cfg'.k*Pcard)^2*Pcard*(⌈((dMax*pMax'^cfg'.k:ℕ):ℝ)*4096⌉₊+2));let Smax:ℝ:=(pMax':ℝ)^((2*cfg'.R+1)*cfg'.k*(cfg'.J_aux+1));let Wtot:ℝ:=((((2*Wbd+1:ℕ):ℝ)^2*(Pcard:ℝ)^(cfg'.J_aux+1))^(2*cfg'.R+1))*(cfg'.κ_J*(1/cfg'.V_tot)^(2*cfg'.R))*((1+8*(cfg'.L^cfg'.A0)^3)^(2*cfg'.R))
   |qbg cfg' lam'/(cfg'.D*cfg'.Y*(cfg'.M:ℝ)*(cfg'.N:ℝ)) - (∑ σ:ws (Fin (q0y cfg')),((Equiv.Perm.sign σ:ℤ):ℂ)*q6h cfg' G' lam' M0' σ).re|<=Wtot*(30*((2*cfg'.R+1:ℝ)*(11000*(Wbd:ℝ)*(1/(G'.N1:ℝ)+1/(G'.N2:ℝ)+1/(G'.N3:ℝ))+(BndG:ℝ)/(G'.N3:ℝ)))+8*C_br*((G'.N1*G'.N2*G'.N3:ℕ):ℝ)*Smax^3*(Smax^2*x_ag'^(-c)+h1^2*h3*x_ag'^(-(c/10))))) :
  ‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD)/(l.D:ℂ)‖<=
   (1/2:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by
 have hL64:64<=l.L:=o.hL64;have f6:2<=l.L:=by linarith only [hL64]
 have jb:1<=l.L:=by linarith only [hL64]
 have z:0< l.L:=by linarith only [hL64]
 have he:1<=l.L^l.A0:=y9 jb kd
 have hY_big:4*(l.L^l.A0)^5<=l.Y:=by
  have h02:(l.L^l.A0)^5=l.L^(5*l.A0):=by rw[<-qq,<-z3 z.le];congr 1;push_cast;ring
  rw[h02];linarith only [ht,o.hY_big,qf (α:=ℝ) Ch]
 have hr:1<=l.Y:=by have h5:(1:ℝ)<=(l.L^l.A0)^5:=gi he;linarith only [h5,hY_big]
 have hd:0< pMin:=y6 (z1 _) h4;set M0:ℕ:=2*l.R*l.k;set lam1:ℝ:=(1/2:ℝ)*l.L^(1/10:ℝ);set Δ:ℝ:=8/pMin;set sup_f:ℝ:=max C_alpha 1*l.L^C_beta;set C0:ℝ:=2*(2*c_crude+E0+5);set κ0:ℕ:=⌈C0*(2*(l.R:ℝ)*q3 l.L)/lam1⌉₊;have h0:0< lam1:=by dsimp[lam1];positivity
 have hl:1<=M0:=by dsimp[M0];have:=l.hk;nlinarith only [w0,this]
 have hM0_le:(M0:ℝ)<=l.L^(2/5:ℝ):=by{
dsimp[M0];push_cast
calc 2*(l.R:ℝ)*(l.k:ℝ)<=2*l.L^(7/20:ℝ)*(l.k:ℝ):=
      q7 (q5 hR_le (by norm_num)) (qf _)
 _ = 2*(l.k:ℝ)*l.L^(7/20:ℝ):=by ring
 _ <=l.L^(2/5:ℝ):=o.hM0_le}
 have vt:max (M0:ℝ) 1=(M0:ℝ):=ul (by exact_mod_cast hl)
 have hnB_le:(q0y l:ℝ)<=l.L:=by{
unfold q0y;push_cast;have uf:l.L^(1/10:ℝ)<=l.L^(7/20:ℝ):=qg jb (by norm_num)
have hi:(l.k:ℝ)*((l.J_aux:ℝ)+1)<=2*(l.k:ℝ)*l.L^(7/20:ℝ):=by
 calc _ <=(l.k:ℝ)*(2*l.L^(1/10:ℝ)):=q5 ho (qf _)
  _ <=(l.k:ℝ)*(2*l.L^(7/20:ℝ)):=q5 (by linarith only [uf]) (qf _)
  _ = 2*(l.k:ℝ)*l.L^(7/20:ℝ):=by ring
have h2':2*(l.R:ℝ)*(l.k:ℝ)<=2*(l.k:ℝ)*l.L^(7/20:ℝ):=by
 have hm:=q5 hR_le (by positivity:(0:ℝ)<=2*(l.k:ℝ))
 linarith only [hm]
linarith only [hi,h2',o.hnB_le]}
 have v1:((q1c l:ℕ):ℝ)<=qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)):=by{
unfold q1c;push_cast;have hfl:=zu (by have:=l.D_pos;have:=l.Y_pos;positivity:(0:ℝ)<=82000*(l.R:ℝ)*l.D*l.Y)
have hR1:(1:ℝ)<=(l.R:ℝ):=by exact_mod_cast (by omega:1<=l.R)
have f4:1<=l.D*l.Y:=by nlinarith only [a4,hr]
have hk1:(1:ℝ)<=(l.k:ℝ):=by exact_mod_cast l.hk
have cv:82032*(l.R:ℝ)<=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ)):=by
 calc 82032*(l.R:ℝ)<=82032*l.L^(7/20:ℝ):=q5 hR_le (by norm_num)
  _ <=qb (2*l.L^(3/10:ℝ)):=o.hWbd_pref
  _ <=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ)):=
       w9.mpr (by nlinarith only [hk1,vg z.le (3/10:ℝ)])
calc (⌊82000*(l.R:ℝ)*l.D*l.Y⌋₊:ℝ)+32
  <= (82032*(l.R:ℝ))*(l.D*l.Y):=by nlinarith only [hfl,hR1,f4]
 _ <=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ))*qb (7*(l.k:ℝ)*l.L^(3/10:ℝ)):=
      ql cv hw (by positivity) (by positivity)
 _ = qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)):=by rw[<-bx];congr 1;ring}
 have hsup2_LA3:2*sup_f^2*(1+88*l.L^l.A0*(l.L^l.A0)^2)<=qb (l.L^(7/10:ℝ)):=by{
have ug:l.L^l.A0*(l.L^l.A0)^2=l.L^(3*l.A0):=by
 rw[show l.L^l.A0*(l.L^l.A0)^2=(l.L^l.A0)^(3:ℕ) by ring,
  ← qq,<-z3 z.le];congr 1;push_cast;ring
have hg:1<=l.L^(3*l.A0):=y9 jb (by linarith only [kd])
have d2:sup_f^2=(max C_alpha 1)^2*l.L^(2*C_beta):=by dsimp[sup_f];rw[b6,<-qq (l.L^C_beta) 2,<-z3 z.le];congr 2;push_cast;ring
rw[d2,w8 88,ug]
calc 2*((max C_alpha 1)^2*l.L^(2*C_beta))*(1+88*l.L^(3*l.A0))
  <= 2*((max C_alpha 1)^2*l.L^(2*C_beta))*(89*l.L^(3*l.A0)):=
      q5 (by linarith only [hg]) (by positivity)
 _ = 2*(max C_alpha 1)^2*89*(l.L^(2*C_beta)*l.L^(3*l.A0)):=by ring
 _ = 2*(max C_alpha 1)^2*89*l.L^(2*C_beta+3*l.A0):=by rw[<-vh z]
 _ <=qb (l.L^(7/10:ℝ)):=o.hsup2_LA3}
 have hconst_env:((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(1+l.L^A_pos)*l.L<=qb (l.L^(7/10:ℝ)):=by{
have b0:1<=l.L^A_pos:=y9 jb u1
calc _ <=((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(2*l.L^A_pos)*l.L:=by{
refine q7 (q5 (by linarith only [b0]) (by positivity)) z.le}
 _ = 2*((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(l.L^A_pos*l.L^(1:ℝ)):=by rw[za];ring
 _ = 2*((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*l.L^(A_pos+1):=by rw[<-vh z]
 _ <=qb (l.L^(7/10:ℝ)):=o.hconst_env}
 have hBad_le:=qoj l o vi kd ho ht h8
 have hxag_beat:qb (20*l.L^(7/10:ℝ))<=x_ag^(δ0/1000):=by{
have hi:20*l.L^(7/10:ℝ)<=(δ0/2000)*l.L:=by
 have h:=o.hxag_beat;rw[za,div_mul_eq_mul_div,vy h6] at h;linarith only [h]
calc qb (20*l.L^(7/10:ℝ))
  <= qb ((l.L/2)*(δ0/1000)):=w9.mpr (by linarith only [hi])
 _ = (qb (l.L/2))^(δ0/1000):=rz _ _
 _ <=x_ag^(δ0/1000):=z2 (z1 _).le k0 (by positivity)}
 have u3:=qnf l G x_ag δ0 (pMax:=pMax)
  (C_rem:=C_rem) (C_br:=C_br) (E0:=E0) (A_pos:=A_pos) (sup_f:=sup_f) (lamMin:=lamMin)
  f6 hE0 u1 (by dsimp[sup_f];positivity) a0 e2 h6 he hr a4 hb
  hy h2 (by simpa using o.hL_exp10)
  ho hR_le hw v1 jt hp hsup2_LA3 o.hsub_env hconst_env hBad_le hxag_beat
 dsimp only at u3
 rcases u3 with ⟨h10DY_N3,hWbd_N3,hRem_rhs,hBr_rhs⟩
 have f5:=qbz h2 h6;rw[<-hy] at f5
 rcases f5 with ⟨hN1_le,hN2_le,hN3_le,_,_,_,_⟩
 have hq:=(g1 G l x_ag lam (lamMin':=lamMin) (sup_f':=sup_f) (pMax':=pMax)
  h2 w1 dt e1 hxA hxB w2 hN1_le hN2_le hN3_le (by dsimp[sup_f];positivity) hz
  he hr v3 ji hu h7 h9 h10DY_N3).trans hRem_rhs
 have j2:=(hBr G l x_ag lam (M0':=M0) (pMax':=pMax) h2 w1 dt e1 hxA hxB w2 hN1_le hN2_le hN3_le zo he hr h9 hWbd_N3).trans hBr_rhs
 have b4:=qkw l G lam (M0:=M0) o hE0 kd vc he hr hY_big
  ht c1 hl hM0_le ab h4 hf hb uv hv h7 h8
 have j1:(C0*(2*(l.R:ℝ)*q3 l.L))/lam1<=(κ0:ℝ)/\(1<=κ0->((κ0:ℝ)*(2*q3 (max (q0y l:ℝ) 1)+2*(c_crude+(E0+5))*q3 l.L))+q3 (κ0:ℝ)<=2*(l.R:ℝ)*q3 l.L):=by{
have j0:1<=q3 l.L:=by
 rw[jj z];have he1:=bn;linarith only [he1,hL64]
have js:q3 l.L<=20*l.L^(1/20:ℝ):=by
 have hi:=dm (wx z (1/20:ℝ));rw[xd z] at hi;linarith only [hi]
have h00:(2*(2*c_crude+E0+5)*(2*(l.R:ℝ)*q3 l.L)/lam1+1)*((2+2*(c_crude+(E0+5)))*q3 l.L+1)<=2*(l.R:ℝ)*q3 l.L:=by{
have hj:1<=2*(l.R:ℝ)*q3 l.L/lam1:=(by rw[lg h0];dsimp[lam1];nlinarith only [bi,j0,vg z.le (1/10:ℝ)]);have c3:2*(2*c_crude+E0+5)*(2*(l.R:ℝ)*q3 l.L)/lam1+1<=(2*(2*c_crude+E0+5)+1)*(2*(l.R:ℝ)*q3 l.L/lam1):=(by rw[fe];nlinarith only [hj])
have c4:(2+2*(c_crude+(E0+5)))*q3 l.L+1<=
     (3+2*(c_crude+(E0+5)))*q3 l.L:=by nlinarith only [j0]
have vu:(2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5)))*q3 l.L/lam1<=1:=by
 rw[gm h0];dsimp[lam1];have hnn:0<=(2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5))):=(by positivity);have d1:=q5 js hnn;linarith only [d1,o.hκ_dom]
calc _ <=((2*(2*c_crude+E0+5)+1)*(2*(l.R:ℝ)*q3 l.L/lam1))*((3+2*(c_crude+(E0+5)))*q3 l.L):=
      ql c3 c4 (by positivity) (by positivity)
 _ = (2*(l.R:ℝ)*q3 l.L)*
       ((2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5)))*q3 l.L/lam1):=by ring
 _ <=(2*(l.R:ℝ)*q3 l.L)*1:=q5 vu (by positivity)
 _ = 2*(l.R:ℝ)*q3 l.L:=wh _}
exact qng f6 hE0 g2 h0 (by omega:1<=l.R) hnB_le h00}
 have hΔ_ge:∀ (i:Fin l.k) (p:q01 l.P i),q00 l.P i p.1<=Δ:=fun i p=>by{
unfold q00;dsimp[Δ]
have hi:(1/8:ℝ)*pMin<=l.P.V i*((p.1:ℝ)+1):=
 ql (hb i) (by linarith only [hf i p]) hd.le (by linarith only [hb i])
calc 1/(l.P.V i*((p.1:ℝ)+1))<=1/((1/8:ℝ)*pMin):=
      gh (by positivity) hi
 _ = 8/pMin:=by field_simp [hd.ne']}
 have h_small_q:1*((q0y l:ℝ)^2)*Δ<=qb (-(lam1/2)):=by{
have hΔ_le:Δ<=8*qb (-lam1):=by
 dsimp[Δ,lam1];rw[s7,<-z7];exact yd (by norm_num) (z1 _) h4
have hsq:l.L^(2:ℕ)=l.L^(2:ℝ):=(qq l.L 2).symm
calc 1*((q0y l:ℝ)^2)*Δ<=l.L^2*(8*qb (-lam1)):=by{
rw[zf];exact ql (qp (qf _) hnB_le 2) hΔ_le (by dsimp[Δ];positivity) (by positivity)}
 _ = (8*l.L^(2:ℝ))*qb (-lam1):=by rw[<-hsq];ring
 _ <=qb ((1/4:ℝ)*l.L^(1/10:ℝ))*qb (-lam1):=q7 o.hsmall_q (z1 _).le
 _ = qb (-(lam1/2)):=by rw[<-bx];congr 1;dsimp[lam1];ring}
 have h_half:qb (-(lam1/2))<=1/2:=by{
have cs:q3 2<=1:=by
 rw[ea (by norm_num)];linarith only [dg (1:ℝ)]
have h1:q3 2<=lam1/2:=by dsimp[lam1];linarith only [cs,o.hL10_ge4]
calc qb (-(lam1/2))<=qb (-Real.log 2):=w9.mpr (by linarith only [h1])
 _ = 1/2:=by rw[s7,cl (by norm_num),de]}
 have va:(15:ℝ)<=l.L^c_crude:=by{
have k2:(1:ℝ)<=(768:ℝ)^l.k:=gi (by norm_num)
have ct:(1:ℝ)<=l.L^((2/5:ℝ)*(l.k:ℝ)+3*l.A0):=y9 jb (by positivity)
exact (by nlinarith only [k2,ct]:(15:ℝ)<=_).trans o.hCrude}
 have hn:((4:ℝ)^l.k)*((24:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*(l.L^l.A0)^3)<=l.L^c_crude:=by{
have ug:(l.L^l.A0)^3=l.L^(3*l.A0):=by rw[<-qq,<-z3 z.le];congr 1;push_cast;ring
have hg:1<=l.L^(3*l.A0):=y9 jb (by linarith only [kd])
have wt:(8*max (M0:ℝ) 1)^l.k<=(8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)):=by
 rw[vt,b6];refine q5 ?_ (by positivity)
 calc (M0:ℝ)^l.k<=(l.L^(2/5:ℝ))^l.k:=qp (qf _) hM0_le _
  _ = l.L^((2/5:ℝ)*(l.k:ℝ)):=by rw[<-qq,<-z3 z.le]
have k2:((4:ℝ)^l.k)*((24:ℝ)^l.k)*((8:ℝ)^l.k)=(768:ℝ)^l.k:=by rw[<-b6,<-b6];norm_num
rw[ug]
calc ((4:ℝ)^l.k)*((24:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*l.L^(3*l.A0))
  <= ((4:ℝ)^l.k)*((24:ℝ)^l.k)*((8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)))*(1513*l.L^(3*l.A0)):=
      ql (q5 wt (by positivity)) (by linarith only [hg]) (by positivity) (by positivity)
 _ = ((4:ℝ)^l.k*(24:ℝ)^l.k*(8:ℝ)^l.k)*1513*
       (l.L^((2/5:ℝ)*(l.k:ℝ))*l.L^(3*l.A0)):=by ring
 _ = (768:ℝ)^l.k*1513*l.L^((2/5:ℝ)*(l.k:ℝ)+3*l.A0):=by rw[k2,<-vh z]
 _ <=l.L^c_crude:=o.hCrude}
 have bb:=qh0 l G lam M0 κ0 hE0 wv g2 (by dsimp[Δ];positivity) h0
  (by dsimp[sup_f];positivity) (by nlinarith only [a4,hr]) w0 he hr hb uv hΔ_ge hz o.hsup_le
  ja h_small_q h_half j1.1 zo j1.2 va hn b4.1 b4.2.1 b4.2.2 j2
 have up:‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)/(l.D:ℂ)‖<=
   (1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by
  have h01:4*C_exp-(E0+4)=(-A_pos-1)-5:=by rw[vs];ring
  have hL5:(4608:ℝ)<=l.L^(5:ℝ):=by{
rw[show (5:ℝ)=((5:ℕ):ℝ) by norm_num,qq]
have k1:(64:ℝ)^5<=l.L^5:=qp (by norm_num) hL64 5
norm_num at k1;linarith only [k1]}
  have c2:1152*l.L^(4*C_exp-(E0+4))<=(1/4:ℝ)*l.L^(-A_pos-1):=by{
rw[h01,sub_eq_add_neg,vh z,z8 z.le,<-z7,
 show 1152*(l.L^(-A_pos-1)/l.L^(5:ℝ))=(1152/l.L^(5:ℝ))*l.L^(-A_pos-1) by ring]
refine q7 ?_ (vg z.le _);rw[vy (wx z _)];linarith only [hL5]}
  calc _ <=1152*(l.Y*(l.M:ℝ)*(l.N:ℝ))*l.L^(4*C_exp-(E0+4)):=bb
   _ = ((l.M*l.N:ℕ):ℝ)*l.Y*(1152*l.L^(4*C_exp-(E0+4))):=by push_cast;ring
   _ <=((l.M*l.N:ℕ):ℝ)*l.Y*((1/4:ℝ)*l.L^(-A_pos-1)):=
        q5 c2 (by have:=l.Y_pos;positivity)
   _ = (1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by ring
 have u2:‖(q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) - q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD))/(l.D:ℂ)‖<=(1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by{
rw[iz,ve,vb,wi l.D_pos];have hAB:l.A_box*l.B_box=l.D*(((l.M*l.N:ℕ):ℝ)*l.Y):=by unfold Mod8bDynCfg.A_box Mod8bDynCfg.B_box;push_cast;ring
have ha:0<((l.M*l.N:ℕ):ℝ)*l.Y:=by have:=l.Y_pos;have:=yf l.hM l.hN;positivity
have h03:‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD
      (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) -
  q2c (fun _ : l.PhysState=>l.κ_J) l.fD
      (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)‖/l.D=
  (‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) - q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)‖/(l.A_box*l.B_box))*(((l.M*l.N:ℕ):ℝ)*l.Y):=by
 rw[hAB,<-div_div,div_mul_cancel₀ _ ha.ne']
rw[h03]
calc _ <=((1/4:ℝ)*l.L^(-A_pos-1))*(((l.M*l.N:ℕ):ℝ)*l.Y):=q7 hq ha.le
 _ = (1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by ring}
 have vw:q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD)/(l.D:ℂ)=
   (q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) -
   q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD))/(l.D:ℂ)+
   q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)/(l.D:ℂ):=by ring
 rw[vw];exact (k9 _ _).trans (by linarith only [u2,up])
private lemma qm1 {x h k M N J_aux R_pow D_cnt Ch:ℕ}
  (hx:16<=x) (hh:1<=h) (hk:1<=k) (hM:1<=M) (hN:1<=N)
  (J:Finset ℕ) (l:(q0i J k).card=k)
  (hl:∀ j0∈q0i J k,j0< q6j x)
  (o:∀ j0∈q0i J k,(1/8:ℝ)<=∑ p∈q02 x h j0,(1/(p:ℝ))/\(∑ p∈q02 x h j0,(1/(p:ℝ)))<=3)
  (α β:ℕ->ℂ) (j:ℤ)
  {δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br pMin:ℝ}
  (h2:Mod8bSec6Asym k Ch δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br q4y.C_hat (q3 ((M*N:ℕ):ℝ)))
  (hi:0<=C_beta) (hw:0<=A_pos) (k2:0<=A0)
  (kd:1<=(2:ℝ)^j) (ja:(2:ℝ)^j<=qb (2*(k:ℝ)*(q3 ((M*N:ℕ):ℝ))^(1/5:ℝ)))
  (h7:5*(2:ℝ)^j<(q1n x:ℝ))
  (h3:(J_aux:ℝ)<=(q3 ((M*N:ℕ):ℝ))^(1/10:ℝ))
  (hj:∀ d:ℕ,(∀ i:Fin k,∀ p,p ∣ d->
     p∈(q3s (by omega:1<=x) J l (fun j0 hj0=>y6 (by norm_num) (o j0 hj0).1)).pool i->True)->
   (d:ℝ)<=(∏ i:Fin k,(⌊qb (2*q12 x (q4k J l i))⌋₊:ℝ)^J_aux)->
   (d:ℝ)<(2:ℝ)^D_cnt)
  (h1:qb ((1/2:ℝ)*(q3 ((M*N:ℕ):ℝ))^(1/10:ℝ))<=pMin)
  (h0:∀ j0∈q0i J k,∀ p∈q02 x h j0,pMin<=(p:ℝ))
  (ht:∀ m∈q8 M (2*M),‖α m‖<=C_alpha)
  (hu:∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^C_beta)
  (h9:∀ m∈q8 M (2*M),α m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p)
  (ha:∀ n∈q8 N (2*N),β n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p) :
  let hVpos:∀ j0∈q0i J k,0< ∑ p∈q02 x h j0,(1/(p:ℝ)):=
   fun j0 hj0=>y6 (by norm_num) (o j0 hj0).1
  let P:=q3s (by omega:1<=x) J l hVpos
  let cfgOf:ℕ->Mod8bDynCfg:=fun D_idx=>
   { x:=x,h:=h,k:=k,M:=M,N:=N,J_aux:=J_aux,R_pow:=R_pow,D_idx:=D_idx,
     hx:=hx,hh:=hh,hk:=hk,hM:=hM,hN:=hN,P:=P,
     hV_eq:=fun _=>rfl,hPoolCopH:=fun _ _ hp=>q5k hp,
     j:=j,A0:=A0,L:=q3 ((M*N:ℕ):ℝ),hL:=by linarith only [h2.hL64],
     b:=q4y,α:=α,β:=β }
  ‖q5c x h k J M N α β j A0 - ∑ D_idx∈qi D_cnt,q2c (fun _ : (cfgOf D_idx).PhysState=>(cfgOf D_idx).κ_J) (cfgOf D_idx).fD
        (q0k (fun _ : (cfgOf D_idx).PhysState=>(cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD)/
        ((cfgOf D_idx).D:ℂ)‖<=
   (1/4:ℝ)*((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-A_pos):=by
 intro hVpos P cfgOf;set L:ℝ:=q3 ((M*N:ℕ):ℝ);set Y:ℝ:=(2:ℝ)^j;have hL64:64<=L:=h2.hL64;have jt:2<=L:=by linarith only [hL64]
 have hy:1<=L:=by linarith only [hL64]
 have hd:0< L:=by linarith only [hL64]
 have hv:1<=L^A0:=y9 hy k2;have v:0< pMin:=y6 (z1 _) h1;have h5:(0:ℝ)<((M*N:ℕ):ℝ):=wc.mpr (yf hM hN);have j1:∀ i:Fin k,∀ p∈P.pool i,pMin<=(p:ℝ):=fun i p hp=>h0 _ (q4v J l i) p hp;have h6:∀ i:Fin k,(1/8:ℝ)<=P.V i:=fun i=>(o _ (q4v J l i)).1
 have z:=qf2 (J_aux:=J_aux) (R_pow:=R_pow) (D_cnt:=D_cnt)
  hx hh hk hM hN J l hl hVpos α β j (A0:=A0) (Cα:=max C_alpha 1) (Cβ:=L^C_beta)
  (pMin:=pMin) (Vmin:=1/8) jt hv (by positivity) (by positivity) v (by norm_num)
  h7 hj j1 h6
  (fun m hm=>(ht m hm).trans (vk _ _)) hu h9 ha
 dsimp only at z
 have h4:(1/8:ℝ)^k<=q27 x h k J:=by{
rw[<-q8r (by omega:1<=x) J l hVpos]
calc (1/8:ℝ)^k=∏ _i:Fin k,(1/8:ℝ):=by rw[zr,wj,wn]
 _ <=∏ i:Fin k,P.V i:=f0 (fun _ _=>by norm_num) fun i _=>h6 i}
 have hn:Y<=((M*N:ℕ):ℝ)^(1/4:ℝ):=by
  have he:((M*N:ℕ):ℝ)=qb L:=(cl h5).symm;rw[he,<-rz];exact ja.trans (w9.mpr (by linarith only [h2.hY_log]))
 have hf:1+q3 (4*((M*N:ℕ):ℝ))<=4*L:=by{
rw[dv (by norm_num) h5.ne']
have h8:q3 2<=1:=by
 rw[ea (by norm_num)];linarith only [dg (1:ℝ)]
have ji:q3 4<=2:=by
 rw[show (4:ℝ)=2^(2:ℕ) by norm_num,bf];push_cast;linarith only [h8]
linarith only [ji,hL64]}
 have hq:((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+(max C_alpha 1)^2*(L^C_beta)^2)*((10:ℝ)^(9:ℕ))*L^(3*A0+6+A_pos)<=pMin:=by{
have hz:(L^C_beta)^2=L^(2*C_beta):=by rw[<-qq,<-z3 hd.le];congr 1;push_cast;ring
have hb:1<=L^(2*C_beta):=y9 hy (by linarith only [hi])
have k0:L^(2*C_beta)*L^(3*A0+6+A_pos)=L^(2*C_beta+3*A0+6+A_pos):=
 by rw[<-vh hd];congr 1;ring
calc _ <=((64:ℝ)^k+1)*(1+(k:ℝ))^2*((1+(max C_alpha 1)^2)*L^(2*C_beta))*((10:ℝ)^(9:ℕ))*L^(3*A0+6+A_pos):=by{
rw[hz]
refine q7 (q7
 (q5 (by nlinarith only [hb]) (by positivity)) (by positivity)) (by positivity)}
 _ = ((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+(max C_alpha 1)^2)*((10:ℝ)^(9:ℕ))*
       L^(2*C_beta+3*A0+6+A_pos):=by rw[<-k0];ring
 _ <=qb ((1/2:ℝ)*L^(1/10:ℝ)):=h2.hRecon
 _ <=pMin:=h1}
 have j2:∑ p∈(q0i J k).biUnion (fun i=>q02 x h i),(1/((p:ℝ)^2))<=3*(k:ℝ)/pMin:=by{
have jb:pv (↑(q0i J k):Set ℕ) (fun i=>q02 x h i):=fun i1 _ i2 _ hne=>
 q3c (by omega:1<=x) hne
rw[k3 jb]
calc ∑ j0∈q0i J k,∑ p∈q02 x h j0,(1/((p:ℝ)^2))
   <= ∑ _j0∈q0i J k,(3/pMin):=qc fun j0 hj0=>by{
have k1:∑ p∈q02 x h j0,(1/((p:ℝ)^2))<=(1/pMin)*∑ p∈q02 x h j0,(1/(p:ℝ)):=by
 rw[qd];refine qc fun p hp=>?_;have hg:pMin<=(p:ℝ):=h0 j0 hj0 p hp;have hr:(0:ℝ)<(p:ℝ):=y6 v hg;rw[one_div_mul_one_div,sq];exact gh (by positivity) (q7 hg hr.le)
calc _ <=(1/pMin)*3:=k1.trans (q5 (o j0 hj0).2 (by positivity))
 _ = 3/pMin:=by ring}
 _ = (k:ℝ)*(3/pMin):=by rw[qz,l,w4]
 _ = 3*(k:ℝ)/pMin:=by ring}
 have js:=qkx (L:=L) (Y:=Y) (MN:=((M*N:ℕ):ℝ)) (pMin:=pMin)
  (activeV_val:=q27 x h k J) (Cα:=max C_alpha 1) (Cβ:=L^C_beta) (A0:=A0) (A_pos:=A_pos)
  (k:=k) (J_aux:=J_aux) jt kd (by exact_mod_cast yf hM hN) v (by positivity) (by positivity)
  hv hw h4 hn hf (h3.trans ((qg hy (by norm_num)).trans_eq (za _)))
  hq _ (qw fun _ _=>by positivity) j2
 refine z.trans ?_;have ho:((4*(M*N):ℕ):ℝ)=4*((M*N:ℕ):ℝ):=by push_cast;ring
 simpa only [ho] using js
lemma qfy_subexp {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
   (h0x:q7f Θ) (Ch:ℕ) (hCh:1<=Ch)
   {C_alpha C_beta:ℝ} (bi:0<=C_alpha) (hf:0<=C_beta) (A:ℝ) :
   ∃ k:ℕ,1<=k/\∃ A0:ℝ,0<=A0/\∃ x0:ℕ,16<=x0/\∀ x h M N:ℕ,∀ J:Finset ℕ,∀ α β:ℕ->ℂ,∀ j:ℤ,x0<=x->1<=h->h<=Ch*x->1<=M->1<=N->x<=4*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ)->J∈(qi (q6j x)).powersetCard (3*k)->(∀ m∈q8 M (2*M),‖α m‖<=C_alpha)->(∀ m∈q8 M (2*M),α m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p)->(∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^C_beta)->(∀ n∈q8 N (2*N),β n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p)->‖q5c x h k J M N α β j A0‖<=((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-A):=by
 let A_pos:ℝ:=max A 0;let C_exp:ℝ:=C_beta+1;let E0:ℝ:=A_pos+4*C_exp+2;let A0:ℝ:=E0+7;let k:ℕ:=⌈20*(E0+6)⌉₊+10;let δ0:ℝ:=q0z Θ/4;let c_crude:ℝ:=(k:ℝ)+3*A0+10;have j1:0<=A_pos:=vf A 0;have c1:0<=C_exp:=by dsimp[C_exp];linarith only [hf]
 have hE0:0<=E0:=by dsimp[E0];linarith only [j1,c1]
 have bb:0<=A0:=by dsimp[A0];linarith only [hE0]
 have cv:1<=k:=by dsimp[k];omega
 have h16:10<=k:=by dsimp[k];omega
 have h0:0< δ0:=by dsimp[δ0];have hdp:=qb4 hΘhi;linarith only [hdp]
 have ht:δ0<=1:=by dsimp[δ0];have hdl:=qm3 hΘlo;linarith only [hdl]
 have hcc:(2/5:ℝ)*(k:ℝ)+3*A0< c_crude:=by dsimp[c_crude];linarith only [qf (α:=ℝ) k]
 have h03:0<=c_crude:=c9 (by positivity) hcc.le
 have h04:2/5+2*(E0+5)<(k:ℝ)/10:=by
   have h1:20*(E0+6)<=(⌈20*(E0+6)⌉₊:ℝ):=Nat.le_ceil _;have h0o:(k:ℝ)=(⌈20*(E0+6)⌉₊:ℝ)+10:=(by dsimp[k];push_cast;ring);linarith only [h1,h0o]
 obtain ⟨up,_,g1⟩:=q56 hΘlo hΘhi h0x;obtain ⟨C_rem,c2,h11⟩:=qff h0 ht;obtain ⟨C_br,h06,hBr⟩:=qjj h0 ht
 obtain ⟨L0,e1,w2⟩:=qne (k:=k) (Ch:=Ch) (δ0:=δ0)
   (C_alpha:=C_alpha) (C_beta:=C_beta) (A_pos:=A_pos) (C_exp:=C_exp) (E0:=E0) (A0:=A0)
   (c_crude:=c_crude) (C_rem:=C_rem) (C_br:=C_br) (C_hat:=q4y.C_hat)
   h0 hf j1 (by dsimp[C_exp];linarith only [hf]) hE0 bb hcc h04 c2 h06 q4y.hC_hat
 let x0:ℕ:=max (max up 64) (max (16*Ch+1) (⌈qb (2*L0)⌉₊+1));refine ⟨k,cv,A0,bb,x0,by dsimp[x0];omega,?_⟩
 intro x h M N J α β j hx hh hCh_x hM hN hMN_lo hMN_hi hM_ge hN_ge hJ hα_bd hα_supp hβ_bd hβ_supp;have he:16<=x:=by dsimp[x0] at hx;omega
 have h05:up<=x:=by dsimp[x0] at hx;omega
 have h1i:16*Ch+1<=x:=by dsimp[x0] at hx;omega
 have h1g:⌈qb (2*L0)⌉₊+1<=x:=by dsimp[x0] at hx;omega
 have h0s:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have ha:(0:ℝ)<((M*N:ℕ):ℝ):=wc.mpr (yf hM hN);set Lx:ℝ:=q3 (x:ℝ);set L:ℝ:=q3 ((M*N:ℕ):ℝ);set Y:ℝ:=(2:ℝ)^j
 have vu:2*L0<=Lx:=by{
have h6:qb (2*L0)<=(x:ℝ):=
  (Nat.le_ceil _).trans (by exact_mod_cast (by omega:⌈qb (2*L0)⌉₊<=x))
calc 2*L0=q3 (qb (2*L0)):=(cm _).symm
  _ <=Lx:=we (z1 _) h6}
 have js:8<=Lx:=by linarith only [e1,vu]
 have ji:=qnv he hMN_lo hMN_hi js;have wt:L0<=L:=by linarith only [vu,ji.1]
 have h7:=w2 L wt;have hL64:64<=L:=h7.hL64;have hL2:2<=L:=by linarith only [hL64]
 have jb:1<=L:=by linarith only [hL64]
 have h8:0< L:=by linarith only [hL64]
 have k1:0< Y:=by dsimp[Y];positivity
 by_cases hq:∀ a∈jx x h k J,jv j a=0
 . rw[qca (by omega:1<=x) hh hM hN J α β j A0 hq,gr]
   positivity
 push Not at hq
 obtain ⟨a0,ha0,h0m⟩:=hq;have h0f:J⊆qi (q6j x):=(qh.mp hJ).1;have ja:J.card=3*k:=(qh.mp hJ).2;have o:(q0i J k).card=k:=qb3 ja;have h4:∀ j0∈q0i J k,j0< q6j x:=fun j0 hj0=>vv.mp (h0f (q5m ja hj0))
 have h0n:h<=x^2:=by
   rw[sq];exact hCh_x.trans (yw x (by omega:Ch<=x))
 have hb:∀ j0∈q0i J k,(1/8:ℝ)<=∑ p∈q02 x h j0,(1/(p:ℝ))/\(∑ p∈q02 x h j0,(1/(p:ℝ)))<=3:=fun j0 hj0=>g1 x h h05 hh h0n j0 (h4 j0 hj0)
 have c4:∀ j0∈q0i J k,0< ∑ p∈q02 x h j0,(1/(p:ℝ)):=fun j0 hj0=>
   y6 (by norm_num) (hb j0 hj0).1
 have vw:=qg6 he J o h4 c4 ha0 h0m;have jt:(1/2:ℝ)*L<=Lx:=by linarith only [ji.2]
 have f5:Lx<=2*L:=by linarith only [ji.1]
 have hl:(1/2:ℝ)*L^(1/10:ℝ)<=Lx^(1/10:ℝ):=
   (qj8 h8.le (by norm_num) (by norm_num)).trans
     (z2 (by positivity) jt (by norm_num))
 have h9:Lx^(1/5:ℝ)<=2*L^(1/5:ℝ):=
   (z2 (by linarith only [js]) f5 (by norm_num)).trans
     (qh2 h8.le (by norm_num) (by norm_num))
 have wv:(1/2:ℝ)*L^(3/10:ℝ)<=Lx^(3/10:ℝ):=
   (qj8 h8.le (by norm_num) (by norm_num)).trans
     (z2 (by positivity) jt (by norm_num))
 have va:(1/4:ℝ)*qb (5*L^(1/10:ℝ))<=Y:=by{
have u3:(10:ℝ)<=(k:ℝ):=by exact_mod_cast h16
have h14:5*L^(1/10:ℝ)<=(k:ℝ)*Lx^(1/10:ℝ):=by
  have d3:0<=L^(1/10:ℝ):=vg h8.le _;nlinarith only [u3,hl,d3]
exact (q5 (w9.mpr h14) (by norm_num)).trans vw.1}
 have k0:Y<=qb (2*(k:ℝ)*L^(1/5:ℝ)):=by
   refine vw.2.trans (w9.mpr ?_);have hm:=q5 h9 (qf (α:=ℝ) k);linarith only [hm]
 have h07:1<=L^(5*A0):=y9 jb (by linarith only [bb])
 have hY1:1<=Y:=by linarith only [h07,va,h7.hY_big,qf (α:=ℝ) Ch]
 have uv:4*(Ch:ℝ)< Y:=by linarith only [h07,va,h7.hY_big]
 have w0:5*Y<(q1n x:ℝ):=by{
have h0l:qb (Lx^(3/10:ℝ))-1<(q1n x:ℝ):=by unfold q1n;linarith only [gb (qb (Lx^(3/10:ℝ)))]
have h0a:(6:ℝ)<=qb 2:=by
  have h2:=kv (by norm_num:(0:ℝ)<=2) 4
  simp[nh,wa] at h2;norm_num at h2;linarith only [h2]
have e2:1<=L^(1/5:ℝ):=y9 jb (by norm_num)
have ct:2+2*(k:ℝ)*L^(1/5:ℝ)<=Lx^(3/10:ℝ):=by
  have h6:2+2*(k:ℝ)*L^(1/5:ℝ)<=2*((k:ℝ)+1)*L^(1/5:ℝ):=(by nlinarith only [e2]);linarith only [h6,h7.hZ_cut,wv]
have h51:5*Y+1<=qb (Lx^(3/10:ℝ)):=
  calc 5*Y+1<=6*Y:=by linarith only [hY1]
   _ <=qb 2*qb (2*(k:ℝ)*L^(1/5:ℝ)):=ql h0a k0 k1.le (by positivity)
   _ = qb (2+2*(k:ℝ)*L^(1/5:ℝ)):=(bx _ _).symm
   _ <=qb (Lx^(3/10:ℝ)):=w9.mpr ct
linarith only [h51,h0l]}
 have hn:(1/2:ℝ)<=q3 2:=by{
rw[jj (by norm_num)]
have hsq:(qb (1/2:ℝ))^2<=(2:ℝ)^2:=by
  rw[sq,<-bx,show (1/2:ℝ)+1/2=1 by norm_num]
  have he1:=bn;norm_num;linarith only [he1]
nlinarith only [hsq,z1 (1/2:ℝ)]}
 have z:0< q3 2:=by linarith only [hn]
 have hu:q3 2<=1:=by
   rw[ea (by norm_num)];linarith only [dg (1:ℝ)]
 set J_aux:ℕ:=⌊L^(1/10:ℝ)⌋₊;set D_cnt:ℕ:=⌈(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2⌉₊+1;set R_target:ℕ:=max 16 (⌈14*(k:ℝ)*L^(3/10:ℝ)/q3 2⌉₊+1);set R_pow:ℕ:=Nat.clog 2 R_target;set R:ℕ:=2^R_pow;set P:=q3s (by omega:1<=x) J o c4
 set l:ℕ->Mod8bDynCfg:=fun D_idx=>
   { x:=x,h:=h,k:=k,M:=M,N:=N,J_aux:=J_aux,R_pow:=R_pow,D_idx:=D_idx,
     hx:=he,hh:=hh,hk:=cv,hM:=hM,hN:=hN,P:=P,
     hV_eq:=fun _=>rfl,hPoolCopH:=fun _ _ hp=>q5k hp,
     j:=j,A0:=A0,L:=L,hL:=hL2,b:=q4y,α:=α,β:=β }
 have h0e:L^(1/10:ℝ)<=(J_aux+1:ℝ):=(gb (L^(1/10:ℝ))).le;have h3:(J_aux:ℝ)<=L^(1/10:ℝ):=zu (by positivity)
 have h0d:(J_aux+1:ℝ)<=2*L^(1/10:ℝ):=by{
have h10:(1:ℝ)<=L^(1/10:ℝ):=y9 jb (by norm_num)
linarith only [h3,h10]}
 have j2:(D_cnt:ℝ)<=L:=by{
dsimp[D_cnt];push_cast;have vi:L^(1/10:ℝ)*L^(1/5:ℝ)=L^(3/10:ℝ):=(by rw[<-vh h8];congr 1;norm_num)
have h1b:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2<=4*(k:ℝ)*L^(3/10:ℝ):=by{
rw[vy z]
calc (k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)
  <= (k:ℝ)*L^(1/10:ℝ)*(2*L^(1/5:ℝ)):=
      ql (q5 h3 (qf _)) h9 (by positivity) (by positivity)
 _ = 2*(k:ℝ)*L^(3/10:ℝ):=by rw[<-vi];ring
 _ <=4*(k:ℝ)*L^(3/10:ℝ)*q3 2:=by{
have d1:0<=(k:ℝ)*L^(3/10:ℝ):=(by positivity);nlinarith only [hn,d1]}}
have vc:=cb (by positivity:(0:ℝ)<=(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2)
have h5:1<=L^(3/10:ℝ):=y9 jb (by norm_num)
linarith only [h1b,vc,h5,h7.hD_cnt]}
 have h0y:16<=R:=c9 (vk _ _) (Nat.le_pow_clog (by norm_num:1<2) R_target)
 have u1:(R_target:ℝ)<=(R:ℝ):=by exact_mod_cast (Nat.le_pow_clog (by norm_num:1<2) R_target)
 have h0j:L^(1/10:ℝ)<=(R:ℝ):=by{
have h6:14*(k:ℝ)*L^(3/10:ℝ)/q3 2<=(R_target:ℝ):=(Nat.le_ceil _).trans (kn.mpr (c9 (Nat.le_succ _) (vf 16 _)));have b4:L^(1/10:ℝ)<=L^(3/10:ℝ):=qg jb (by norm_num)
have h3':L^(3/10:ℝ)<=14*(k:ℝ)*L^(3/10:ℝ)/q3 2:=by
  rw[wd z];have u3:(1:ℝ)<=(k:ℝ):=(by exact_mod_cast cv);nlinarith only [u3,hu,vg h8.le (3/10:ℝ)]
linarith only [h6,b4,h3',u1]}
 have hR_le:(R:ℝ)<=L^(7/20:ℝ):=by{
have h0i:R<=2*R_target:=by{
dsimp[R]
cases hRp:R_pow with
| zero=>dsimp[R_target];omega
| succ m=>
 have hlt:2^m< R_target:=by
  by_contra hle;push Not at hle;have h1r:=(Nat.clog_le_iff_le_pow (by norm_num:1<2)).mpr hle
  dsimp[R_pow] at hRp;omega
 rw[pow_succ];omega}
have vc:=cb (by positivity:(0:ℝ)<=14*(k:ℝ)*L^(3/10:ℝ)/q3 2)
have h13:14*(k:ℝ)*L^(3/10:ℝ)/q3 2<=28*(k:ℝ)*L^(3/10:ℝ):=by
  rw[vy z];have d1:0<=(k:ℝ)*L^(3/10:ℝ):=(by positivity);nlinarith only [hn,d1]
have g2:(R_target:ℝ)<=(28*(k:ℝ)+18)*L^(3/10:ℝ):=by
  have h5:1<=L^(3/10:ℝ):=y9 jb (by norm_num)
  have h0p:(0:ℝ)<=(k:ℝ):=qf _;dsimp[R_target];push_cast;exact ty (by nlinarith only [h5,h0p]) (by nlinarith only [vc,h13,h5])
have h0z:(R:ℝ)<=2*(R_target:ℝ):=(by exact_mod_cast h0i);linarith only [h0z,g2,h7.hR_le]}
 have dt:∀ d:ℕ,(∀ i:Fin k,∀ p,p ∣ d->p∈P.pool i->True)->(d:ℝ)<=(∏ i:Fin k,(⌊qb (2*q12 x (q4k J o i))⌋₊:ℝ)^J_aux)->(d:ℝ)<(2:ℝ)^D_cnt:=fun d _ hd=>by{
have b0:(∏ i:Fin k,(⌊qb (2*q12 x (q4k J o i))⌋₊:ℝ)^J_aux)<=qb ((k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)):=by{
calc _ <=∏ _i:Fin k,(qb (Lx^(1/5:ℝ)))^J_aux:=
      f0 (fun _ _=>by positivity) fun i _=>
       qp (qf _)
        ((zu (z1 _).le).trans (w9.mpr (q57 he (h4 _ (q4v J o i))))) _
 _ = ((qb (Lx^(1/5:ℝ)))^J_aux)^k:=by rw[zr,wj,wn]
 _ = qb ((k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)):=by rw[<-gd,<-gd];congr 1;ring}
have d2:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)<(D_cnt:ℝ)*q3 2:=by
  have h6:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2<(D_cnt:ℝ):=(by dsimp[D_cnt];push_cast;linarith only [Nat.le_ceil ((k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2)]);exact (ma z).mp h6
have h08:(2:ℝ)^D_cnt=qb ((D_cnt:ℝ)*q3 2):=by
  rw[wy,rz,cl (by norm_num),qq]
rw[h08];exact sv (hd.trans b0) (od.mpr d2)}
 set pMin:ℝ:=qb (Lx^(1/10:ℝ));set pMax:ℕ:=⌊qb (Lx^(1/5:ℝ))⌋₊;have hv:qb ((1/2:ℝ)*L^(1/10:ℝ))<=pMin:=w9.mpr hl;have hr:∀ j0∈q0i J k,∀ p∈q02 x h j0,pMin<=(p:ℝ):=fun j0 hj0 p hp=>(q6e he (h4 j0 hj0) hp).2.2.1;have h0g:∀ i:Fin k,∀ p∈P.pool i,pMin<=(p:ℝ):=fun i p hp=>hr _ (q4v J o i) p hp;have h01:∀ i:Fin k,(1/8:ℝ)<=P.V i:=fun i=>(hb _ (q4v J o i)).1;have h00:∀ i:Fin k,P.V i<=3:=fun i=>(hb _ (q4v J o i)).2
 have u2:‖q5c x h k J M N α β j A0 - ∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
       (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
       ((l D_idx).D:ℂ)‖<=(1/4:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=
   qm1 (J_aux:=J_aux) (R_pow:=R_pow) (D_cnt:=D_cnt) (Ch:=Ch)
     he hh cv hM hN J o h4 hb α β j h7 hf j1 bb hY1 k0 w0
     h3 dt hv hr hα_bd hβ_bd hα_supp hβ_supp
 set x_ag:ℝ:=(Ch:ℝ)*(x:ℝ);set G:Mod8bGrid:=q65 x_ag δ0;set lam:Fin k->ℝ:=fun i=>q12 x (q4k J o i);set lamMin:ℝ:=Lx^(1/10:ℝ)
 have hg:16<=x_ag:=by{
dsimp[x_ag];have ho:(1:ℝ)<=(Ch:ℝ):=by exact_mod_cast hCh
have h1d:(16:ℝ)<=(x:ℝ):=(by exact_mod_cast he);nlinarith only [ho,h1d]}
 have hw:qb (L/2)<=x_ag:=by{
have h0r:qb (L/2)<=(x:ℝ):=by
  rw[<-cl h0s];exact w9.mpr (by linarith only [jt])
have ho:(1:ℝ)<=(Ch:ℝ):=(by exact_mod_cast hCh);dsimp[x_ag];nlinarith only [h0r,ho,z1 (L/2)]}
 have hy:x_ag<=((M*N:ℕ):ℝ)^2:=by{
have h0t:4*(Ch:ℝ)<=((M*N:ℕ):ℝ):=by
  have h1a:16*Ch<=4*(M*N):=(by omega);have h':(16:ℝ)*(Ch:ℝ)<=4*((M*N:ℕ):ℝ):=(by exact_mod_cast h1a);linarith only [h']
have vs:(x:ℝ)<=4*((M*N:ℕ):ℝ):=(by exact_mod_cast hMN_lo);dsimp[x_ag]
calc (Ch:ℝ)*(x:ℝ)<=(Ch:ℝ)*(4*((M*N:ℕ):ℝ)):=q5 vs (qf _)
  _ = (4*(Ch:ℝ))*((M*N:ℕ):ℝ):=by ring
  _ <=((M*N:ℕ):ℝ)*((M*N:ℕ):ℝ):=q7 h0t ha.le
  _ = ((M*N:ℕ):ℝ)^2:=(sq _).symm}
 have hi:x_ag^δ0<=(M:ℝ):=by{
calc x_ag^δ0<=(((M*N:ℕ):ℝ)^2)^δ0:=z2 (by linarith only [hg]) hy h0.le
  _ = ((M*N:ℕ):ℝ)^(q0z Θ/2):=by rw[<-qq,<-z3 ha.le];congr 1;dsimp[δ0];ring
  _ <=(M:ℝ):=hM_ge}
 have hj:x_ag^δ0<=(N:ℝ):=by{
calc x_ag^δ0<=(((M*N:ℕ):ℝ)^2)^δ0:=z2 (by linarith only [hg]) hy h0.le
  _ = ((M*N:ℕ):ℝ)^(q0z Θ/2):=by rw[<-qq,<-z3 ha.le];congr 1;dsimp[δ0];ring
  _ <=(N:ℝ):=hN_ge}
 have hz:2<=x_ag^δ0:=by{
have h6:qb (δ0*(L/2))<=x_ag^δ0:=by
  rw[show δ0*(L/2)=(L/2)*δ0 by ring,rz]
  exact z2 (z1 _).le hw h0.le
have h1e:(1:ℝ)<=δ0*(L/2):=(by linarith only [h7.hδL]);linarith only [h6,h1e,dg (δ0*(L/2))]}
 have h0c:∀ D_idx∈qi D_cnt,‖q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
       (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
       ((l D_idx).D:ℂ)‖<=(1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1):=fun D_idx hDmem=>by
   have h0w:D_idx< D_cnt:=vv.mp hDmem
   have hD1:1<=(l D_idx).D:=by{
change (1:ℝ)<=(2:ℝ)^D_idx;exact gi (by norm_num)}
   have vt:(l D_idx).D*(l D_idx).Y<=qb (7*(k:ℝ)*L^(3/10:ℝ)):=by{
change (2:ℝ)^D_idx*Y<=qb (7*(k:ℝ)*L^(3/10:ℝ))
have kd:(D_idx:ℝ)<=(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2+1:=by
 have h6:D_idx<=⌈(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2⌉₊:=(by dsimp[D_cnt] at h0w;omega);exact (kn.mpr h6).trans (cb (by positivity)).le
have dq:(2:ℝ)^D_idx<=qb (5*(k:ℝ)*L^(3/10:ℝ)):=by{
have h2p:(2:ℝ)^D_idx=qb ((D_idx:ℝ)*q3 2):=by
 rw[wy,rz,cl (by norm_num),qq]
rw[h2p];apply w9.mpr;have vi:L^(1/10:ℝ)*L^(1/5:ℝ)=L^(3/10:ℝ):=(by rw[<-vh h8];congr 1;norm_num)
have h6:(D_idx:ℝ)*q3 2<=(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)+q3 2:=by
 have hm:=q7 kd z.le;rwa[lk,div_mul_cancel₀ _ z.ne',zf] at hm
have b4:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)<=2*(k:ℝ)*L^(3/10:ℝ):=by
 calc _ <=(k:ℝ)*L^(1/10:ℝ)*(2*L^(1/5:ℝ)):=
       ql (q5 h3 (qf _)) h9 (by positivity) (by positivity)
     _ = 2*(k:ℝ)*L^(3/10:ℝ):=by rw[<-vi];ring
have h5:1<=L^(3/10:ℝ):=y9 jb (by norm_num)
have u3:(1:ℝ)<=(k:ℝ):=(by exact_mod_cast cv);nlinarith only [h6,b4,hu,h5,u3]}
have h02:Y<=qb (2*(k:ℝ)*L^(3/10:ℝ)):=k0.trans (w9.mpr (q5
  (qg jb (by norm_num)) (by positivity)))
calc (2:ℝ)^D_idx*Y<=qb (5*(k:ℝ)*L^(3/10:ℝ))*qb (2*(k:ℝ)*L^(3/10:ℝ)):=
      ql dq h02 k1.le (by positivity)
 _ = qb (7*(k:ℝ)*L^(3/10:ℝ)):=by rw[<-bx];congr 1;ring}
   have w1:((l D_idx).D*(l D_idx).Y)^(1/(2*((l D_idx).R:ℝ)))<=2:=by{
have h1f:(0:ℝ)<(R:ℝ):=wc.mpr (by omega)
have f6:14*(k:ℝ)*L^(3/10:ℝ)/q3 2<=(R:ℝ):=((Nat.le_ceil _).trans (kn.mpr (c9 (Nat.le_succ _) (vf 16 _)))).trans u1
have cs:7*(k:ℝ)*L^(3/10:ℝ)*(1/(2*(R:ℝ)))<=q3 2:=by
 rw[pw,vy (by positivity)]
 have h19:=(vy z).mp f6;have d1:0<=(k:ℝ)*L^(3/10:ℝ):=(by positivity);linarith only [h19,d1]
calc ((l D_idx).D*(l D_idx).Y)^(1/(2*(R:ℝ)))
  <= (qb (7*(k:ℝ)*L^(3/10:ℝ)))^(1/(2*(R:ℝ))):=
      z2 (qs (l D_idx).D_pos.le (l D_idx).Y_pos.le) vt (by positivity)
 _ = qb (7*(k:ℝ)*L^(3/10:ℝ)*(1/(2*(R:ℝ)))):=(rz _ _).symm
 _ <=qb (q3 2):=w9.mpr cs
 _ = 2:=cl (by norm_num)}
   have k2:(M:ℝ)<=(l D_idx).A_box:=by{
change (M:ℝ)<=(l D_idx).D*Y*(M:ℝ);have h0v:1<=(l D_idx).D*Y:=(by nlinarith only [hD1,hY1]);nlinarith only [h0v,qf (α:=ℝ) M]}
   have h15:(h:ℝ)<(l D_idx).A_box*(l D_idx).B_box:=by{
change (h:ℝ)<((l D_idx).D*Y*(M:ℝ))*(N:ℝ)
have h6:(h:ℝ)<=4*(Ch:ℝ)*((M*N:ℕ):ℝ):=by
 have ho:(h:ℝ)<=(Ch:ℝ)*(x:ℝ):=(by exact_mod_cast hCh_x);have vs:(x:ℝ)<=4*((M*N:ℕ):ℝ):=(by exact_mod_cast hMN_lo);nlinarith only [ho,vs,qf (α:=ℝ) Ch]
have b4:4*(Ch:ℝ)*((M*N:ℕ):ℝ)< Y*((M*N:ℕ):ℝ):=mul_lt_mul_of_pos_right uv ha;have h3':Y*((M*N:ℕ):ℝ)<=(l D_idx).D*Y*((M*N:ℕ):ℝ):=(by nlinarith only [hD1,b9 k1 ha]);have h4':(l D_idx).D*Y*((M*N:ℕ):ℝ)=((l D_idx).D*Y*(M:ℝ))*(N:ℝ):=(by push_cast;ring);linarith only [h6,b4,h3',h4']}
   have ab:(pMax:ℝ)<=qb (2*L^(1/5:ℝ)):=(zu (z1 _).le).trans (w9.mpr h9);have ug:∀ i:Fin k,∀ p∈P.pool i,p<=pMax:=fun i p hp=>Nat.le_floor (q6e he (h4 _ (q4v J o i)) hp).2.2.2
   have v3:((∏ i:Fin k,(P.pool i).card:ℕ):ℝ)<=qb (2*(k:ℝ)*L^(1/5:ℝ)):=by{
rw[d4]
calc ∏ i:Fin k,((P.pool i).card:ℝ)
  <= ∏ _i:Fin k,qb (2*L^(1/5:ℝ)):=f0 (fun _ _=>qf _) fun i _=>(qes x h (q4k J o i)).trans
        (w9.mpr ((q57 he (h4 _ (q4v J o i))).trans h9))
 _ = (qb (2*L^(1/5:ℝ)))^k:=by rw[zr,wj,wn]
 _ = qb (2*(k:ℝ)*L^(1/5:ℝ)):=by rw[<-gd];congr 1;ring}
   have a4:∀ i1 i2:Fin k,i1< i2->8*lam i1<=lam i2:=fun i1 i2 hlt=>by{
dsimp[lam];unfold q12;have h0q:=qpk ja o hlt
have h1c:(8:ℝ)*(2:ℝ)^(q4k J o i1)<=(2:ℝ)^(q4k J o i2):=by
 calc (8:ℝ)*(2:ℝ)^(q4k J o i1)
      = (2:ℝ)^(q4k J o i1+3):=by rw[pow_add];norm_num;ring
  _ <=(2:ℝ)^(q4k J o i2):=gg (by norm_num) h0q
have d3:0<=Lx^(1/10:ℝ):=vg (by linarith only [js]) _
nlinarith only [h1c,d3]}
   have uf:∀ i:Fin k,lamMin<=lam i:=fun i=>by{
dsimp[lamMin,lam];unfold q12;have h6:(1:ℝ)<=(2:ℝ)^(q4k J o i):=gi (by norm_num)
have d3:0<=Lx^(1/10:ℝ):=vg (by linarith only [js]) _
nlinarith only [h6,d3]}
   exact qh4 (l D_idx) G lam (Ch:=Ch) (pMax:=pMax)
     (x_ag:=x_ag) (δ0:=δ0) (C_alpha:=C_alpha) (C_beta:=C_beta) (A_pos:=A_pos)
     (C_exp:=C_exp) (E0:=E0) (c_crude:=c_crude) (C_rem:=C_rem) (C_br:=C_br)
     (pMin:=pMin) (lamMin:=lamMin) h7 h0 ht bi hf j1 c1
     hE0 bb h03 c2 h06 rfl rfl rfl hg hw
     (by
      change (h:ℝ)<=2*((Ch:ℝ)*(x:ℝ));have h6:(h:ℝ)<=(Ch:ℝ)*(x:ℝ):=(by exact_mod_cast hCh_x)
      linarith only [h6,hg])
     (hz.trans (hi.trans k2)) (hz.trans hj)
     (hi.trans k2) hj h15 h0y hR_le h0j h0e h0d hD1 va k0
     vt w1 h01 h00 hv (fun i p=>h0g i p.1 p.2) ab ug
     v3 (fun i=>by dsimp[lam];unfold q12;positivity) a4
     (fun i=>qes x h (q4k J o i))
     (fun i p=>(q6e he (h4 _ (q4v J o i)) p.2).1)
     uf hl
     (fun v _=>qov (l D_idx) (by positivity) (by positivity)
      (fun m hm=>(hα_bd m hm).trans (vk _ _)) hβ_bd v)
     h11 hBr
 have c3:‖∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
      (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
      ((l D_idx).D:ℂ)‖<=(1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by
   have v1:L*L^(-A_pos-1)=L^(-A_pos):=by{
calc L*L^(-A_pos-1)=L^(1:ℝ)*L^(-A_pos-1):=by rw[za]
 _ = L^(1+(-A_pos-1)):=by rw[<-vh h8]
 _ = L^(-A_pos):=by congr 1;ring}
   calc _ <=∑ D_idx∈qi D_cnt,‖q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
            (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
            ((l D_idx).D:ℂ)‖:=zh _ _
     _ <=∑ _D_idx∈qi D_cnt,((1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1)):=qc h0c
     _ = (D_cnt:ℝ)*((1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1)):=by rw[qz,ky,w4]
     _ <=L*((1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1)):=
       q7 j2 (by positivity)
     _ = (1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by rw[<-v1];ring
 have h0h:q5c x h k J M N α β j A0=(q5c x h k J M N α β j A0 - ∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/((l D_idx).D:ℂ))+∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
       (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
       ((l D_idx).D:ℂ):=by ring
 have f4:L^(-A_pos)<=L^(-A):=
   qg jb (by dsimp[A_pos];linarith only [vk A 0])
 calc ‖q5c x h k J M N α β j A0‖
     <= (1/4:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos)+(1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by rw[h0h];exact (k9 _ _).trans (zb u2 c3)
   _ <=((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by nlinarith only [b9 ha k1,vg h8.le (-A_pos)]
   _ <=((M*N:ℕ):ℝ)*Y*L^(-A):=q5 f4 (by positivity)
end Mod8b3MinorSec6
end GoldbachMod8bSubexp
end

namespace GoldbachMod8Subexp
open Complex Finset BigOperators ArithmeticFunction
open scoped Classical
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a GoldbachMod8b GoldbachMod8bSubexp GoldbachSubexpMajor
noncomputable section
private lemma qck:(1/2:ℝ)<=q3 2:=by{
have i:qb (1/2:ℝ)<=2:=by
 have l:qb (1/2:ℝ)*qb (1/2:ℝ)=qb 1:=by rw[<-bx];norm_num
 nlinarith [bn,z1 (1/2:ℝ)]
calc (1/2:ℝ)=q3 (qb (1/2:ℝ)):=(cm _).symm
 _ <=q3 2:=we (z1 _) i}
private lemma qhp:q3 2<=1:=by
 calc q3 2<=q3 (qb 1):=
       we (by norm_num) (by linarith [dg (1:ℝ)])
  _ = 1:=cm 1
private lemma qgi {x ε:ℝ} (hx:0< x) (i:0< ε) :q3 x<=x^ε/ε:=by
 have l:q3 (x^ε)<=x^ε - 1:=dm (wx hx ε);rw[xd hx] at l;rw[wd i];linarith
private lemma qex (n:ℕ):(Nat.sqrt n:ℝ)<=(n:ℝ)^(1/2:ℝ):=by{
have i:(Nat.sqrt n:ℝ)^2<=(n:ℝ):=by
 exact_mod_cast (show Nat.sqrt n^2<=n by rw[sq];exact Nat.sqrt_le n)
calc (Nat.sqrt n:ℝ)=((Nat.sqrt n:ℝ)^2)^(1/2:ℝ):=by{
rw[<-qq,<-z3 (qf _)];norm_num}
 _ <=(n:ℝ)^(1/2:ℝ):=z2 (z4 _) i (by norm_num)}
private lemma qjx {n:ℕ} (v:4<=n) :((fg 2 n+1:ℕ):ℝ)<=3*q3 (n:ℝ):=by{
have i:(2:ℝ)^(fg 2 n)<=(n:ℝ):=by
 exact_mod_cast r8 2 (by omega:n≠0)
have l:=we (by positivity) i
rw[bf] at l
have o:1<=q3 (n:ℝ):=by
 calc (1:ℝ)=q3 (qb 1):=(cm 1).symm
  _ <=q3 (n:ℝ):=we (z1 1)
       (by linarith [bn,show (4:ℝ)<=(n:ℝ) by exact_mod_cast v])
push_cast;nlinarith [qck]}
private lemma qnt {t:ℝ} (v:0<=t) (m:ℕ) :t^m<=(wa m:ℝ)*qb t:=by{
have l:t^m/(wa m:ℝ)<=qb t:=(gn (f:=fun i=>t^i/(wa i:ℝ))
 (fun _ _=>by positivity) (vv.mpr (Nat.lt_succ_self m))).trans
 (kv v (m+1))
have o:(0:ℝ)<(wa m:ℝ):=by exact_mod_cast dj m
simpa[wy] using (vy o).mp l}
private lemma q54 (C A δ:ℝ) (hC:0<=C) (h7:0< δ) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->C*(q3 (x:ℝ))^A<=(x:ℝ)^δ:=by{
let m:ℕ:=⌈max A 0⌉₊+1;have l:(0:ℝ)<(m:ℝ):=by positivity
let ε:ℝ:=δ/(2*(m:ℝ));have h8:0< ε:=by positivity
let K:ℝ:=C*(1/ε)^m;let x0:ℕ:=max 16 (⌈(K+1)^(2/δ)⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩;have h4:16<=x:=(vk _ _).trans hx;have i:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
have h5:1<=q3 (x:ℝ):=by
 calc (1:ℝ)=q3 (qb 1):=(cm 1).symm
  _ <=q3 (x:ℝ):=we (z1 1)
       (by linarith [bn,show (16:ℝ)<=(x:ℝ) by exact_mod_cast h4])
have h6:(q3 (x:ℝ))^A<=(q3 (x:ℝ))^m:=by
 rw[<-qq];refine qg h5 ?_;have : max A 0<=(⌈max A 0⌉₊:ℝ):=Nat.le_ceil _;have : (⌈max A 0⌉₊:ℝ)<=(m:ℝ):=by dsimp[m];push_cast;linarith
 linarith [vk A 0]
have z:q3 (x:ℝ)<=(1/ε)*(x:ℝ)^ε:=by simpa[z7,wy] using qgi i h8
have h3:(q3 (x:ℝ))^m<=(1/ε)^m*(x:ℝ)^(δ/2):=by
 have h1:=qp (by linarith) z m
 rw[b6,<-qq ((x:ℝ)^ε) m,<-z3 i.le] at h1;have h0:ε*(m:ℝ)=δ/2:=by dsimp[ε];field_simp [l.ne']
 rwa[h0] at h1
have o:K<=(x:ℝ)^(δ/2):=by{
have v:(K+1)^(2/δ)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(K+1)^(2/δ)⌉₊<=x by
  have:=(vf 16 (⌈(K+1)^(2/δ)⌉₊+1)).trans hx;omega))
have h2:K+1<=(x:ℝ)^(δ/2):=by
 calc K+1=((K+1)^(2/δ))^(δ/2):=by{
rw[<-z3 (by dsimp[K];positivity)]
have : (2/δ)*(δ/2)=1:=(by field_simp [h7.ne']);rw[this,za]}
  _ <=(x:ℝ)^(δ/2):=z2 (by dsimp[K];positivity) v (by positivity)
linarith}
calc C*(q3 (x:ℝ))^A
  <= C*(q3 (x:ℝ))^m:=q5 h6 hC
 _ <=C*((1/ε)^m*(x:ℝ)^(δ/2)):=q5 h3 hC
 _ = K*(x:ℝ)^(δ/2):=by dsimp[K];ring
 _ <=(x:ℝ)^(δ/2)*(x:ℝ)^(δ/2):=q7 o (vg i.le _)
 _ = (x:ℝ)^δ:=by rw[<-vh i];congr 1;ring}
private lemma qd6 (C A α:ℝ) (hC:0<=C) (h3:0< α) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->C*(q3 (x:ℝ))^A<=qb ((q3 (x:ℝ))^α):=by{
let m:ℕ:=⌈(max A 0+1)/α⌉₊+1;let B:ℝ:=(C+1)*(wa m:ℝ);let x0:ℕ:=max 16 (⌈qb (B+2)⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩
have o:qb (B+2)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb (B+2)⌉₊<=x by
  have:=(vf 16 (⌈qb (B+2)⌉₊+1)).trans hx;omega))
have hL_ge:B+2<=q3 (x:ℝ):=by
 calc B+2=q3 (qb (B+2)):=(cm _).symm
  _ <=q3 (x:ℝ):=we (z1 _) o
have z:0< B:=by positivity
have h0:1<=q3 (x:ℝ):=by linarith
have i:0< q3 (x:ℝ):=by linarith
have hf:(0:ℝ)<(wa m:ℝ):=by exact_mod_cast dj m
have l:(q3 (x:ℝ))^(α*(m:ℝ))/(wa m:ℝ)<=qb ((q3 (x:ℝ))^α):=by
 rw[vy hf,z3 i.le,qq];simpa[wy] using qnt (vg i.le α) m
have h4:max A 0+1<=α*(m:ℝ):=by
 have h1:(max A 0+1)/α<=(m:ℝ):=by
  have:=Nat.le_ceil ((max A 0+1)/α);have : (⌈(max A 0+1)/α⌉₊:ℝ)<=(m:ℝ):=(by dsimp[m];push_cast;linarith);linarith
 simpa[wy] using (vy h3).mp h1
have v:(q3 (x:ℝ))^(A+1)<=(q3 (x:ℝ))^(α*(m:ℝ)):=
 qg h0 (by linarith [vk A 0])
calc C*(q3 (x:ℝ))^A
  <= (q3 (x:ℝ)/(wa m:ℝ))*(q3 (x:ℝ))^A:=by{
refine q7 ?_ (vg i.le _);rw[wd hf];dsimp[B] at hL_ge;nlinarith}
 _ = (q3 (x:ℝ))^(A+1)/(wa m:ℝ):=by rw[vh i,za];ring
 _ <=(q3 (x:ℝ))^(α*(m:ℝ))/(wa m:ℝ):=qm v hf.le
 _ <=qb ((q3 (x:ℝ))^α):=l}
private lemma q9x (C α δ:ℝ)
  (hC:0<=C) (hg:0< α) (hi:α<1) (ha:0< δ) :
  ∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->C*qb ((q3 (x:ℝ))^α)<=(x:ℝ)^δ:=by
 let i:ℝ:=1 - α;have h8:0< i:=by dsimp[i];linarith
 let B:ℝ:=max (2/δ) (q3 (C+1)*(2/δ));let L0:ℝ:=max 2 ((max B 1)^(1/i)+2/δ+2);let x0:ℕ:=max 16 (⌈qb L0⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩;have hf:16<=x:=(vk _ _).trans hx;have h0:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have h5:qb L0<=(x:ℝ):=
  (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb L0⌉₊<=x by
   have:=(vf 16 (⌈qb L0⌉₊+1)).trans hx;omega))
 have hL_ge:L0<=q3 (x:ℝ):=by
  calc L0=q3 (qb L0):=(cm _).symm
   _ <=q3 (x:ℝ):=we (z1 _) h5
 have hl:2<=q3 (x:ℝ):=(vk 2 _).trans hL_ge;have v:0< q3 (x:ℝ):=by linarith
 have o:max B 1<=(q3 (x:ℝ))^i:=by{
have h1:(max B 1)^(1/i)<=q3 (x:ℝ):=by
 have : (max B 1)^(1/i)+2/δ+2<=L0:=vf _ _;have : 0<2/δ:=(by positivity);linarith
calc max B 1=((max B 1)^(1/i))^i:=by{
rw[<-z3 (by positivity)]
have : (1/i)*i=1:=(by field_simp [h8.ne']);rw[this,za]}
 _ <=(q3 (x:ℝ))^i:=z2 (by positivity) h1 h8.le}
 have hb:(q3 (x:ℝ))^α<=(δ/2)*q3 (x:ℝ):=by{
have h2:2/δ<=(q3 (x:ℝ))^i:=(vk _ _).trans ((vk _ _).trans o);have z:=q5 h2 (vg v.le α);rw[<-vh v,show α+i=1 by dsimp[i];ring,za] at z
have h4:(2/δ)*(δ/2)=1:=by field_simp [ha.ne']
have h3:=q7 z (by positivity:0<=δ/2)
rw[w8,h4,wh] at h3;linarith}
 have h6:q3 (C+1)<=(δ/2)*q3 (x:ℝ):=by{
have h1:q3 (C+1)*(2/δ)<=(q3 (x:ℝ))^i:=(vf _ _).trans ((vk _ _).trans o)
have l:(q3 (x:ℝ))^i<=q3 (x:ℝ):=by
 have h9:i<=1:=by dsimp[i];linarith
 have h1:(q3 (x:ℝ))^i<=(q3 (x:ℝ))^(1:ℝ):=
     qg (by linarith) h9
 rwa[za] at h1
have h3:=q7 (h1.trans l) (by positivity:0<=δ/2)
have h4:(2/δ)*(δ/2)=1:=by field_simp [ha.ne']
rw[w8,h4,wh] at h3;linarith}
 calc C*qb ((q3 (x:ℝ))^α)
   <= (C+1)*qb ((q3 (x:ℝ))^α):=
       q7 (by linarith) (z1 _).le
  _ = qb (q3 (C+1)+(q3 (x:ℝ))^α):=by{
rw[bx,cl (by linarith)]}
  _ <=qb (δ*q3 (x:ℝ)):=w9.mpr (by linarith)
  _ = (x:ℝ)^δ:=by rw[gv h0,wy]
private lemma qdk (m:ℕ) (hm:1<=m) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->(q3 (q3 (x:ℝ)))^m<=q3 (x:ℝ):=by{
let ε:ℝ:=1/(2*(m:ℝ));have h5:0< ε:=by positivity
let K:ℝ:=(1/ε)^m;let L0:ℝ:=max 4 (K^2+1);let x0:ℕ:=max 16 (⌈qb L0⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩
have v:qb L0<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb L0⌉₊<=x by
  have:=(vf 16 (⌈qb L0⌉₊+1)).trans hx;omega))
have hL_ge:L0<=q3 (x:ℝ):=by
 calc L0=q3 (qb L0):=(cm _).symm
  _ <=q3 (x:ℝ):=we (z1 _) v
have h7:4<=q3 (x:ℝ):=(vk 4 _).trans hL_ge;have i:0< q3 (x:ℝ):=by linarith
have l:0<=q3 (q3 (x:ℝ)):=w7 (by linarith)
have h0:q3 (q3 (x:ℝ))<=(1/ε)*(q3 (x:ℝ))^ε:=by simpa[z7,wy] using qgi i h5
have h3:(q3 (q3 (x:ℝ)))^m<=K*(q3 (x:ℝ))^(1/2:ℝ):=by
 have h1:=qp l h0 m;rw[b6,<-qq ((q3 (x:ℝ))^ε) m,<-z3 i.le] at h1
 have h2:ε*(m:ℝ)=1/2:=by
  dsimp[ε];have h4:(m:ℝ)≠0:=(by positivity);field_simp [h4]
 rwa[h2] at h1
have o:K<=(q3 (x:ℝ))^(1/2:ℝ):=by
 have z:K^2<=q3 (x:ℝ):=by linarith [vf 4 (K^2+1)]
 calc K=(K^2)^(1/2:ℝ):=by{
rw[<-qq,<-z3 (by dsimp[K];positivity)];norm_num}
  _ <=(q3 (x:ℝ))^(1/2:ℝ):=z2 (z4 _) z (by norm_num)
calc (q3 (q3 (x:ℝ)))^m
  <= K*(q3 (x:ℝ))^(1/2:ℝ):=h3
 _ <=(q3 (x:ℝ))^(1/2:ℝ)*(q3 (x:ℝ))^(1/2:ℝ):=q7 o (vg i.le _)
 _ = q3 (x:ℝ):=by rw[<-vh i];norm_num}
private lemma qbd (x:ℕ) (hx:2<=x) :(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n)<=((Nat.sqrt x*(fg 2 x+1):ℕ):ℝ)*q3 (x:ℝ):=by{
let S:=(q9 1 x).filter (fun n=>¬ vm n/\IsPrimePow n);let B:=((q9 1 (Nat.sqrt x)) ×ˢ (q9 2 (fg 2 x))).image (fun pm=>pm.1^pm.2)
have h4:S⊆B:=by{
intro n v
rcases q4.mp v with ⟨hnIcc,hnNP,hnPP⟩
have h3:n<=x:=(qk.mp hnIcc).2;obtain ⟨p,k,i,h7,rfl⟩:=(isPrimePow_nat_iff n).mp hnPP
have h0:2<=k:=by
 by_contra hlt;have h6:k=1:=by omega
 subst h6;rw[pow_one] at hnNP;exact hnNP i
have z:p<=Nat.sqrt x:=Nat.le_sqrt.mpr <|
 (show p*p=p^2 by rw[sq]).trans_le ((gc i.pos h0).trans h3)
have o:k<=fg 2 x:=Nat.le_log_of_pow_le (by norm_num) <|
 (p5 i.two_le k).trans h3
exact vl.mpr ⟨(p,k),v9.mpr ⟨qk.mpr ⟨i.pos,z⟩,qk.mpr ⟨h0,o⟩⟩,rfl⟩}
have l:S.card<=Nat.sqrt x*(fg 2 x+1):=by
 calc S.card<=B.card:=wk h4
  _ <=((q9 1 (Nat.sqrt x)) ×ˢ (q9 2 (fg 2 x))).card:=dh
  _ = (q9 1 (Nat.sqrt x)).card*(q9 2 (fg 2 x)).card:=fo _ _
  _ <=Nat.sqrt x*(fg 2 x+1):=mw (by simp) (by simp;omega)
have h5:(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n)=∑ n∈S,vonMangoldt n:=by{
symm
refine bj (fun n v=>by
 rcases q4.mp v with ⟨h1,h2,_⟩;exact q4.mpr ⟨h1,h2⟩)
 (fun n v hnS=>by
 rcases q4.mp v with ⟨h1,h2⟩
 exact e6.mpr fun hpp=>hnS (q4.mpr ⟨h1,h2,hpp⟩))}
rw[h5]
calc ∑ n∈S,vonMangoldt n
  <= ∑ _n∈S,q3 (x:ℝ):=qc fun n v=>by{
have h1:=qk.mp (q4.mp v).1
exact n4.trans
 (we (by exact_mod_cast h1.1) (by exact_mod_cast h1.2))}
 _ = (S.card:ℝ)*q3 (x:ℝ):=by rw[qz,w4]
 _ <=((Nat.sqrt x*(fg 2 x+1):ℕ):ℝ)*q3 (x:ℝ):=
      q7 (by exact_mod_cast l)
       (w7 (by exact_mod_cast (by omega:1<=x)))}
private lemma qpb {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (z:q7f Θ) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->(3/4:ℝ)*(x:ℝ)<=(∑ n∈q9 1 x,vonMangoldt n)/\(∑ n∈q9 1 x,vonMangoldt n)<=(5/4:ℝ)*(x:ℝ):=by{
obtain ⟨C,h6,h5⟩:=qbb hΘlo hΘhi z;let δ:ℝ:=9*(1 - Θ)/20;have h8:0< δ:=by dsimp[δ];linarith
obtain ⟨x1,hd,h2⟩:=q54 (16*C) 2 δ (by positivity) h8
refine ⟨max 16 x1,vk _ _,fun x hx=>?_⟩;have ha:16<=x:=(vk _ _).trans hx;have l:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
have h1:=h5 1 1 x (by norm_num) (eo 1) (by omega)
have o:(qi (x+1)).filter (fun k=>k % 1=1 % 1)=qi (x+1):=by ext k;simp[Nat.mod_one]
have i:(∑ k∈qi (x+1),vonMangoldt k)=∑ k∈q9 1 x,vonMangoldt k:=by
 have h1:qi (x+1)=insert 0 (q9 1 x):=by ext k;simp only[vv,wz,qk];omega
 rw[h1,yv (by simp),ArithmeticFunction.map_zero,m7]
rw[o,i,Nat.totient_one,b8,div_one,wh] at h1
have v:q3 (2*(x:ℝ))<=2*q3 (x:ℝ):=by
 rw[dv (by norm_num) l.ne']
 linarith [we (by norm_num) (by exact_mod_cast (by omega:2<=x):(2:ℝ)<=(x:ℝ))]
have h0:C*(x:ℝ)^(q11 Θ)*(q3 (2*(x:ℝ)))^2<=(1/4:ℝ)*(x:ℝ):=by{
have h7:(q3 (2*(x:ℝ)))^2<=4*(q3 (x:ℝ))^2:=by
 have : 0<=q3 (2*(x:ℝ)):=w7 (by exact_mod_cast (by omega:1<=2*x))
 nlinarith
have hL:=h2 x ((vf 16 x1).trans hx);have h3:q11 Θ+δ=1:=by dsimp[q11,δ];ring
calc C*(x:ℝ)^(q11 Θ)*(q3 (2*(x:ℝ)))^2
  <= C*(x:ℝ)^(q11 Θ)*(4*(q3 (x:ℝ))^2):=
      q5 h7 (by positivity)
 _ = (1/4:ℝ)*(x:ℝ)^(q11 Θ)*(16*C*(q3 (x:ℝ))^(2:ℝ)):=by rw[k8];ring
 _ <=(1/4:ℝ)*(x:ℝ)^(q11 Θ)*(x:ℝ)^δ:=
      q5 hL (by positivity)
 _ = (1/4:ℝ)*(x:ℝ)^(q11 Θ+δ):=by rw[w8,<-vh l]
 _ = (1/4:ℝ)*(x:ℝ):=by rw[h3,za]}
have h9:=d5.mp (h1.trans h0);exact ⟨by linarith,by linarith⟩}
private lemma qko {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (h7:q7f Θ) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->(x:ℝ)/(2*q3 (x:ℝ))<=(((q9 1 x).filter vm).card:ℝ)/\(((q9 1 x).filter vm).card:ℝ)<=4*(x:ℝ)/q3 (x:ℝ):=by{
obtain ⟨x1,hz,hd⟩:=qpb hΘlo hΘhi h7;obtain ⟨x2,j0,z⟩:=q54 16 2 (1/2:ℝ) (by norm_num) (by norm_num)
refine ⟨max (max 16 x1) x2,(vk 16 x1).trans (vk _ _),fun x hx=>?_⟩;have hg:16<=x:=((vk 16 x1).trans (vk _ _)).trans hx;have i:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
have v:0< q3 (x:ℝ):=fb (by exact_mod_cast (by omega:1< x))
have hw:1<=q3 (x:ℝ):=by{
calc (1:ℝ)=q3 (qb 1):=(cm 1).symm
 _ <=q3 (x:ℝ):=we (z1 1)
      (by linarith [bn,show (16:ℝ)<=(x:ℝ) by exact_mod_cast hg])}
obtain ⟨hl,hj⟩:=hd x (((vf 16 x1).trans (vk _ _)).trans hx)
have hi:(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n)<=(1/4:ℝ)*(x:ℝ):=by{
have hq:=qbd x (by omega)
have h3:=z x ((vf _ _).trans hx)
calc ∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n
  <= (Nat.sqrt x:ℝ)*((fg 2 x+1:ℕ):ℝ)*q3 (x:ℝ):=by simpa[zj,w8] using hq
 _ <=(x:ℝ)^(1/2:ℝ)*(3*q3 (x:ℝ))*q3 (x:ℝ):=by{
have h1:=qex x;have h2:=qjx (by omega:4<=x)
gcongr}
 _ = (3/16:ℝ)*(x:ℝ)^(1/2:ℝ)*(16*(q3 (x:ℝ))^(2:ℝ)):=by rw[k8];ring
 _ <=(3/16:ℝ)*(x:ℝ)^(1/2:ℝ)*(x:ℝ)^(1/2:ℝ):=
      q5 h3 (by positivity)
 _ = (3/16:ℝ)*(x:ℝ):=by rw[w8,<-vh i];norm_num
 _ <=(1/4:ℝ)*(x:ℝ):=by linarith}
have hm:(∑ n∈q9 1 x,vonMangoldt n)=(∑ p∈(q9 1 x).filter vm,vonMangoldt p)+(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n):=(bw _ _ _).symm;constructor
. have h5:(∑ p∈(q9 1 x).filter vm,vonMangoldt p)<=(((q9 1 x).filter vm).card:ℝ)*q3 (x:ℝ):=by
   calc ∑ p∈(q9 1 x).filter vm,vonMangoldt p
        <= ∑ _p∈(q9 1 x).filter vm,q3 (x:ℝ):=qc fun p hp=>by{
have h1:=qk.mp (q4.mp hp).1
exact n4.trans
 (we (by exact_mod_cast h1.1) (by exact_mod_cast h1.2))}
    _ = (((q9 1 x).filter vm).card:ℝ)*q3 (x:ℝ):=by rw[qz,w4]
  rw[vy (by positivity:0<2*q3 (x:ℝ))]
  nlinarith
. let S_lo:=((q9 1 x).filter vm).filter (fun p=>p<=Nat.sqrt x);let S_hi:=((q9 1 x).filter vm).filter (fun p=>¬ (p<=Nat.sqrt x));have l:((q9 1 x).filter vm).card=S_lo.card+S_hi.card:=(el _).symm
  have h9:(S_lo.card:ℝ)<=(x:ℝ)^(1/2:ℝ):=by{
have he:S_lo⊆q9 1 (Nat.sqrt x):=fun p hp=>by
 have h1:=q4.mp hp;exact qk.mpr ⟨(qk.mp (q4.mp h1.1).1).1,h1.2⟩
exact (show (S_lo.card:ℝ)<=(Nat.sqrt x:ℝ) by
 exact_mod_cast (wk he).trans (by simp)).trans (qex x)}
  have h6:(S_hi.card:ℝ)*((1/2:ℝ)*q3 (x:ℝ))<=∑ n∈q9 1 x,vonMangoldt n:=by{
calc (S_hi.card:ℝ)*((1/2:ℝ)*q3 (x:ℝ))
     = ∑ _p∈S_hi,((1/2:ℝ)*q3 (x:ℝ)):=by rw[qz,w4]
 _ <=∑ p∈S_hi,vonMangoldt p:=qc fun p hp=>by{
have h1:=q4.mp hp;have hr:vm p:=(q4.mp h1.1).2;rw[ArithmeticFunction.vonMangoldt_apply_prime hr]
have hb:(x:ℝ)^(1/2:ℝ)<=(p:ℝ):=by
 have hy:Nat.sqrt x< p:=Nat.lt_of_not_ge h1.2;have hv:x<=p^2:=(by rw[sq];have:=Nat.lt_succ_sqrt x;nlinarith)
 calc (x:ℝ)^(1/2:ℝ)<=((p:ℝ)^2)^(1/2:ℝ):=
       z2 i.le (by exact_mod_cast hv) (by norm_num)
  _ = (p:ℝ):=by rw[<-qq,<-z3 (qf _)];norm_num
have ho:=we (wx i _) hb;rw[xd i] at ho;linarith}
 _ <=∑ n∈q9 1 x,vonMangoldt n:=wu
       ((zp _ _).trans (zp _ _))
       (fun _ _ _=>yj)}
  have o:(x:ℝ)^(1/2:ℝ)<=(x:ℝ)/q3 (x:ℝ):=by{
rw[wd v];have h3:=z x ((vf _ _).trans hx);have h4:q3 (x:ℝ)<=16*(q3 (x:ℝ))^(2:ℝ):=(by rw[k8];nlinarith)
calc (x:ℝ)^(1/2:ℝ)*q3 (x:ℝ)
     <= (x:ℝ)^(1/2:ℝ)*(16*(q3 (x:ℝ))^(2:ℝ)):=
      q5 h4 (by positivity)
 _ <=(x:ℝ)^(1/2:ℝ)*(x:ℝ)^(1/2:ℝ):=
      q5 h3 (by positivity)
 _ = (x:ℝ):=by rw[<-vh i];norm_num}
  rw[l,li];have h8:(S_hi.card:ℝ)<=(5/2:ℝ)*(x:ℝ)/q3 (x:ℝ):=(by rw[wd v];linarith);have hf:=zb (h9.trans o) h8;have ha:0<=(x:ℝ)/q3 (x:ℝ):=yx i.le v.le
  have ht:(x:ℝ)/q3 (x:ℝ)+5/2*(x:ℝ)/q3 (x:ℝ)=
    (7/2:ℝ)*((x:ℝ)/q3 (x:ℝ)):=by ring
  have hu:4*(x:ℝ)/q3 (x:ℝ)=4*((x:ℝ)/q3 (x:ℝ)):=(by ring);linarith}
private lemma qcp {u h:ℕ} (hu:16<=u)
  (v:(((q9 1 (2*u)).filter vm).card:ℝ)<=4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ)) :
  |∑ p∈(q8 u (2*u)).filter vm,(moebius (p+h):ℝ)|<=
   |∑ n∈q8 u (2*u),vonMangoldt n*(moebius (n+h):ℝ)| / q3 (u:ℝ)+
   ((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ)/q3 (u:ℝ)+
   8*(u:ℝ)/(q3 (u:ℝ))^2:=by
 have o:(0:ℝ)<(u:ℝ):=by exact_mod_cast (by omega:0< u)
 have i:0< q3 (u:ℝ):=fb (by exact_mod_cast (by omega:1< u))
 have ha:(∑ n∈q8 u (2*u),vonMangoldt n*(moebius (n+h):ℝ))=(∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (p+h):ℝ))+(∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (n+h):ℝ)):=(bw _ _ _).symm
 have z:(∑ p∈(q8 u (2*u)).filter vm,(moebius (p+h):ℝ))=(∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (p+h):ℝ))/q3 (u:ℝ)+(∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (p+h):ℝ)):=by
  rw[ls,<-zc];exact q6 rfl fun _ _=>by ring
 have hd:|∑ p∈(q8 u (2*u)).filter vm,(moebius (p+h):ℝ)|<=
   |∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (p+h):ℝ)| / q3 (u:ℝ)+
   |∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (p+h):ℝ)|:=by
  rw[z]
  calc _ <=|((∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (p+h):ℝ))/q3 (u:ℝ))|+
        |∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (p+h):ℝ)|:=
        lf _ _
   _ = _:=by rw[fu,wi i]
 have h3:|∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (p+h):ℝ)|<=
   |∑ n∈q8 u (2*u),vonMangoldt n*(moebius (n+h):ℝ)|+
   |∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (n+h):ℝ)|:=by
  have : (∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (p+h):ℝ))=(∑ n∈q8 u (2*u),vonMangoldt n*(moebius (n+h):ℝ)) -
    (∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (n+h):ℝ)):=by linarith
  rw[this];exact abs_sub _ _
 have hb:|∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (n+h):ℝ)|<=((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ):=by{
calc _ <=∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),|vonMangoldt n*(moebius (n+h):ℝ)|:=zv _ _
 _ <=∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n:=qc fun n _=>by{
rw[gk,vz yj];have h6:|(moebius (n+h):ℝ)|<=1:=(by exact_mod_cast yh (n:=n+h));nlinarith [yj (n:=n)]}
 _ <=∑ n∈(q9 1 (2*u)).filter (fun n=>¬ vm n),vonMangoldt n:=wu
        (xu _ (fun n hn=>qk.mpr ⟨by have:=(qr.mp hn).1;omega,(qr.mp hn).2⟩))
        (fun _ _ _=>yj)
 _ <=((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ):=
       qbd (2*u) (by omega)}
 have h4:|∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (p+h):ℝ)|<=8*(u:ℝ)/(q3 (u:ℝ))^2:=by{
have h9:(q8 u (2*u)).filter vm⊆(q9 1 (2*u)).filter vm:=
 xu _ (fun p hp=>qk.mpr ⟨by have:=(qr.mp hp).1;omega,(qr.mp hp).2⟩)
calc _ <=∑ p∈(q8 u (2*u)).filter vm,|(1-vonMangoldt p/q3 (u:ℝ))*(moebius (p+h):ℝ)|:=zv _ _
 _ <=∑ _p∈(q8 u (2*u)).filter vm,(1/q3 (u:ℝ)):=qc fun p hp=>by{
have h0:=(q4.mp hp).1;have h7:vm p:=(q4.mp hp).2;rw[ArithmeticFunction.vonMangoldt_apply_prime h7,gk];have h6:|(moebius (p+h):ℝ)|<=1:=(by exact_mod_cast yh (n:=p+h))
have h8:q3 (u:ℝ)<=q3 (p:ℝ):=
 we o (by exact_mod_cast (qr.mp h0).1.le)
have he:q3 (p:ℝ)<=q3 (u:ℝ)+q3 2:=by
 calc q3 (p:ℝ)<=q3 ((2*u:ℕ):ℝ):=
       we (by exact_mod_cast h7.pos) (by exact_mod_cast (qr.mp h0).2)
   _ = q3 (u:ℝ)+q3 2:=by{
rw[zj,l4,dv (by norm_num) o.ne'];ring}
have h2:|1-q3 (p:ℝ)/q3 (u:ℝ)|<=1/q3 (u:ℝ):=by{
rw[d5];constructor
. have : q3 (p:ℝ)/q3 (u:ℝ)<=1+1/q3 (u:ℝ):=by
   rw[show 1+1/q3 (u:ℝ)=(q3 (u:ℝ)+1)/q3 (u:ℝ) by field_simp [i.ne']]
   exact qm (by linarith [qhp]) i.le
  linarith
. have : 1<=q3 (p:ℝ)/q3 (u:ℝ):=(lg i).mpr h8;linarith [show (0:ℝ)<=1/q3 (u:ℝ) by positivity]}
exact (q5 h6 (z9 _)).trans (by simpa using h2)}
 _ = (((q8 u (2*u)).filter vm).card:ℝ)*(1/q3 (u:ℝ)):=by rw[qz,w4]
 _ <=(((q9 1 (2*u)).filter vm).card:ℝ)*(1/q3 (u:ℝ)):=
       q7 (by exact_mod_cast wk h9) (by positivity)
 _ <=(4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ))*(1/q3 (u:ℝ)):=
       q7 v (by positivity)
 _ <=(4*(2*(u:ℝ))/q3 (u:ℝ))*(1/q3 (u:ℝ)):=by{
have l:=we o (by exact_mod_cast (by omega:u<=2*u):(u:ℝ)<=((2*u:ℕ):ℝ))
have h1:4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ)<=4*(2*(u:ℝ))/q3 (u:ℝ):=by
 rw[show ((2*u:ℕ):ℝ)=2*(u:ℝ) by push_cast;ring] at l ⊢
 exact yd (by positivity) i l
exact q7 h1 (by positivity)}
 _ = 8*(u:ℝ)/(q3 (u:ℝ))^2:=by ring}
 have h5:=qm (h3.trans (zb zo hb)) i.le;rw[add_div] at h5;linarith
private lemma qew {x h:ℕ} (hx:16<=x) {L:List ℕ}
  (hL:∀ j∈L,j< q6j x) :
  ∀ a∈q15 x h L,a<=(q1n x)^L.length:=by
 induction L with
 | nil=>intro a i;rw[q15,zl] at i;subst i;simp
 | cons j rest ih=>
  intro a i;rw[q15,vl] at i;obtain ⟨⟨p,b⟩,hmem,rfl⟩:=i;rw[v9] at hmem;rw[List.length_cons,pow_succ']
  exact mw (q9q hx (hL j ld) hmem.1)
   (ih (fun j' hj'=>hL j' (mu _ hj')) b hmem.2)
private lemma qgv {x h k:ℕ} (hx:16<=x) {J:Finset ℕ}
  (v:J∈(qi (q6j x)).powersetCard (3*k)) :
  ∀ a∈jx x h k J,a<=(q1n x)^k:=by
 have l:=(qh.mp v).1;have i:=(qh.mp v).2;have o:((q0i J k).sort (·<=·)).length=k:=by rw[Finset.length_sort,qb3 i]
 intro a ha;have z:=qew hx (L:=(q0i J k).sort (·<=·)) (fun j hj=>vv.mp (l (q5m i ((lm (·<=·)).mp hj)))) a ha;rwa[o] at z
private lemma qnr {x h k:ℕ} {J:Finset ℕ}
  (v:J∈(qi (q6j x)).powersetCard (3*k))
  (l:∀ j <  q6j x,(1/8:ℝ)<=(∑ p∈q02 x h j,(1/(p:ℝ)))/\(∑ p∈q02 x h j,(1/(p:ℝ)))<=3) :
  0< q27 x h k J/\q27 x h k J<=(3:ℝ)^k:=by
 have o:=(qh.mp v).1;have i:=(qh.mp v).2;unfold q27;refine ⟨vp fun j hj=>by linarith [(l j (vv.mp (o (q5m i hj)))).1],?_⟩
 calc (∏ j∈q0i J k,∑ p∈q02 x h j,(1/(p:ℝ)))
   <= ∏ _j∈q0i J k,(3:ℝ):=by{
refine f0 (fun j hj=>?_) (fun j hj=>?_)
. have z:=(l j (vv.mp (o (q5m i hj)))).1;linarith
. exact (l j (vv.mp (o (q5m i hj)))).2}
  _ = (3:ℝ)^k:=by rw[zr,qb3 i]
private lemma qem {U N:ℕ} (hU:1<=U) (f:ℕ->ℝ)
  (z:∀ n,N< n->f n=0) :
  (∑ n∈q8 U N,f n)=∑ i∈qi (fg 2 (N/U+1)+1),∑ n∈q8 (2^i*U) (2*(2^i*U)),f n:=by
 let I:ℕ:=fg 2 (N/U+1)+1
 have v:N<=2^I*U:=by{
have h0:N/U+1<2^I:=ps (by norm_num) _
have o:N<(N/U+1)*U:=by have:=dp N U;have:=Nat.mod_lt N hU;nlinarith
exact (o.le.trans (yw U h0.le))}
 have l:∀ m:ℕ,(∑ i∈qi m,∑ n∈q8 (2^i*U) (2*(2^i*U)),f n)=∑ n∈q8 U (2^m*U),f n:=fun m=>by{
induction m with
| zero=>rw [pow_zero, one_mul, Finset.Ioc_eq_empty_of_le le_rfl]; simp
| succ m ih=>
 rw[nh,ih];have h1:U<=2^m*U:=m4 U (mx (by norm_num))
 have h2:2^m*U<=2^(m+1)*U:=
  yw U (gc (by norm_num) (Nat.le_succ m))
 rw[show 2*(2^m*U)=2^(m+1)*U by rw[pow_succ'];ring,<-x7]
 . congr 1;ext n;simp only[bp,qr];omega
 . rw[wr];intro n h3 h4;have:=(qr.mp h3).2;have:=(qr.mp h4).1;omega}
 rw[l I];refine bj (Finset.Ioc_subset_Ioc_right v) fun n hn hnNot=>?_;have h1:=qr.mp hn;exact z n (by by_contra hle;exact hnNot (qr.mpr ⟨h1.1,by omega⟩))
private lemma qj4 (Z h m:ℕ) (v0:ℝ) :((((moebius m:ℝ)*q07 Z h m:ℝ):ℂ)*(m:ℂ)^((v0:ℂ)*I))=(if m.Coprime h then (1:ℂ) else 0)*((moebius m:ℤ):ℂ)*q25 Z m*(m:ℂ)^((v0:ℂ)*I):=by
 unfold q07 q2z q25
 split_ifs <;> push_cast <;> ring
private lemma qmb
  {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  {k x h M N:ℕ} {J:Finset ℕ} {C_pre A_box:ℝ}
  (k2:256<=x) (hk:1<=k) (hN:1<=N)
  (h6:x<=4*(M*N)) (h0:M*N<=2*x)
  (hb:((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ))
  (hJ:J∈(qi (q6j x)).powersetCard (3*k))
  (ho:16<=C_pre) (jt:1<=A_box)
  (ht:4<=q3 (x:ℝ))
  (hq:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ))
  (hl:0< q3 ((M*N:ℕ):ℝ))
  (h7:∀ j <  q6j x,(∑ p∈q02 x h j,(1/(p:ℝ)))<=3)
  (hL_exp10:(12*(k:ℝ)*(C_pre+1)+1)*(q3 (x:ℝ))^(A_box+8)<=qb ((q3 (x:ℝ))^(1/10:ℝ)))
  (jb:4*(C_pre+1)*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(q0z Θ/4))
  (v:16*(C_pre+1)*(q3 (x:ℝ))^(A_box+8)<=(x:ℝ)^(q0z Θ/4)) :
  2*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(N:ℝ)*(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2)))+(M:ℝ)*(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ))<=(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by
 have l:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have i:0< q3 (x:ℝ):=by linarith
 have h4:=(qh.mp hJ).1;have o:=(qh.mp hJ).2;have hr:(q3 ((M*N:ℕ):ℝ))^(2:ℝ)<=4*(q3 (x:ℝ))^(2:ℝ):=by rw[k8,k8];nlinarith
 have j1:(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2)))<=3*(k:ℝ)/qb ((q3 (x:ℝ))^(1/10:ℝ)):=by{
have z:∀ j∈q0i J k,(∑ p∈q02 x h j,(1/((p:ℝ)^2)))<=3/qb ((q3 (x:ℝ))^(1/10:ℝ)):=fun j hj=>by{
have k1:=vv.mp (h4 (q5m o hj))
calc ∑ p∈q02 x h j,(1/((p:ℝ)^2))
     <= ∑ p∈q02 x h j,(1/qb ((q3 (x:ℝ))^(1/10:ℝ)))*(1/(p:ℝ)):=qc fun p hp=>by{
have hf:=(qr.mp (q4.mp hp).1).1
have he:qb ((q3 (x:ℝ))^(1/10:ℝ))<=(p:ℝ):=by
 have h1:(q3 (x:ℝ))^(1/10:ℝ)<=q12 x j:=by
  dsimp[q12];have : (1:ℝ)<=(2:ℝ)^j:=gi (by norm_num)
  nlinarith [vg i.le (1/10:ℝ)]
 exact (w9.mpr h1).trans ((gb _).trans_le (by exact_mod_cast hf)).le
rw[show 1/(p:ℝ)^2=(1/(p:ℝ))*(1/(p:ℝ)) by ring]
exact q7 (gh (z1 _) he) (by positivity)}
 _ = (1/qb ((q3 (x:ℝ))^(1/10:ℝ)))*∑ p∈q02 x h j,(1/(p:ℝ)):=(qd _ _ _).symm
 _ <=(1/qb ((q3 (x:ℝ))^(1/10:ℝ)))*3:=
      q5 (h7 j k1) (by positivity)
 _ = 3/qb ((q3 (x:ℝ))^(1/10:ℝ)):=by ring}
calc ∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2))
  <= ∑ _j∈q0i J k,(3/qb ((q3 (x:ℝ))^(1/10:ℝ))):=qc z
 _ = 3*(k:ℝ)/qb ((q3 (x:ℝ))^(1/10:ℝ)):=by rw[qz,qb3 o,w4];ring}
 have hn:(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ)<=qb ((q3 (x:ℝ))^(3/10:ℝ)):=by{
have j2:(q0i J k).biUnion (fun j=>q02 x h j)⊆q9 1 (q1n x):=fun p hp=>by
 obtain ⟨j,k0,hy⟩:=w6.mp hp
 exact qk.mpr ⟨(q1z hy).pos,
  q9q (by omega) (vv.mp (h4 (q5m o k0))) hy⟩
exact (show (((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ)<=(q1n x:ℝ) by
 exact_mod_cast (wk j2).trans (by simp)).trans (zu (z1 _).le)}
 have hm:(M:ℝ)*(N:ℝ)<=2*(x:ℝ):=by exact_mod_cast h0
 have u2:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(N:ℝ)*(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2))))<=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have hv:1/qb ((q3 (x:ℝ))^(1/10:ℝ))<=(1/(12*(k:ℝ)*(C_pre+1)+1))*(q3 (x:ℝ))^(-(A_box+8)):=by{
rw[z8 i.le,vy (z1 _)]
have h1:=q5 hL_exp10
 (by positivity:0<=((12*(k:ℝ)*(C_pre+1)+1)*(q3 (x:ℝ))^(A_box+8))⁻¹)
rw[fj (by positivity)] at h1
simpa[z7,mul_inv,w8,n3,wy] using h1}
have h8:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(N:ℝ)*(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2))))<=(48*(k:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(2:ℝ))*(1/qb ((q3 (x:ℝ))^(1/10:ℝ))):=by
 calc _ <=2*(4*(q3 (x:ℝ))^(2:ℝ))*
       (2*(x:ℝ)*(3*(k:ℝ)/qb ((q3 (x:ℝ))^(1/10:ℝ)))):=by gcongr
  _ = _:=by ring
have ji:48*(k:ℝ)/(12*(k:ℝ)*(C_pre+1)+1)<=1/2:=by
 rw[vy (by positivity)];nlinarith [show (1:ℝ)<=(k:ℝ) by exact_mod_cast hk]
have hg:(q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(-(A_box+8))<=(q3 (x:ℝ))^(-(A_box+5)):=by
 rw[<-vh i];exact qg (by linarith) (by linarith)
calc _ <=(48*(k:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(2:ℝ))*((1/(12*(k:ℝ)*(C_pre+1)+1))*(q3 (x:ℝ))^(-(A_box+8))):=
      h8.trans (q5 hv (by positivity))
 _ = (48*(k:ℝ)/(12*(k:ℝ)*(C_pre+1)+1))*(x:ℝ)*
       ((q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(-(A_box+8))):=by ring
 _ <=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by gcongr}
 have u3:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ))<=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
have h5:(x:ℝ)^(q0z Θ/2)/4<=(N:ℝ):=by{
have kd:(x:ℝ)/4<=((M*N:ℕ):ℝ):=by
 rw[vy (by norm_num)]
 linarith [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast h6]
have h1:((x:ℝ)/4)^(q0z Θ/2)<=(N:ℝ):=
 (z2 (by positivity) kd (by have:=qb4 hΘhi;linarith)).trans hb
have h2:(4:ℝ)^(q0z Θ/2)<=4:=by
 have hd:q0z Θ/2<=1:=by have:=qm3 hΘlo;linarith
 have hz:(4:ℝ)^(q0z Θ/2)<=(4:ℝ)^(1:ℝ):=
     qg (by norm_num) hd
 rwa[za] at hz
rw[Real.div_rpow l.le (by norm_num)] at h1
exact (yd (by positivity) (by positivity) h2).trans h1}
have ha:(M:ℝ)=((M*N:ℕ):ℝ)/(N:ℝ):=by rw[zj];field_simp [hN_pos.ne']
have h1:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ))<=16*(x:ℝ)*(q3 (x:ℝ))^(2:ℝ)*(qb ((q3 (x:ℝ))^(3/10:ℝ))/(N:ℝ)):=by{
rw[ha]
calc _ <=2*(4*(q3 (x:ℝ))^(2:ℝ))*((2*(x:ℝ)/(N:ℝ))*qb ((q3 (x:ℝ))^(3/10:ℝ))):=by{
have ug:((M*N:ℕ):ℝ)/(N:ℝ)<=2*(x:ℝ)/(N:ℝ):=
 qm (by exact_mod_cast h0) hN_pos.le
gcongr}
 _ = _:=by ring}
have j0:qb ((q3 (x:ℝ))^(3/10:ℝ))/(N:ℝ)<=(1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)):=by{
have hw:4*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(1/(C_pre+1))*(x:ℝ)^(q0z Θ/4):=by
 rw[show (1/(C_pre+1))*(x:ℝ)^(q0z Θ/4)=(x:ℝ)^(q0z Θ/4)/(C_pre+1) by ring,
     wd (by positivity)]
 linarith
calc qb ((q3 (x:ℝ))^(3/10:ℝ))/(N:ℝ)
     <= qb ((q3 (x:ℝ))^(3/10:ℝ))/((x:ℝ)^(q0z Θ/2)/4):=
      yd (z1 _).le (by positivity) h5
 _ = (4*qb ((q3 (x:ℝ))^(3/10:ℝ)))/(x:ℝ)^(q0z Θ/2):=by ring
 _ <=((1/(C_pre+1))*(x:ℝ)^(q0z Θ/4))/(x:ℝ)^(q0z Θ/2):=
      qm hw (by positivity)
 _ = (1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)):=by rw[fe,<-m9 l];congr 2;ring}
have ja:16*(q3 (x:ℝ))^(2:ℝ)*((1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)))<=(1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have h9:=qg (by linarith:1<=q3 (x:ℝ)) (by linarith:A_box+7<=A_box+8)
have hi:32*(q3 (x:ℝ))^(A_box+7)<=(C_pre+1)*(x:ℝ)^(q0z Θ/4):=by{
have z:16*(C_pre+1)*(q3 (x:ℝ))^(A_box+7)<=(x:ℝ)^(q0z Θ/4):=
    (q5 h9 (by positivity)).trans v
have h1:32*(q3 (x:ℝ))^(A_box+7)<=16*(C_pre+1)*(q3 (x:ℝ))^(A_box+7):=
    q7 (by linarith) (vg i.le _)
have h2:(x:ℝ)^(q0z Θ/4)<=(C_pre+1)*(x:ℝ)^(q0z Θ/4):=
    kk (vg l.le _) (by linarith)
exact h1.trans (z.trans h2)}
rw[z8 l.le,z8 i.le]
have hu:(q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(A_box+5)=
     (q3 (x:ℝ))^(A_box+7):=by rw[<-vh i];congr 1;ring
rw[show 16*(q3 (x:ℝ))^(2:ℝ)*((1/(C_pre+1))*((x:ℝ)^(q0z Θ/4))⁻¹)=16*(q3 (x:ℝ))^(2:ℝ)/((C_pre+1)*(x:ℝ)^(q0z Θ/4)) by
     simp only[z7,mul_inv];ring,
 show (1/2:ℝ)*((q3 (x:ℝ))^(A_box+5))⁻¹=1/(2*(q3 (x:ℝ))^(A_box+5)) by
     simp only[z7,mul_inv];ring,
 gs (by positivity) (by positivity)]
calc 16*(q3 (x:ℝ))^(2:ℝ)*(2*(q3 (x:ℝ))^(A_box+5))
     = 32*((q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(A_box+5)):=by ring
 _ = 32*(q3 (x:ℝ))^(A_box+7):=by rw[hu]
 _ <=(C_pre+1)*(x:ℝ)^(q0z Θ/4):=hi
 _ = 1*((C_pre+1)*(x:ℝ)^(q0z Θ/4)):=(zf _).symm}
calc _ <=(x:ℝ)*(16*(q3 (x:ℝ))^(2:ℝ)*((1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)))):=by{
have:=h1.trans (q5 j0 (by positivity));linarith}
 _ <=(x:ℝ)*((1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5))):=q5 ja l.le
 _ = (1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by ring}
 linarith
private lemma qll
  {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  {Ch k x h M N K:ℕ} {J:Finset ℕ} {i β:ℕ->ℂ} {C_pre A_box:ℝ}
  (j2:256<=x) (uv:1<=Ch) (hk:1<=k) (hM:1<=M) (hN:1<=N)
  (h5:x<=4*(M*N)) (h4:M*N<=2*x) (hq:h<=Ch*x)
  (ht:((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ))
  (hJ:J∈(qi (q6j x)).powersetCard (3*k))
  (ha:16<=C_pre) (hp:1<=A_box)
  (z:4<=q3 (x:ℝ))
  (hd:(1/2:ℝ)*q3 (x:ℝ)<=q3 ((M*N:ℕ):ℝ))
  (hb:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ))
  (hV_pos:0< q27 x h k J) (hv:q27 x h k J<=(3:ℝ)^k)
  (hn:∀ j <  q6j x,(∑ p∈q02 x h j,(1/(p:ℝ)))<=3)
  (ja:∀ a∈jx x h k J,a<2^K)
  (jt:((K+2:ℕ):ℝ)<=4*(k:ℝ)*q3 (x:ℝ)+4)
  (h0:(2:ℝ)^K<=((M*N:ℕ):ℝ))
  (hL_exp10:(12*(k:ℝ)*(C_pre+1)+1)*(q3 (x:ℝ))^(A_box+8)<=qb ((q3 (x:ℝ))^(1/10:ℝ)))
  (ho:4*(C_pre+1)*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(q0z Θ/4))
  (v:16*(C_pre+1)*(q3 (x:ℝ))^(A_box+8)<=(x:ℝ)^(q0z Θ/4))
  (hf:∀ m∈q8 M (2*M),‖i m‖<=1)
  (hg:∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ))
  (h9:∀ m∈q8 M (2*M),i m≠0->∀ p∈m.primeFactors,q1n x< p)
  (h7:∀ j∈q9 (-1:ℤ) (K:ℤ),q68 x h k J M N i β j<=2*((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-(2*A_box+20))) :
  ‖q5t x h k J M N i β‖<=(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by
 let A_q:ℝ:=2*A_box+20;have uf:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have l:0< q3 (x:ℝ):=by linarith
 have h6:0< q3 ((M*N:ℕ):ℝ):=by linarith
 have hr:=(qh.mp hJ).1;have hi:=(qh.mp hJ).2
 have ji:=qmo (hx:=by omega) hM hN hr hi wm
  (by positivity:0<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ))
  hf hg h9 hV_pos ja
 have he:=qmb hΘlo hΘhi j2 hk hN h5 h4 ht hJ
  ha hp z hb h6 hn hL_exp10 ho v
 have hz:q27 x h k J*∑ j∈q9 (-1:ℤ) (K:ℤ),vq ((((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68 x h k J M N i β j)<=(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have j1:∀ j∈q9 (-1:ℤ) (K:ℤ),vq ((((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68 x h k J M N i β j)<=vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)):=fun j hj=>by{
have o:(0:ℝ)<(2:ℝ)^j:=zpow_pos (by norm_num) j
have h2:(2:ℝ)^j<=((M*N:ℕ):ℝ):=
 ((zpow_le_zpow_right₀ (by norm_num) (qk.mp hj).2).trans_eq (zpow_natCast 2 K)).trans h0
have h8:(((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))<=(5+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j:=by{
have k1:=zu (by positivity:0<=((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j)
have k2:(h:ℝ)<=4*(Ch:ℝ)*((M*N:ℕ):ℝ):=by
    have : (h:ℝ)<=(Ch:ℝ)*(4*((M*N:ℕ):ℝ)):=(by exact_mod_cast hq.trans (ye Ch h5));linarith
have h1:(1:ℝ)<=((M*N:ℕ):ℝ)/(2:ℝ)^j:=(lg o).mpr h2
have ug:(4*((M*N:ℕ):ℝ)+(h:ℝ))/(2:ℝ)^j<=(4+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j:=
    qm (by linarith) o.le
have hw:((4*M*N+h:ℕ):ℝ)=4*((M*N:ℕ):ℝ)+(h:ℝ):=by push_cast;ring
have jb:(4+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j+((M*N:ℕ):ℝ)/(2:ℝ)^j=
     (5+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j:=by ring
rw[li,b8];rw[hw] at k1 ⊢;linarith}
have hm:(q3 ((M*N:ℕ):ℝ))^(-A_q)<=(2:ℝ)^A_q*(q3 (x:ℝ))^(-A_q):=by{
calc (q3 ((M*N:ℕ):ℝ))^(-A_q)
     <= ((1/2:ℝ)*q3 (x:ℝ))^(-A_q):=
      cw (by positivity) hd (by dsimp[A_q];linarith)
    _ = (1/2:ℝ)^(-A_q)*(q3 (x:ℝ))^(-A_q):=Real.mul_rpow (by norm_num) l.le
    _ = (2:ℝ)^A_q*(q3 (x:ℝ))^(-A_q):=by{
rw[de,Real.inv_rpow (by norm_num),z8 (by norm_num),inv_inv]}}
have j0:(((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68 x h k J M N i β j<=(2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)))^2:=by
 have hu:0<=q68 x h k J M N i β j:=(by unfold q68;exact qs (vg hV_pos.le _) (qw fun _ _=>z4 _));have u2:=ql h8 ((h7 j hj).trans (q5 hm (by positivity))) hu (by positivity)
 have kd:((5+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j)*(2*((M*N:ℕ):ℝ)*(2:ℝ)^j*((2:ℝ)^A_q*(q3 (x:ℝ))^(-A_q)))=(2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)))^2:=by{
have u1:((q3 (x:ℝ))^(-(A_box+10)))^2=(q3 (x:ℝ))^(-A_q):=(by rw[<-qq,<-z3 l.le];congr 1;dsimp[A_q];push_cast;ring);rw[b6,u1];field_simp [o.ne']}
 linarith
calc vq _
     <= vq ((2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)))^2):=kf j0
 _ = vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)):=by{
rw[sg (by positivity),u5 (by positivity),<-w8]}}
have h3:((q9 (-1:ℤ) (K:ℤ)).card:ℝ)=((K+2:ℕ):ℝ):=by
 rw[xw];have u3:((K:ℤ)+1 - -1).toNat=K+2:=(by omega);rw[u3]
have hl:((K+2:ℕ):ℝ)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))<=(4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have v1:((K+2:ℕ):ℝ)<=(4*(k:ℝ)+4)*q3 (x:ℝ):=by nlinarith
have up:q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))<=(1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have hy:q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))=(q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
calc q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))
  = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(-(A_box+10)):=by rw[za]
 _ = (q3 (x:ℝ))^(1+-(A_box+10)):=(vh l _ _).symm
 _ = (q3 (x:ℝ))^(-4+-(A_box+5)):=by congr 1;ring
 _ = (q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=vh l _ _}
rw[hy];refine q7 ?_ (vg l.le _);rw[show (-4:ℝ)=-(4:ℕ) by norm_num,z8 l.le,qq]
refine (l9 (by positivity) (by norm_num)).mpr ?_
calc (1/2:ℝ)⁻¹=(2:ℝ):=by norm_num
    _ <=(4:ℝ)^4:=by norm_num
    _ <=(q3 (x:ℝ))^4:=qp (by norm_num) z 4}
have k0:((M*N:ℕ):ℝ)<=2*(x:ℝ):=by exact_mod_cast h4
calc ((K+2:ℕ):ℝ)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))
     <= ((4*(k:ℝ)+4)*q3 (x:ℝ))*(2*(x:ℝ))*(q3 (x:ℝ))^(-(A_box+10)):=by gcongr
 _ = 2*(4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))):=by ring
 _ <=2*(4*(k:ℝ)+4)*(x:ℝ)*((1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5))):=by gcongr
 _ = (4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by ring}
calc q27 x h k J*∑ j∈q9 (-1:ℤ) (K:ℤ),vq ((((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68 x h k J M N i β j)
  <= (3:ℝ)^k*∑ _j∈q9 (-1:ℤ) (K:ℤ),(vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))):=
      ql hv (qc j1) (qw fun _ _=>c6 _) (by positivity)
 _ = (3:ℝ)^k*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((K+2:ℕ):ℝ)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))):=by rw[qz,w4,h3];ring
 _ <=(3:ℝ)^k*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))):=
      q5 hl (by positivity)
 _ = _:=by ring}
 calc ‖q5t x h k J M N i β‖
   <= (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=ji.trans (zb he hz)
  _ = _:=by ring
private lemma qgw
  {Ch k x M N:ℕ} {C_rm C_pre A_box B_pure:ℝ}
  (j1:256<=x) (h7:M*N<=2*x)
  (hm:0< C_rm) (j0:1<=A_box) (h9:0<=B_pure)
  (l:C_pre=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))+6*5*C_rm*4+72*8+16)
  (v:B_pure=(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)))
  (h8:C_pre+16<=q3 (x:ℝ))
  (hq:(1/2:ℝ)*q3 (x:ℝ)<=q3 ((M*N:ℕ):ℝ))
  (hp:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ))
  (z:256*(C_pre+1)*(q3 (x:ℝ))^(A_box+8)<=(x:ℝ)^(1/2:ℝ)) :
  6*(1+q3 (((x:ℝ)^(3:ℕ))*q3 (x:ℝ)))*(C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))+72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)/((x:ℝ)^(3:ℕ))<=(x:ℝ)/(q3 (x:ℝ))^A_box:=by
 let A_q:ℝ:=2*A_box+20;have o:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have hn:16<=C_pre:=by{
rw[l]
linarith [show 0<=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*
 vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))+6*5*C_rm*4+72*8 by positivity]}
 have hr:4<=q3 (x:ℝ):=by linarith
 have i:0< q3 (x:ℝ):=by linarith
 have hj:1+q3 (((x:ℝ)^(3:ℕ))*q3 (x:ℝ))<=5*q3 (x:ℝ):=by{
have h1:(x:ℝ)^(3:ℕ)*q3 (x:ℝ)<=(x:ℝ)^(4:ℕ):=by
 calc (x:ℝ)^(3:ℕ)*q3 (x:ℝ)<=(x:ℝ)^(3:ℕ)*(x:ℝ):=
       q5 ((dm o).trans (by linarith)) (by positivity)
  _ = (x:ℝ)^(4:ℕ):=by ring
have hu:=we (by positivity) h1;rw[bf] at hu;push_cast at hu;linarith}
 have jb:(M:ℝ)*(N:ℝ)<=2*(x:ℝ):=by exact_mod_cast h7
 have ha:(q3 ((M*N:ℕ):ℝ))^(2:ℝ)<=4*(q3 (x:ℝ))^(2:ℝ):=by rw[k8,k8];nlinarith
 have h6:(q3 (x:ℝ))^(3:ℝ)=q3 (x:ℝ)*(q3 (x:ℝ))^(2:ℝ):=by{
calc (q3 (x:ℝ))^(3:ℝ)=(q3 (x:ℝ))^((1:ℝ)+2):=by congr 1;norm_num
 _ = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(2:ℝ):=vh i 1 2
 _ = q3 (x:ℝ)*(q3 (x:ℝ))^(2:ℝ):=by rw[za]}
 have h3:6*(5*q3 (x:ℝ))*(C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))+72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)/((x:ℝ)^(3:ℕ))<=(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by{
have h1:6*(5*q3 (x:ℝ))*(C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))<=240*C_rm*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by{
have h5:C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)<=C_rm*(2*(x:ℝ))*(4*(q3 (x:ℝ))^(2:ℝ)):=by
 rw[show C_rm*(M:ℝ)*(N:ℝ)*1=C_rm*((M:ℝ)*(N:ℝ)) by ring];gcongr
calc _ <=30*q3 (x:ℝ)*(C_rm*(2*(x:ℝ))*(4*(q3 (x:ℝ))^(2:ℝ))/(x:ℝ)^(2:ℕ)):=by{
linarith [q5 (qm h5 (by positivity:0<=(x:ℝ)^(2:ℕ))) (by positivity:0<=30*q3 (x:ℝ))]}
 _ = 240*C_rm*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by rw[h6];field_simp [o.ne'];ring}
have h2:72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)/((x:ℝ)^(3:ℕ))<=576*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by{
have ho:=qg (by linarith:1<=q3 (x:ℝ)) (by norm_num:(2:ℝ)<=3)
have h5:72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)<=72*(2*(x:ℝ))*(4*(q3 (x:ℝ))^(3:ℝ))*(x:ℝ):=by
 rw[show 72*(M:ℝ)*(N:ℝ)*1=72*((M:ℝ)*(N:ℝ)) by ring]
 gcongr;exact ha.trans (q5 ho (by norm_num))
exact (qm h5 (by positivity)).trans_eq (by field_simp [o.ne'];ring)}
have he:240*C_rm+576<=2*C_pre:=by
 rw[l];linarith [show 0<=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)) by positivity]
have hz:2*C_pre*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ)<=(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by{
rw[gs o (wx i _)];have ht:(q3 (x:ℝ))^(3:ℝ)*(q3 (x:ℝ))^A_box=(q3 (x:ℝ))^(A_box+3):=(by rw[<-vh i];congr 1;ring);have hb:=qg (by linarith:1<=q3 (x:ℝ)) (by linarith:A_box+3<=A_box+8)
have hw:(x:ℝ)^(1/2:ℝ)<=(x:ℝ)*(x:ℝ):=by
 have hv:(x:ℝ)^(1/2:ℝ)<=(x:ℝ)^(1:ℝ):=
  qg (by exact_mod_cast (by omega:1<=x)) (by norm_num)
 rw[za] at hv;nlinarith [show (1:ℝ)<=(x:ℝ) by exact_mod_cast (by omega:1<=x)]
have hl:=(q5 hb (by positivity:0<=256*(C_pre+1))).trans z
have h4:4*C_pre*(q3 (x:ℝ))^(A_box+3)<=(x:ℝ)*(x:ℝ):=
 (q7 (by linarith) (vg i.le _)).trans (hl.trans hw)
calc 2*C_pre*(q3 (x:ℝ))^(3:ℝ)*(q3 (x:ℝ))^A_box
  = 2*C_pre*(q3 (x:ℝ))^(A_box+3):=by rw[w8,ht]
 _ <=(1/2:ℝ)*((x:ℝ)*(x:ℝ)):=by linarith
 _ = (1/2:ℝ)*(x:ℝ)*(x:ℝ):=by ring}
have ji:240*C_rm*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ)+576*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ)<=2*C_pre*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by
 rw[<-add_div,<-lk];exact qm (q7 he (by positivity)) o.le
linarith}
 have h0:6*(5*q3 (x:ℝ))*(C_rm*B_pure)<=(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by{
have jt:6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))<=C_pre:=by
 rw[l];linarith [show 0<=6*5*C_rm*4+72*8+16 by positivity]
rw[show 6*(5*q3 (x:ℝ))*(C_rm*B_pure)=(6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)))*
   (x:ℝ)*(q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))) by rw[v];ring]
have hf:q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))=(q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-A_box):=by{
calc q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))
  = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by rw[za]
 _ = (q3 (x:ℝ))^(1+-(A_box+5)):=(vh i _ _).symm
 _ = (q3 (x:ℝ))^(-4+-A_box):=by congr 1;ring
 _ = (q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-A_box):=vh i _ _}
rw[hf]
have hy:C_pre*(q3 (x:ℝ))^(-4:ℝ)<=1/2:=by{
rw[show (-4:ℝ)=-(4:ℕ) by norm_num,z8 i.le,qq,
 ← z7,vy (by positivity)]
have k0:q3 (x:ℝ)<=q3 (x:ℝ)^4:=by
 calc q3 (x:ℝ)=q3 (x:ℝ)^1:=(pow_one _).symm
  _ <=q3 (x:ℝ)^4:=gg (by linarith) (by norm_num)
have ja:(q3 (x:ℝ))^2<=(q3 (x:ℝ))^4:=
 gg (by linarith) (by norm_num)
have js:2*C_pre<=(q3 (x:ℝ))^2:=(by nlinarith);linarith}
calc _ <=C_pre*(x:ℝ)*((q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-A_box)):=by gcongr
 _ = (C_pre*(q3 (x:ℝ))^(-4:ℝ))*(x:ℝ)*(q3 (x:ℝ))^(-A_box):=by ring
 _ <=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-A_box):=by gcongr
 _ = (1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by rw[z8 i.le];ring}
 have hd:=q7 (q5 hj (by norm_num:(0:ℝ)<=6))
  (by positivity:0<=C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))
 have hg:6*(5*q3 (x:ℝ))*(C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))=6*(5*q3 (x:ℝ))*(C_rm*B_pure)+
   6*(5*q3 (x:ℝ))*(C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ))):=by ring
 have hi:(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box+
   (1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box=(x:ℝ)/(q3 (x:ℝ))^A_box:=by ring
 linarith only [hd,hg,h0,h3,hi]
private lemma qpt {k x M N:ℕ} (h5:256<=x) (hk:1<=k) (h1:x<=4*(M*N))
   (h6:4<=q3 (x:ℝ))
   (hb:8*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(1/(4*(k:ℝ)))) :
   let K:ℕ:=fg 2 ((q1n x)^k)+1
   ((K+2:ℕ):ℝ)<=4*(k:ℝ)*q3 (x:ℝ)+4/\(2:ℝ)^K<=((M*N:ℕ):ℝ):=by
 intro K;have h0:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have v:0< q3 (x:ℝ):=by linarith
 have z:0<(q1n x)^k:=mx (ar.mpr (tf (vg v.le _)));have i:(q1n x:ℝ)<=qb ((q3 (x:ℝ))^(3/10:ℝ)):=zu (z1 _).le;have o:(2:ℝ)^(fg 2 ((q1n x)^k))<=(q1n x:ℝ)^k:=by exact_mod_cast r8 2 z.ne'
 constructor
 {
have l:((q1n x:ℝ)^k)<=qb ((k:ℝ)*(q3 (x:ℝ))^(3/10:ℝ)):=(qp (qf _) i k).trans_eq (gd _ k).symm
have hf:=we (by positivity) (o.trans l)
rw[bf,cm] at hf
have ha:(q3 (x:ℝ))^(3/10:ℝ)<=q3 (x:ℝ):=by
 have h7:(q3 (x:ℝ))^(3/10:ℝ)<=(q3 (x:ℝ))^(1:ℝ):=
  qg (by linarith) (by norm_num)
 rwa[za] at h7
dsimp[K];push_cast;nlinarith [qck,show (0:ℝ)<=(k:ℝ) by positivity]}
 {
have hd:(2:ℝ)^K<=2*(2:ℝ)^(fg 2 ((q1n x)^k)):=by dsimp[K];rw[pow_succ']
have h2:qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(1/(4*(k:ℝ))):=by linarith [z1 ((q3 (x:ℝ))^(3/10:ℝ))]
have h4:(qb ((q3 (x:ℝ))^(3/10:ℝ)))^k<=(x:ℝ)^(1/4:ℝ):=by
 calc _ <=((x:ℝ)^(1/(4*(k:ℝ))))^k:=qp (z1 _).le h2 k
  _ = (x:ℝ)^(1/4:ℝ):=by{
rw[<-qq,<-z3 h0.le];congr 1;have he:(k:ℝ)≠0:=(by positivity);field_simp [he]}
have h8:2*(x:ℝ)^(1/4:ℝ)<=(x:ℝ)/4:=by{
have h9:8<=(x:ℝ)^(3/4:ℝ):=by
 have : (256:ℝ)^(3/4:ℝ)=64:=by{
rw[show (256:ℝ)=(4:ℝ)^(4:ℕ) by norm_num,<-qq,<-z3 (by norm_num)];norm_num}
 linarith [z2 (by norm_num) (by exact_mod_cast h5:(256:ℝ)<=(x:ℝ)) (by norm_num:(0:ℝ)<=3/4)]
have h3:=q7 h9 (by positivity:0<=(x:ℝ)^(1/4:ℝ))
rw[<-vh h0] at h3;norm_num at h3;linarith}
calc (2:ℝ)^K<=2*(q1n x:ℝ)^k:=hd.trans (q5 o (by norm_num))
 _ <=2*(qb ((q3 (x:ℝ))^(3/10:ℝ)))^k:=
      q5 (qp (qf _) i k) (by norm_num)
 _ <=2*(x:ℝ)^(1/4:ℝ):=q5 h4 (by norm_num)
 _ <=(x:ℝ)/4:=h8
 _ <=((M*N:ℕ):ℝ):=by{
rw[vy (by norm_num)]
linarith [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast h1]}}
private lemma qma
  (Ch k:ℕ) (dq:1<=Ch) (hk:1<=k) (A0:ℝ) (hA0:0<=A0)
  (A_box:ℝ) (v3:1<=A_box)
  (hb:ℕ)
  (f5:∀ x h M N:ℕ,∀ J:Finset ℕ,∀ α β:ℕ->ℂ,∀ j:ℤ,hb<=x->1<=h->h<=Ch*x->1<=M->1<=N->x<=4*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z (1/2:ℝ)/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z (1/2:ℝ)/2)<=(N:ℝ)->J∈(qi (q6j x)).powersetCard (3*k)->(∀ m∈q8 M (2*M),‖α m‖<=1)->(∀ m∈q8 M (2*M),α m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p)->(∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ))->(∀ n∈q8 N (2*N),β n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p)->‖q5c x h k J M N α β j A0‖<=((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-(2*A_box+20))) :
  ∃ x0:ℕ,16<=x0/\∀ x h M N:ℕ,∀ J:Finset ℕ,x0<=x->1<=h->(h:ℝ)<=qb (2*(q3 (x:ℝ))^((1:ℝ)/3))->h<=Ch*x->1<=M->1<=N->x<=4*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z (1/2:ℝ)/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z (1/2:ℝ)/2)<=(N:ℝ)->J∈(qi (q6j x)).powersetCard (3*k)->
   |∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then (moebius m:ℝ)*q07 (q1n x) h m*(q5i (q6k (1/2:ℝ) x) n*q07 (q1n x) h n)*(moebius (m*n+h):ℝ)*q1f x h k J (m*n+h)
    else 0|<=
    (x:ℝ)/(q3 (x:ℝ))^A_box:=by
 let Θ:ℝ:=1/2;have hΘlo:(1/2:ℝ)<=Θ:=le_rfl;have hΘhi:Θ<1:=by norm_num
 have a4:q7f Θ:=GoldbachSubexp.grh_half
 let A_q:ℝ:=2*A_box+20;obtain ⟨C_rm,ug,va⟩:=qks
 obtain ⟨hl,_,e2⟩:=
  qfx_subexp_inst k hk hA0 (by norm_num:(0:ℝ)<=2)
   (by norm_num:(0:ℝ)<=5) A_q
 obtain ⟨ho,_,k1⟩:=q56 hΘlo hΘhi a4;set C_pre:ℝ:=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))+6*5*C_rm*4+72*8+16 with hCpre_def
 obtain ⟨u2,_,hL_exp10⟩:=
  qd6 (12*(k:ℝ)*(C_pre+1)+1) (A_box+8) (1/10:ℝ) (by positivity) (by norm_num)
 obtain ⟨u3,_,w0⟩:=
  q9x (4*(C_pre+1)) (3/10:ℝ) (q0z Θ/4) (by positivity) (by norm_num) (by norm_num) (by have:=qb4 hΘhi;linarith)
 obtain ⟨uf,_,w1⟩:=
  q9x 8 (3/10:ℝ) (1/(4*(k:ℝ))) (by norm_num) (by norm_num) (by norm_num) (by positivity)
 obtain ⟨h6,_,jb⟩:=
  q54 (256*(C_pre+1)) (A_box+8) (1/2:ℝ) (by positivity) (by norm_num)
 obtain ⟨u1,_,hr⟩:=
  q54 (16*(C_pre+1)) (A_box+8) (q0z Θ/4) (by positivity) (by have:=qb4 hΘhi;linarith)
 set hg:ℕ:=⌈qb (C_pre+16)⌉₊+1 with hc_exp_def
 set x0:ℕ:=max (max (max (max hb hl) (max ho Ch)) (max (max u2 u3) (max uf h6)))
  (max u1 (max 256 hg)) with hx0_def
 have k2:16<=x0:=by
  have h08:256<=x0:=(vk 256 hg).trans ((vf u1 _).trans (vf _ _));omega
 refine ⟨x0,k2,fun x h M N J hx hh hxh hCh_x hM hN hMN_lo hMN_hi hM_ge hN_ge hJ=>?_⟩;have cs:max (max (max hb hl) (max ho Ch)) (max (max u2 u3) (max uf h6))<=x:=(vk _ _).trans hx;have jt:max u1 (max 256 hg)<=x:=(vf _ _).trans hx;have hy:max (max hb hl) (max ho Ch)<=x:=(vk _ _).trans cs;have hz:max (max u2 u3) (max uf h6)<=x:=(vf _ _).trans cs;have wv:hb<=x:=(vk _ _).trans ((vk _ _).trans hy);have wt:hl<=x:=(vf _ _).trans ((vk _ _).trans hy);have kd:ho<=x:=(vk _ _).trans ((vf _ _).trans hy);have dt:Ch<=x:=(vf _ _).trans ((vf _ _).trans hy);have cv:u2<=x:=(vk _ _).trans ((vk _ _).trans hz);have d1:u3<=x:=(vf _ _).trans ((vk _ _).trans hz);have d2:uf<=x:=(vk _ _).trans ((vf _ _).trans hz);have vu:h6<=x:=(vf _ _).trans ((vf _ _).trans hz);have ct:u1<=x:=(vk _ _).trans jt;have h4:256<=x:=(vk _ _).trans ((vf _ _).trans jt);have vt:hg<=x:=(vf _ _).trans ((vf _ _).trans jt);clear cs jt hy hz hx0_def k2 hx;have js:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have up:(0:ℝ)<((M*N:ℕ):ℝ):=by exact_mod_cast yf hM hN
 have hp:16<=C_pre:=by
  rw[hCpre_def];linarith [show 0<=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))+6*5*C_rm*4+72*8 by positivity]
 have h5:C_pre+16<=q3 (x:ℝ):=by{
have h1:qb (C_pre+16)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb (C_pre+16)⌉₊<=x by rw[hc_exp_def] at vt;omega))
calc C_pre+16=q3 (qb (C_pre+16)):=(cm _).symm
 _ <=q3 (x:ℝ):=we (z1 _) h1}
 have hu:4<=q3 (x:ℝ):=by linarith
 have hv:0< q3 (x:ℝ):=by linarith
 have h3:(1/2:ℝ)*q3 (x:ℝ)<=q3 ((M*N:ℕ):ℝ):=by{
have h03:q3 4<=(1/2:ℝ)*q3 (x:ℝ):=by
 have h1:(4:ℝ)<=(256:ℝ)^(1/2:ℝ):=by
  rw[show (256:ℝ)=(16:ℝ)^(2:ℕ) by norm_num,<-qq,<-z3 (by norm_num)];norm_num
 have h2:=h1.trans (z2 (by norm_num) (by exact_mod_cast h4:(256:ℝ)<=(x:ℝ)) (by norm_num))
 have ji:=we (by norm_num) h2;rwa[xd js] at ji
have hx4:(x:ℝ)/4<=((M*N:ℕ):ℝ):=by
 rw[vy (by norm_num)]
 linarith [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast hMN_lo]
have ji:=we (by positivity) hx4
rw[l5 js.ne' (by norm_num)] at ji;linarith}
 have hq:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ):=by
  have ji:=we up (by exact_mod_cast (show M*N<=x^2 by rw[sq];nlinarith only [hMN_hi,h4]):((M*N:ℕ):ℝ)<=(x:ℝ)^(2:ℕ))
  rwa[bf] at ji
 have vc:h<=x^2:=by rw[sq];exact hCh_x.trans (yw x dt)
 obtain ⟨hV_pos,b4⟩:=qnr hJ (k1 x h kd hh vc);let j1:ℕ->ℂ:=fun m=>(((moebius m:ℝ)*q07 (q1n x) h m:ℝ):ℂ);let j2:ℕ->ℂ:=fun n=>((q5i (q6k Θ x) n*q07 (q1n x) h n:ℝ):ℂ);let W:ℕ->ℕ->ℂ:=fun m n=>((moebius (m*n+h):ℤ):ℂ)*(q1f x h k J (m*n+h):ℂ)
 have z:∀ m∈q8 M (2*M),‖j1 m‖<=1:=fun m _=>by{
dsimp[j1];rw[ve,vb,gk]
exact (ql (by exact_mod_cast yh (n:=m))
 (q8u _ _ _) (z9 _) wm).trans_eq (wh 1)}
 have h9:∀ n∈q8 N (2*N),‖j2 n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ):=fun n hn=>by{
dsimp[j2];rw[ve,vb,gk];have c1:1<=n:=by have:=(qr.mp hn).1;omega
have h1:|q5i (q6k Θ x) n|<=q3 (n:ℝ):=by rw[vz (qp7 _ _)];exact qp6 c1
have c2:n<=4*x:=by have:=(qr.mp hn).2;have : N<=M*N:=m4 N hM;omega
have w2:n<=x^4:=by
 calc n<=4*x:=c2
  _ <=x*x:=yw x (by omega)
  _ = x^2:=(sq x).symm
  _ <=x^4:=gc (by omega) (by norm_num)
have bi:q3 (n:ℝ)<=4*q3 (x:ℝ):=by
 have ji:=we (by exact_mod_cast c1) (by exact_mod_cast w2:(n:ℝ)<=(x:ℝ)^(4:ℕ))
 rwa[bf] at ji
calc |q5i (q6k Θ x) n| * |q07 (q1n x) h n|
  <= q3 (n:ℝ)*1:=ql h1 (q8u _ _ _) (z9 _) (w7 (by exact_mod_cast c1))
 _ <=8*q3 ((M*N:ℕ):ℝ):=by linarith only [bi,h3]
 _ <=(q3 ((M*N:ℕ):ℝ))^(2:ℝ):=by{
rw[k8];have h8:8<=q3 ((M*N:ℕ):ℝ):=(by linarith only [h3,h5,hp]);nlinarith only [h8]}}
 have hw:∀ m∈q8 M (2*M),∀ n∈q8 N (2*N),‖W m n‖<=1:=fun m _ n _=>by
  dsimp[W];rw[vn,tn,ve,vb];have h2:|q1f x h k J (m*n+h)|<=1:=by unfold q1f;split_ifs <;> norm_num
  exact (ql (by exact_mod_cast yh (n:=m*n+h)) h2 (z9 _) wm).trans_eq (wh 1)
 let K:ℕ:=fg 2 ((q1n x)^k)+1
 have e1:∀ a∈jx x h k J,a<2^K:=fun a ha=>
  (qgv (by omega) hJ a ha).trans_lt (ps (by norm_num) _)
 obtain ⟨b0,ja⟩:=qpt h4 hk hMN_lo hu (w1 x d2);set B_pure:ℝ:=(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)) with hBpure_def;have h7:0<=B_pure:=by positivity
 let T:ℝ:=(x:ℝ)^(3:ℕ);let T_rm:ℝ:=(x:ℝ)^(2:ℕ);let B_mellin:ℝ:=C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/T_rm
 have hi:∀ t∈wg (-T) T,
   let s:ℂ:=((1/q3 (x:ℝ):ℝ):ℂ)+(t:ℂ)*I
   ‖∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(j1 m*(m:ℂ)^(-s))*(j2 n*(n:ℂ)^(-s))*W m n‖<=B_mellin:=by
  intro t ht;dsimp only;let σ:ℝ:=1/q3 (x:ℝ);let hf:ℕ->ℂ:=fun m=>j1 m*(m:ℂ)^(-(t:ℂ)*I);let l:ℕ->ℂ:=fun n=>j2 n*(n:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I))
  have g1:(∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(j1 m*(m:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I)))*(j2 n*(n:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I)))*W m n)=∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(hf m*(m:ℂ)^(-(σ:ℂ)))*l n*W m n:=q6 rfl fun m hm=>q6 rfl fun n _=>by{
have v:0< m:=by have:=(qr.mp hm).1;omega
have bb:(m:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I))=(m:ℂ)^(-(t:ℂ)*I)*(m:ℂ)^(-(σ:ℂ)):=by
    rw[<-nl _ _ (by exact_mod_cast v.ne')];congr 1;ring
dsimp[hf,l];rw[bb];ring}
  rw[g1]
  have k0:∀ m∈q8 M (2*M),‖hf m‖<=1:=fun m hm=>by
   have v:0< m:=(by have:=(qr.mp hm).1;omega);dsimp[hf];rw[vn,yg v];simp only[neg_mul,neg_re,mul_I_re,ofReal_im,neg_zero,cj,wh];exact z m hm
  have o:∀ n∈q8 N (2*N),‖l n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ):=fun n hn=>by{
have vi:0< n:=(by have:=(qr.mp hn).1;omega);dsimp[l];rw[vn,yg vi];rw[show (-(((σ:ℝ):ℂ)+(t:ℂ)*I)).re=-σ by simp]
have c3:(n:ℝ)^(-σ)<=1:=
 gf (by exact_mod_cast vi) (by dsimp[σ];linarith [px.mpr hv])
exact (ql (h9 n hn) c3 (by positivity) (by positivity)).trans_eq (wh _)}
  have he:∀ n∈q8 N (2*N),l n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p:=fun n _ hne=>by{
have c4:q07 (q1n x) h n≠0:=fun h0=>hne (by dsimp[l,j2];rw[h0];simp)
unfold q07 q2z at c4
exact ⟨by by_contra hnc;apply c4;rw[qu hnc,zk],
       by by_contra hnr;apply c4;rw[qu hnr,zn]⟩}
  refine va hM hN (by dsimp[σ];positivity) (by dsimp[σ];rw[gm hv];linarith)
   wm (by positivity) (gi (by exact_mod_cast (by omega:1<=x))) h7
   k0 o hw fun ξ hξ=>?_
  let v0:ℝ:=ξ - t;let i:ℕ->ℂ:=fun m=>(if m.Coprime h then (1:ℂ) else 0)*((moebius m:ℤ):ℂ)*q25 (q1n x) m*(m:ℂ)^((v0:ℂ)*I)
  have vs:(∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(hf m*(m:ℂ)^((ξ:ℂ)*I))*l n*W m n)=q5t x h k J M N i l:=by{
unfold q5t;refine q6 rfl fun m hm=>q6 rfl fun n _=>?_;have v:0< m:=(by have:=(qr.mp hm).1;omega)
have bb:(m:ℂ)^(-(t:ℂ)*I)*(m:ℂ)^((ξ:ℂ)*I)=(m:ℂ)^(((v0:ℝ):ℂ)*I):=by
 rw[<-nl _ _ (by exact_mod_cast v.ne')];congr 1;dsimp[v0];push_cast;ring
dsimp[hf,i,W,j1];rw[<-qj4 (q1n x) h m v0,<-bb];ring}
  rw[vs]
  have hv0:|v0|<=((M*N:ℕ):ℝ)^(5:ℝ):=by{
have vw:(x:ℝ)/4<=((M*N:ℕ):ℝ):=by
 rw[vy (by norm_num)]
 linarith only [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast hMN_lo]
have jt:(256:ℝ)<=(x:ℝ):=by exact_mod_cast h4
calc |ξ - t|<=|ξ|+|t|:=abs_sub ξ t
 _ <=(x:ℝ)^(2:ℕ)+(x:ℝ)^(3:ℕ):=zb (d5.mpr hξ) (d5.mpr ht)
 _ <=((x:ℝ)/4)^(5:ℕ):=by{
have hx2:(2048:ℝ)<=(x:ℝ)^(2:ℕ):=by nlinarith only [jt]
have hx3:(x:ℝ)^(2:ℕ)<=(x:ℝ)^(3:ℕ):=by
  rw[pow_succ];exact ny (z4 (x:ℝ)) (show (1:ℝ)<=(x:ℝ) by linarith only [jt])
have d3:2048*(x:ℝ)^(3:ℕ)<=(x:ℝ)^(5:ℕ):=by
  rw[show (5:ℕ)=2+3 by norm_num,pow_add]
  exact q7 hx2 (gj js.le 3)
have f6:((x:ℝ)/4)^(5:ℕ)=(x:ℝ)^(5:ℕ)/1024:=(by ring);linarith only [hx3,d3,f6]}
 _ <=((M*N:ℕ):ℝ)^(5:ℝ):=by{
rw[show (5:ℝ)=((5:ℕ):ℝ) by norm_num,qq]
exact qp (by positivity) vw 5}}
  have j0:∀ m∈q8 M (2*M),‖i m‖<=1:=fun m hm=>by
   have v:0< m:=(by have:=(qr.mp hm).1;omega);dsimp[i];rw[<-qj4 (q1n x) h m v0,vn,yg v];simp only[mul_I_re,ofReal_im,neg_zero,cj,wh];exact z m hm
  have hd:∀ m∈q8 M (2*M),i m≠0->∀ p∈m.primeFactors,q1n x< p:=fun m _ hne=>by
   by_contra hnot;apply hne;dsimp[i,q25];rw[qu hnot];ring
  have a0:∀ m∈q8 M (2*M),i m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p:=
   fun m hm hne=>⟨by by_contra hnc;apply hne;dsimp[i];rw[qu hnc];ring,hd m hm hne⟩
  refine qll hΘlo hΘhi h4 dq hk hM hN hMN_lo hMN_hi hCh_x hN_ge hJ
   hp v3 hu h3 hq hV_pos b4 (fun j hj=>(k1 x h kd hh vc j hj).2)
   e1 b0 ja (hL_exp10 x cv) (w0 x d1) (hr x ct)
   j0 o hd fun j _=>?_
  have g2:=e2 x h M N J l j v0 wt hh hxh hM hN hMN_lo hMN_hi hM_ge hN_ge hJ hv0 o he;have h00:=f5 x h M N J i l j wv hh hCh_x hM hN hMN_lo hMN_hi hM_ge hN_ge hJ j0 a0 o he;have h1:(q68 x h k J M N i l j:ℝ)=(q71 x h k J M N i l j A0+q5c x h k J M N i l j A0).re:=by rw[<-qe7];simp
  rw[h1];exact (uh _).trans ((k9 _ _).trans (by linarith))
 have f4:=qno (hx:=by omega) hM hN wm (by positivity)
  (gi (by exact_mod_cast (by omega:1<=x))) (by dsimp[B_mellin];positivity)
  z h9 hw hi
 have uv:|∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then (moebius m:ℝ)*q07 (q1n x) h m*(q5i (q6k Θ x) n*q07 (q1n x) h n)*(moebius (m*n+h):ℝ)*q1f x h k J (m*n+h)
   else 0| =
   ‖∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then j1 m*j2 n*W m n else 0‖:=by
  rw[<-vb,<-ve];congr 1;push_cast;refine q6 rfl fun m _=>q6 rfl fun n _=>?_
  split_ifs
  . dsimp[j1,j2,W];push_cast;ring
  . simp
 rw[uv];exact f4.trans (qgw (Ch:=Ch) (k:=k) h4 hMN_hi ug v3 h7 hCpre_def hBpure_def h5 h3 hq (jb x vu))
private lemma qgx
  {Θ:ℝ} (hΘhi:Θ<1) {k x h:ℕ} {J:Finset ℕ} {A_pat A_box:ℝ}
  (hn:64<=x) (h6:A_box=A_pat+4) (hl:16<=q3 (x:ℝ))
  (l:1<=q6k Θ x) (h1:(2*(x:ℝ))^(q0z Θ/2)<=(q6k Θ x:ℝ))
  (v:((fg 2 (2*x/q6k Θ x+1)+1:ℕ):ℝ)<=4*q3 (x:ℝ))
  (h7:∀ M N:ℕ,1<=M->1<=N->x<=4*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ)->
    |∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then (moebius m:ℝ)*q07 (q1n x) h m*(q5i (q6k Θ x) n*q07 (q1n x) h n)*(moebius (m*n+h):ℝ)*q1f x h k J (m*n+h)
     else 0|<=(x:ℝ)/(q3 (x:ℝ))^A_box) :
  |∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),if x< d*r/\d*r<=2*x then (moebius d:ℝ)*q07 (q1n x) h d*(q5i (q6k Θ x) r*q07 (q1n x) h r)*(moebius (d*r+h):ℝ)*q1f x h k J (d*r+h)
    else 0|<=(x:ℝ)/(q3 (x:ℝ))^A_pat:=by
 have hg:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have z:0< q3 (x:ℝ):=by linarith
 let I_max:ℕ:=fg 2 (2*x/q6k Θ x+1)+1
 let F2:ℕ->ℕ->ℝ:=fun d r=>if x< d*r/\d*r<=2*x then (moebius d:ℝ)*q07 (q1n x) h d*(q5i (q6k Θ x) r*q07 (q1n x) h r)*(moebius (d*r+h):ℝ)*q1f x h k J (d*r+h)
  else 0
 have h4:(∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),F2 d r)=∑ i∈qi I_max,∑ j∈qi I_max,∑ d∈q8 (2^i*q6k Θ x) (2*(2^i*q6k Θ x)),∑ r∈q8 (2^j*q6k Θ x) (2*(2^j*q6k Θ x)),F2 d r:=by{
rw[qem l (fun d=>∑ r∈q8 (q6k Θ x) (2*x),F2 d r) (fun d hd=>qx fun r hr=>by
   have he:1<=r:=by have:=(qr.mp hr).1;omega
   dsimp[F2];rw[qu (by intro hc;nlinarith)])]
refine q6 rfl fun i _=>?_
rw[q6 rfl fun d hd=>qem l (F2 d) (fun r hr=>by
  have hb:1<=d:=by have:=(qr.mp hd).1;omega
  dsimp[F2];rw[qu (by intro hc;nlinarith)]),qo]}
 change |∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),F2 d r|<=_;rw[h4]
 have h2:∀ i∈qi I_max,∀ j∈qi I_max,
    |∑ d∈q8 (2^i*q6k Θ x) (2*(2^i*q6k Θ x)),∑ r∈q8 (2^j*q6k Θ x) (2*(2^j*q6k Θ x)),F2 d r|<=
    (x:ℝ)/(q3 (x:ℝ))^A_box:=fun i _ j _=>by
  let M:=2^i*q6k Θ x;let N:=2^j*q6k Θ x
  by_cases o:x<=4*(M*N)/\M*N<=2*x
  {
have hM1:1<=M:=yf (mx (by norm_num)) l
have hN1:1<=N:=yf (mx (by norm_num)) l
have h0:((M*N:ℕ):ℝ)^(q0z Θ/2)<=(2*(x:ℝ))^(q0z Θ/2):=
 z2 (qf _) (by exact_mod_cast o.2) (by have:=qb4 hΘhi;linarith)
have h9:(q6k Θ x:ℝ)<=(M:ℝ):=by
 exact_mod_cast m4 (q6k Θ x) (mx (by norm_num):0<2^i)
have ha:(q6k Θ x:ℝ)<=(N:ℝ):=by
 exact_mod_cast m4 (q6k Θ x) (mx (by norm_num):0<2^j)
exact h7 M N hM1 hN1 o.1 o.2 (h0.trans (h1.trans h9)) (h0.trans (h1.trans ha))}
  {
have h5:(∑ d∈q8 M (2*M),∑ r∈q8 N (2*N),F2 d r)=0:=qx fun d hd=>qx fun r hr=>by
   have hb:=qr.mp hd;have he:=qr.mp hr;dsimp[F2];rw[qu];rintro ⟨hlo,hhi⟩;exact o ⟨by nlinarith,by nlinarith⟩
rw[h5,tv];positivity}
 calc _ <=∑ i∈qi I_max,∑ j∈qi I_max,
       |∑ d∈q8 (2^i*q6k Θ x) (2*(2^i*q6k Θ x)),∑ r∈q8 (2^j*q6k Θ x) (2*(2^j*q6k Θ x)),F2 d r|:=
     (zv _ _).trans (qc fun _ _=>zv _ _)
  _ <=∑ _i∈qi I_max,∑ _j∈qi I_max,((x:ℝ)/(q3 (x:ℝ))^A_box):=qc fun i hi=>qc fun j hj=>h2 i hi j hj
  _ = (I_max:ℝ)^2*((x:ℝ)/(q3 (x:ℝ))^A_box):=by simp[qz,w4,sq,w8]
  _ <=(16*(q3 (x:ℝ))^2)*((x:ℝ)/(q3 (x:ℝ))^A_box):=
     q7 (by have:=qp (qf _) v 2;linarith) (by positivity)
  _ <=(x:ℝ)/(q3 (x:ℝ))^A_pat:=by{
have h8:16*(q3 (x:ℝ))^2<=(q3 (x:ℝ))^(4:ℝ):=by
  rw[show (4:ℝ)=(4:ℕ) by norm_num,qq]
  have hf:(16:ℝ)<=(q3 (x:ℝ))^2:=(by nlinarith);have hm:=q7 hf (z4 (q3 (x:ℝ)));linarith [show (q3 (x:ℝ))^2*(q3 (x:ℝ))^2=(q3 (x:ℝ))^4 by ring]
have h3:(q3 (x:ℝ))^(4:ℝ)*((x:ℝ)/(q3 (x:ℝ))^A_box)=(x:ℝ)/(q3 (x:ℝ))^A_pat:=by
  have : (q3 (x:ℝ))^A_box=(q3 (x:ℝ))^A_pat*(q3 (x:ℝ))^(4:ℝ):=(by rw[<-vh z,h6]);rw[this];field_simp [(wx z (4:ℝ)).ne']
exact (q7 h8 (by positivity)).trans_eq h3}
private lemma qg2
  (Ch:ℕ) (hg:1<=Ch) (η:ℝ) (k2:0< η) :
  ∃ x0:ℕ,16<=x0/\∀ x h:ℕ,x0<=x->1<=h->(h:ℝ)<=qb (2*(q3 (x:ℝ))^((1:ℝ)/3))->h<=Ch*x->
   |∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)|<=η*(x:ℝ):=by
 let Θ:ℝ:=1/2;have hΘlo:(1/2:ℝ)<=Θ:=le_rfl;have hΘhi:Θ<1:=by norm_num
 have z:q7f Θ:=GoldbachSubexp.grh_half
 let A_pat:ℝ:=6;let A_box:ℝ:=10
 obtain ⟨k,hk,A0,uf,hp,_,j2⟩:=
  qfy_subexp hΘlo hΘhi z Ch hg wm (by norm_num:(0:ℝ)<=2) (2*A_box+20)
 obtain ⟨ho,_,j0⟩:=qea hΘlo hΘhi z k (η/2) (by linarith)
 obtain ⟨hq,_,ja⟩:=qfs hΘlo hΘhi z Ch k hg A_pat
 obtain ⟨hn,_,hy⟩:=
  qma Ch k hg hk A0 uf A_box (by dsimp[A_box];norm_num) hp j2
 obtain ⟨v3,_,h3⟩:=
  q54 4 0 (q0z Θ/2) (by norm_num) (by have:=qb4 hΘhi;linarith)
 obtain ⟨kd,_,up⟩:=qdk (3*k) (by omega)
 let x0:ℕ:=max (max (max ho hq) (max hn v3))
  (max kd (max Ch (max 64 (⌈qb (64/η+16)⌉₊+1))))
 refine ⟨x0,by omega,fun x h hx hh hxh hCh_x=>?_⟩
 have k1:64<=x:=by omega
 have i:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have hL_ge:64/η+16<=q3 (x:ℝ):=by{
have h1:qb (64/η+16)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb (64/η+16)⌉₊<=x by omega))
calc 64/η+16=q3 (qb (64/η+16)):=(cm _).symm
 _ <=q3 (x:ℝ):=we (z1 _) h1}
 have uv:1<=q3 (x:ℝ):=by linarith [show 0<64/η by positivity]
 have o:0< q3 (x:ℝ):=by linarith
 have hj:h<=x^2:=by
  have hz:Ch<=x:=by omega
  rw[sq];exact hCh_x.trans (yw x hz)
 have l:(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ))=(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*(if qhl x h k (n+h) then 1 else 0))+(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*(if q6p x h k (n+h) then 1 else 0)):=by{
rw[<-zc];refine q6 rfl fun n _=>?_;unfold qhl q6p
by_cases ji:3*k<=(q9h x h (n+h)).card
. rw[v8 ji,qu (by omega)];ring
. rw[qu ji,v8 (by omega)];ring}
 have ht:|∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*(if q6p x h k (n+h) then 1 else 0)|<=(η/2)*(x:ℝ):=by{
calc _ <=∑ n∈q8 x (2*x),|vonMangoldt n*(moebius (n+h):ℝ)*(if q6p x h k (n+h) then 1 else 0)|:=zv _ _
 _ <=∑ n∈q8 x (2*x),(if q6p x h k (n+h) then vonMangoldt n else 0):=qc fun n _=>by{
split_ifs
. rw[wh,gk,vz yj];have vu:|(moebius (n+h):ℝ)|<=1:=(by exact_mod_cast yh (n:=n+h));nlinarith [yj (n:=n)]
. simp}
 _ <=(η/2)*(x:ℝ):=j0 x h (by omega) hh hj}
 have hb:(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*(if qhl x h k (n+h) then 1 else 0))=∑ J∈(qi (q6j x)).powersetCard (3*k),∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*q1f x h k J (n+h):=by simp_rw[ql3,qd];exact qo
 have hi:(2*(x:ℝ))^(q0z Θ/2)<=(q6k Θ x:ℝ):=by{
have h4:=h3 x (by omega);rw[cj,wh] at h4
have u3:(2:ℝ)^(q0z Θ/2)<=2:=by
 have hd:q0z Θ/2<=1:=by have:=qm3 hΘlo;linarith
 have ha:(2:ℝ)^(q0z Θ/2)<=(2:ℝ)^(1:ℝ):=
  qg (by norm_num) hd
 rwa[za] at ha
have jt:(2*(x:ℝ))^(q0z Θ/2)<=2*(x:ℝ)^(q0z Θ/2):=by
 rw[Real.mul_rpow (by norm_num) i.le];exact q7 u3 (by positivity)
have jb:(x:ℝ)^(q0z Θ/2)*(x:ℝ)^(q0z Θ/2)=(x:ℝ)^(q0z Θ):=by rw[<-vh i];congr 1;ring
have v1:=gb ((x:ℝ)^(q0z Θ));have hm:=vg i.le (q0z Θ/2);unfold q6k;nlinarith only [h4,jt,jb,v1,hm]}
 have hf:1<=q6k Θ x:=by{
have h1:(1:ℝ)<=(2*(x:ℝ))^(q0z Θ/2):=
 y9 (by exact_mod_cast (by omega:1<=2*x)) (by have:=qb4 hΘhi;linarith)
exact_mod_cast (show (1:ℝ)<=(q6k Θ x:ℝ) by linarith)}
 have h0:((fg 2 (2*x/q6k Θ x+1)+1:ℕ):ℝ)<=4*q3 (x:ℝ):=by{
have ha:(2:ℝ)^(fg 2 (2*x/q6k Θ x+1))<=3*(x:ℝ):=by
 have h1:2^fg 2 (2*x/q6k Θ x+1)<=2*x/q6k Θ x+1:=r8 2 (xb _);have h2:2*x/q6k Θ x<=2*x:=fp _ _;exact_mod_cast (show 2^fg 2 (2*x/q6k Θ x+1)<=3*x by omega)
have js:=we (by positivity) ha
rw[bf,dv (by norm_num) i.ne'] at js
have hl:2*q3 3<=q3 (x:ℝ):=by
 have h9:=we (by norm_num) (by exact_mod_cast (by omega:9<=x):(9:ℝ)<=(x:ℝ))
 rw[show (9:ℝ)=(3:ℝ)^(2:ℕ) by norm_num,bf] at h9;push_cast at h9;linarith
have hm:(0:ℝ)<=(fg 2 (2*x/q6k Θ x+1):ℝ):=qf _;have j1:16<=q3 (x:ℝ):=by linarith [show 0<64/η by positivity]
push_cast;nlinarith only [js,hl,j1,hm,qck]}
 have he:∀ J∈(qi (q6j x)).powersetCard (3*k),
   |∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*q1f x h k J (n+h)|<=2*(x:ℝ)/(q3 (x:ℝ))^A_pat:=fun J hJ=>by
  have hv:=ja x h J (by omega) hh hCh_x hJ
  have v:=qgx (J:=J) (A_pat:=A_pat) (A_box:=A_box)
   hΘhi k1 (by dsimp[A_box,A_pat];norm_num) (by linarith [show 0<64/η by positivity])
   hf hi h0 (fun M N hM hN hlo hhi hMg hNg=>
    hy x h M N J (by omega) hh hxh hCh_x hM hN hlo hhi hMg hNg hJ)
  have k0:=abs_sub_abs_le_abs_sub
   (∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*q1f x h k J (n+h))
   (∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),if x< d*r/\d*r<=2*x then (moebius d:ℝ)*q07 (q1n x) h d*(q5i (q6k Θ x) r*q07 (q1n x) h r)*(moebius (d*r+h):ℝ)*q1f x h k J (d*r+h) else 0)
  have hw:2*(x:ℝ)/(q3 (x:ℝ))^A_pat=
    (x:ℝ)/(q3 (x:ℝ))^A_pat+(x:ℝ)/(q3 (x:ℝ))^A_pat:=by ring
  linarith [hv,v,k0,hw]
 have h8:(((qi (q6j x)).powersetCard (3*k)).card:ℝ)<=q3 (x:ℝ):=by{
rw[ni,ky];have h1:(da (q6j x) (3*k):ℝ)<=(q6j x:ℝ)^(3*k):=by exact_mod_cast Nat.choose_le_pow (q6j x) (3*k)
have h2:(q6j x:ℝ)<=q3 (q3 (x:ℝ)):=by
 have u1:0<=q3 (q3 (x:ℝ)):=w7 (by linarith)
 linarith [q8b (by omega:16<=x)]
exact h1.trans ((qp (qf _) h2 (3*k)).trans (up x (by omega)))}
 have hu:|∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*(if qhl x h k (n+h) then 1 else 0)|<=(η/2)*(x:ℝ):=by{
rw[hb]
calc _ <=∑ J∈(qi (q6j x)).powersetCard (3*k),
      |∑ n∈q8 x (2*x),vonMangoldt n*(moebius (n+h):ℝ)*q1f x h k J (n+h)|:=
   zv _ _
 _ <=∑ _J∈(qi (q6j x)).powersetCard (3*k),(2*(x:ℝ)/(q3 (x:ℝ))^A_pat):=qc he
 _ = (((qi (q6j x)).powersetCard (3*k)).card:ℝ)*(2*(x:ℝ)/(q3 (x:ℝ))^A_pat):=by rw[qz,w4]
 _ <=q3 (x:ℝ)*(2*(x:ℝ)/(q3 (x:ℝ))^A_pat):=
   q7 h8 (by positivity)
 _ = (2/(q3 (x:ℝ))^(5:ℝ))*(x:ℝ):=by{
have ug:(q3 (x:ℝ))^A_pat=q3 (x:ℝ)*(q3 (x:ℝ))^(5:ℝ):=by{
calc (q3 (x:ℝ))^A_pat=(q3 (x:ℝ))^((1:ℝ)+5):=by congr 1;dsimp[A_pat];norm_num
 _ = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(5:ℝ):=vh o 1 5
 _ = q3 (x:ℝ)*(q3 (x:ℝ))^(5:ℝ):=by rw[za]}
rw[ug];field_simp [o.ne']}
 _ <=(η/2)*(x:ℝ):=by{
refine q7 ?_ i.le;rw[vy (wx o _)]
have h5:4/η<=(q3 (x:ℝ))^(5:ℝ):=by{
rw[show (5:ℝ)=(5:ℕ) by norm_num,qq]
have vc:4/η<=64/η:=qm (by norm_num) k2.le
have h1:4/η<=q3 (x:ℝ):=by linarith
have h2:q3 (x:ℝ)<=q3 (x:ℝ)^5:=by
 calc q3 (x:ℝ)=q3 (x:ℝ)^1:=(pow_one _).symm
  _ <=q3 (x:ℝ)^5:=gg uv (by norm_num)
linarith}
have h6:=q5 h5 (by linarith:0<=η/2)
have h7:(η/2)*(4/η)=2:=(by field_simp [k2.ne'];ring);linarith}}
 rw[l];exact (lf _ _).trans (by linarith)
private lemma qlk
   {x h u sr:ℕ} {η:ℝ} (hg:0< η) (j2:64<=u) (h0:u<=x)
   (hy:2*u<=sr) (hw:sr<=2*u+1)
   (hv:32/η+16<=q3 (u:ℝ))
   (l:(1/2:ℝ)*q3 (x:ℝ)<=q3 (u:ℝ))
   (hq:0< q3 (x:ℝ))
   (hi:|∑ n∈q8 u (2*u),vonMangoldt n*(moebius (n+h):ℝ)|<=η*(u:ℝ))
   (o:(((q9 1 (2*u)).filter vm).card:ℝ)<=4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ))
   (hj:(16/η)*(q3 (u:ℝ))^(2:ℝ)<=(u:ℝ)^(1/2:ℝ))
   (h7:(16/η)*(q3 ((2*u:ℕ):ℝ))^(2:ℝ)<=((2*u:ℕ):ℝ)^(1/2:ℝ)) :
   |∑ p∈(q8 u sr).filter vm,(moebius (p+h):ℝ)|<=12*η*(x:ℝ)/(2*q3 (x:ℝ)):=by
 have hf:(0:ℝ)<(u:ℝ):=by exact_mod_cast (by omega:0< u)
 have i:0< q3 (u:ℝ):=by linarith [show 0<32/η by positivity]
 have hb:|∑ p∈(q8 u sr).filter vm,(moebius (p+h):ℝ)|<=
     |∑ p∈(q8 u (2*u)).filter vm,(moebius (p+h):ℝ)|+1:=by
   by_cases heq:sr=2*u
   . rw[heq];linarith
   {
have hu:sr=2*u+1:=by omega
rw[hu,show q8 u (2*u+1)=insert (2*u+1) (q8 u (2*u)) by
  ext n;simp only[qr,wz];omega,Finset.filter_insert]
split_ifs
. rw[yv (by simp)]
  have k0:|(moebius (2*u+1+h):ℝ)|<=1:=(by exact_mod_cast yh (n:=2*u+1+h));exact (lf _ _).trans (by linarith)
. linarith}
 have hm:=qcp (h:=h) (by omega) o
 have ha:=qm hi i.le
 have hl:((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ)/q3 (u:ℝ)<=η*(u:ℝ)/q3 (u:ℝ):=by{
have z:(0:ℝ)<((2*u:ℕ):ℝ):=by exact_mod_cast (by omega:0<2*u)
have hr:((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ)<=η*(u:ℝ):=by{
have hd:3*(q3 ((2*u:ℕ):ℝ))*q3 ((2*u:ℕ):ℝ)=(3*η/16)*((16/η)*(q3 ((2*u:ℕ):ℝ))^(2:ℝ)):=by rw[k8];field_simp [hg.ne']
calc _ = (Nat.sqrt (2*u):ℝ)*((fg 2 (2*u)+1:ℕ):ℝ)*q3 ((2*u:ℕ):ℝ):=by push_cast;ring
  _ <=((2*u:ℕ):ℝ)^(1/2:ℝ)*(3*q3 ((2*u:ℕ):ℝ))*q3 ((2*u:ℕ):ℝ):=by{
have h1:=qex (2*u);have h2:=qjx (by omega:4<=2*u);gcongr}
  _ = (3*η/16)*((2*u:ℕ):ℝ)^(1/2:ℝ)*((16/η)*(q3 ((2*u:ℕ):ℝ))^(2:ℝ)):=by rw[w8,hd];ring
  _ <=(3*η/16)*((2*u:ℕ):ℝ)^(1/2:ℝ)*((2*u:ℕ):ℝ)^(1/2:ℝ):=
      q5 h7 (by positivity)
  _ = (3*η/16)*((2*u:ℕ):ℝ):=by rw[w8,<-vh z];norm_num
  _ <=η*(u:ℝ):=by{
have j1:(3*η/16)*((2*u:ℕ):ℝ)=(3/8:ℝ)*(η*(u:ℝ)):=(by push_cast;ring);have k1:0<=η*(u:ℝ):=(by positivity);linarith}}
exact qm hr i.le}
 have h8:8*(u:ℝ)/(q3 (u:ℝ))^2<=(η/2)*(u:ℝ)/q3 (u:ℝ):=by{
rw[gs (xe i) i];have jb:16/η<=32/η:=qm (by norm_num) hg.le
have h1:=q5 (by linarith:16/η<=q3 (u:ℝ)) (by linarith:0<=η/2)
have h2:(η/2)*(16/η)=8:=(by field_simp [hg.ne'];ring);have h3:8<=(η/2)*q3 (u:ℝ):=(by linarith);have h4:=q7 h3 (b9 hf i).le;linarith}
 have h9:(1:ℝ)<=(η/2)*(u:ℝ)/q3 (u:ℝ):=by{
rw[wd i];have jt:1<=q3 (u:ℝ):=by linarith [show 0<32/η by positivity]
have hp:q3 (u:ℝ)<=(q3 (u:ℝ))^(2:ℝ):=by rw[k8];nlinarith
have h3:(16/η)*q3 (u:ℝ)<=(u:ℝ)^(1/2:ℝ):=
  (q5 hp (by positivity)).trans hj
have he:(u:ℝ)^(1/2:ℝ)<=(u:ℝ):=by{
have ht:(u:ℝ)^(1/2:ℝ)<=(u:ℝ)^(1:ℝ):=
  qg (by exact_mod_cast (by omega:1<=u)) (by norm_num)
rwa[za] at ht}
have h4:=q5 (h3.trans he) (by linarith:0<=η/2)
have h5:(η/2)*(16/η)=8:=(by field_simp [hg.ne'];ring);have h6:8*q3 (u:ℝ)<=(η/2)*(u:ℝ):=(by rw[<-w8,h5] at h4;exact h4);linarith}
 have v:(u:ℝ)<=(x:ℝ):=by exact_mod_cast h0
 have hn:η*(u:ℝ)/q3 (u:ℝ)+η*(u:ℝ)/q3 (u:ℝ)+(η/2)*(u:ℝ)/q3 (u:ℝ)+(η/2)*(u:ℝ)/q3 (u:ℝ)=
     3*η*(u:ℝ)/q3 (u:ℝ):=by ring
 calc |∑ p∈(q8 u sr).filter vm,(moebius (p+h):ℝ)|
     <= 3*η*(u:ℝ)/q3 (u:ℝ):=by linarith [hb,hm,ha,hl,h8,h9,hn]
   _ <=3*η*(x:ℝ)/((1/2:ℝ)*q3 (x:ℝ)):=
       div_le_div₀ (by positivity) (q5 v (by positivity)) (by positivity) l
   _ = 12*η*(x:ℝ)/(2*q3 (x:ℝ)):=by ring
private lemma qns (x h R:ℕ) :
  let s:ℕ->ℕ:=fun r=>x/2^r
  (∑ p∈(q9 1 x).filter vm,(moebius (p+h):ℝ))=(∑ p∈(q9 1 (s R)).filter vm,(moebius (p+h):ℝ))+∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (p+h):ℝ):=by
 intro s
 have o:∀ r,s (r+1)<=s r:=fun r=>by
  dsimp[s];rw[pow_succ,<-ut];exact fp _ _
 have i:∀ m:ℕ,(∑ p∈(q9 1 (s m)).filter vm,(moebius (p+h):ℝ))+∑ r∈qi m,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (p+h):ℝ)=∑ p∈(q9 1 x).filter vm,(moebius (p+h):ℝ):=fun m=>by{
induction m with
| zero=>simp[s]
| succ m ih=>
 rw[nh,<-p6];have h3:s (m+1)<=s m:=o m
 have l:(∑ p∈(q9 1 (s (m+1))).filter vm,(moebius (p+h):ℝ))+(∑ p∈(q8 (s (m+1)) (s m)).filter vm,(moebius (p+h):ℝ))=∑ p∈(q9 1 (s m)).filter vm,(moebius (p+h):ℝ):=by{
rw[<-x7]
. congr 1;ext p;simp only[bp,q4,qk,qr];constructor
  . rintro (⟨⟨h1,h2⟩,hp⟩ | ⟨⟨h1,h2⟩,hp⟩) <;> exact ⟨⟨by omega,by omega⟩,hp⟩
  {
rintro ⟨⟨h1,h2⟩,hp⟩
by_cases v:p<=s (m+1)
. exact Or.inl ⟨⟨h1,v⟩,hp⟩
. exact Or.inr ⟨⟨by omega,h2⟩,hp⟩}
. rw[wr];intro p z h0;have:=(qk.mp (q4.mp z).1).2;have:=(qr.mp (q4.mp h0).1).1;omega}
 rw[add_right_comm,l];exact ih}
 exact (i R).symm
lemma mod8_main_theorem_subexp
  {ε:ℝ} (ab:0< ε) :
  ∃ x₀:ℕ,∀ x:ℕ,x₀<=x->∀ h:ℕ,1<=h->(h:ℝ)<=qb ((q3 (x:ℝ))^((1:ℝ)/3))->
   |∑ p∈(q9 1 x).filter vm,(moebius (p+h):ℝ)|<=ε*(((q9 1 x).filter vm).card:ℝ):=by
 let Θ:ℝ:=1/2;have hΘlo:(1/2:ℝ)<=Θ:=le_rfl;have hΘhi:Θ<1:=by norm_num
 have jb:q7f Θ:=GoldbachSubexp.grh_half
 let l:ℝ:=min ε 1;have ha:0< l:=lt_min ab zero_lt_one;have hv:l<=ε:=la _ _;let R:ℕ:=fg 2 (⌈64/l⌉₊+2)+2;have vt:1<=R:=by dsimp[R];omega
 have hy:64/l<=(2:ℝ)^R:=by{
have h1:=ps (by norm_num:1<2) (⌈64/l⌉₊+2)
have h2:=gc (by norm_num:1<=2) (by dsimp[R];omega:fg 2 (⌈64/l⌉₊+2)+1<=R)
have h3:(64/l:ℝ)<=((⌈64/l⌉₊+2:ℕ):ℝ):=by push_cast;linarith [Nat.le_ceil (64/l)]
exact h3.trans (by exact_mod_cast h1.le.trans h2)}
 let Ch:ℕ:=1;have w0:1<=Ch:=le_rfl
 let η:ℝ:=l/(48*(R:ℝ));have vi:0< η:=by positivity
 obtain ⟨hw,_,hp⟩:=qko hΘlo hΘhi jb;obtain ⟨js,_,w1⟩:=qg2 Ch w0 η vi;obtain ⟨jt,_,h8⟩:=q54 (16/η) 2 (1/2:ℝ) (by positivity) (by norm_num)
 set h7:ℕ:=⌈qb (32/η+16)⌉₊+1 with hu_ceil_def;set i:ℕ:=max (max hw js) (max jt (max 64 h7)) with hu_min_def;have hd:hw<=i:=(vk _ _).trans (vk _ _);have u3:js<=i:=(vf _ _).trans (vk _ _);have ht:jt<=i:=(vk _ _).trans (vf _ _);have z:64<=i:=(vk _ _).trans ((vf _ _).trans (vf _ _));have h5:h7<=i:=(vf _ _).trans ((vf _ _).trans (vf _ _));clear hu_min_def;set x₀:ℕ:=max (2^(R+2)*i) (2^(R+2)*(⌈(16*(R:ℝ))/l⌉₊+16)) with hx0_def;refine ⟨x₀,fun x hx h hlo hhi=>?_⟩;have o:2^(R+2)*i<=x:=(vk _ _).trans hx;clear hx0_def hx
 have hu:(0:ℝ)<(x:ℝ):=by
  have : 1<=2^(R+2):=mx (by norm_num)
  exact_mod_cast (show 0< x by nlinarith only [o,z,this])
 have ho:0< q3 (x:ℝ):=fb (by
  have : 1<=2^(R+2):=mx (by norm_num)
  exact_mod_cast (show 1< x by nlinarith only [o,z,this]))
 have j0:(x:ℝ)/(2*q3 (x:ℝ))<=(((q9 1 x).filter vm).card:ℝ):=by
  have : i<=x:=(m4 i (mx (by norm_num))).trans o
  exact (hp x (hd.trans this)).1
 have hn:(2:ℝ)^(R+1)<=(x:ℝ)^(1/2:ℝ):=by{
have vc:2^R<=i:=by{
have kd:q3 ((2:ℝ)^R)<=32/η+16:=by{
rw[bf]
have vw:32/η=1536*(R:ℝ)/l:=by
 dsimp[η];have up:(R:ℝ)≠0:=(by positivity);field_simp [ha.ne',up];ring
have ji:(0:ℝ)<=(R:ℝ):=qf R;have ug:(R:ℝ)<=1536*(R:ℝ)/l:=(by rw[wd ha];nlinarith only [ha,fx ε 1,ji]);nlinarith only [qhp,vw,ug,ji]}
have he:(2:ℝ)^R<=qb (32/η+16):=by{
calc (2:ℝ)^R=qb (q3 ((2:ℝ)^R)):=(cl (by positivity)).symm
 _ <=qb (32/η+16):=w9.mpr kd}
have hb:2^R<=⌈qb (32/η+16)⌉₊:=by
    have k1:((2^R:ℕ):ℝ)<=((⌈qb (32/η+16)⌉₊:ℕ):ℝ):=(by push_cast;exact he.trans (Nat.le_ceil _));exact kn.mp k1
have : ⌈qb (32/η+16)⌉₊<=h7:=(by rw[hu_ceil_def];omega);exact (hb.trans this).trans h5}
have h1:(2:ℝ)^(2*R+2)<=(x:ℝ):=by
 exact_mod_cast (calc 2^(2*R+2)=2^(R+2)*2^R:=by rw[<-pow_add];congr 1;omega
     _ <=2^(R+2)*i:=ye _ vc
     _ <=x:=o)
calc (2:ℝ)^(R+1)=((2:ℝ)^(2*R+2))^(1/2:ℝ):=by{
rw[<-qq (2:ℝ) (2*R+2),<-z3 (by norm_num),
 ← qq (2:ℝ) (R+1)]
congr 1;push_cast;ring}
 _ <=(x:ℝ)^(1/2:ℝ):=z2 (by positivity) h1 (by norm_num)}
 let s:ℕ->ℕ:=fun r=>x/2^r
 have hi:∀ r ≤ R,i<=s r:=fun r hr=>
  (rq (mx (by norm_num))).mpr
   ((ye i (gc (by norm_num) (by omega:r<=R+2))).trans
       (by rw[wy];exact o))
 have hf:∀ r,2*s (r+1)<=s r/\s r<=2*s (r+1)+1:=fun r=>by
  dsimp[s];rw[pow_succ,<-ut];omega
 have v:∀ r ≤ R,(1/2:ℝ)*q3 (x:ℝ)<=q3 ((s r:ℕ):ℝ):=fun r hr=>by{
have u1:(x:ℝ)/(2:ℝ)^(R+1)<=(s r:ℝ):=by{
have h1:s R<=s r:=Nat.div_le_div_left (gc (by norm_num) hr) (mx (by norm_num))
have h2:x<(s R+1)*2^R:=by{
dsimp[s];have wt:=dp x (2^R);have a4:=Nat.mod_lt x (mx (by norm_num):0<2^R)
have k2:2^R*(x/2^R)=(x/2^R)*2^R:=wy _ _;linarith}
have h3:1<=s R:=by have:=hi R zo;omega
have v3:x<=s r*(2*2^R):=by{
calc x<=(s R+1)*2^R:=h2.le
 _ <=(2*s R)*2^R:=yw _ (by omega)
 _ <=(2*s r)*2^R:=yw _ (by omega)
 _ = s r*(2*2^R):=by ring}
rw[vy (by positivity),show (2:ℝ)^(R+1)=2*(2:ℝ)^R by rw[pow_succ']]
exact_mod_cast v3}
have a0:=we (by positivity) u1
rw[l5 hu.ne' (by positivity)] at a0
have v1:=we (by positivity) hn;rw[xd hu] at v1
linarith}
 have u2:=qns x h R
 have j1:|∑ p∈(q9 1 (s R)).filter vm,(moebius (p+h):ℝ)|<=(l/4)*(x:ℝ)/(2*q3 (x:ℝ)):=by{
have j2:=hi R zo
have ja:(s R:ℝ)<=(x:ℝ)/(2:ℝ)^R:=by
 dsimp[s];rw[wd (by positivity)];exact_mod_cast fq x (2^R)
calc |∑ p∈(q9 1 (s R)).filter vm,(moebius (p+h):ℝ)|
     <= ∑ p∈(q9 1 (s R)).filter vm,|(moebius (p+h):ℝ)|:=zv _ _
 _ <=∑ _p∈(q9 1 (s R)).filter vm,(1:ℝ):=
      qc fun p _=>by exact_mod_cast yh (n:=p+h)
 _ = (((q9 1 (s R)).filter vm).card:ℝ):=by simp
 _ <=4*(s R:ℝ)/q3 ((s R:ℕ):ℝ):=(hp (s R) (hd.trans j2)).2
 _ <=4*((x:ℝ)/(2:ℝ)^R)/((1/2:ℝ)*q3 (x:ℝ)):=
      div_le_div₀ (by positivity) (q5 ja (by norm_num)) (by positivity) (v R zo)
 _ = (16/(2:ℝ)^R)*((x:ℝ)/(2*q3 (x:ℝ))):=by ring
 _ <=(l/4)*((x:ℝ)/(2*q3 (x:ℝ))):=by{
refine q7 ?_ (by positivity)
rw[vy (by positivity)]
have:=q5 hy (by linarith:0<=l/4)
have h1:(l/4)*(64/l)=16:=(by field_simp [ha.ne'];ring);linarith}
 _ = (l/4)*(x:ℝ)/(2*q3 (x:ℝ)):=by ring}
 have hj:∀ r∈qi R,
   |∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (p+h):ℝ)|<=(l/(4*(R:ℝ)))*(x:ℝ)/(2*q3 (x:ℝ)):=by
  intro r hr;have bi:r< R:=vv.mp hr;let u:=s (r+1);have h6:i<=u:=hi (r+1) (by omega)
  have va:64<=u:=z.trans h6;have vu:(0:ℝ)<(u:ℝ):=by exact_mod_cast (show 0< u by omega)
  have hz:32/η+16<=q3 (u:ℝ):=by{
have k0:⌈qb (32/η+16)⌉₊<=u:=by
    have h0:⌈qb (32/η+16)⌉₊<=h7:=(by rw[hu_ceil_def];omega);exact (h0.trans h5).trans h6
have h1:qb (32/η+16)<=(u:ℝ):=
    (Nat.le_ceil _).trans (by exact_mod_cast k0)
calc 32/η+16=q3 (qb (32/η+16)):=(cm _).symm
    _ <=q3 (u:ℝ):=we (z1 _) h1}
  have uf:0< q3 (u:ℝ):=by linarith [show 0<32/η by positivity]
  have hlu_ge64:64<=q3 (u:ℝ):=by
   have hη_le:η<=1/2:=by
    dsimp[η];rw[vy (by positivity)];have hl1:l<=1:=fx ε 1;have hR1:(1:ℝ)<=(R:ℝ):=by exact_mod_cast vt
    nlinarith only [hl1,hR1,ha]
   have h64:64<=32/η:=by rw[wd vi];nlinarith only [hη_le,vi]
   linarith only [hz,h64]
  have hl:(h:ℝ)<=qb (2*(q3 (u:ℝ))^((1:ℝ)/3)):=by
   have hlogx:q3 (x:ℝ)<=2*q3 (u:ℝ):=by linarith only [v (r+1) (by omega)]
   have hpow1:(q3 (x:ℝ))^((1:ℝ)/3)<=(2*q3 (u:ℝ))^((1:ℝ)/3):=z2 ho.le hlogx (by norm_num)
   have h2c:(2:ℝ)^((1:ℝ)/3)<=2:=by
    calc (2:ℝ)^((1:ℝ)/3)<=(2:ℝ)^(1:ℝ):=qg (by norm_num) (by norm_num)
     _ = 2:=za 2
   have hpow2:(2*q3 (u:ℝ))^((1:ℝ)/3)<=2*(q3 (u:ℝ))^((1:ℝ)/3):=by
    rw[Real.mul_rpow (by norm_num) uf.le];exact q7 h2c (vg uf.le _)
   exact hhi.trans (w9.mpr (hpow1.trans hpow2))
  have hg:h<=Ch*u:=by
   have h2cub:2*(q3 (u:ℝ))^((1:ℝ)/3)<=q3 (u:ℝ):=by
    have h8:(8:ℝ)<=(q3 (u:ℝ))^((2:ℝ)/3)*((q3 (u:ℝ))^((2:ℝ)/3)*(q3 (u:ℝ))^((2:ℝ)/3)):=by
     have h1:(q3 (u:ℝ))^((2:ℝ)/3)*(q3 (u:ℝ))^((2:ℝ)/3)*(q3 (u:ℝ))^((2:ℝ)/3)=(q3 (u:ℝ))^(2:ℝ):=by
      rw[<-vh uf,<-vh uf];congr 1;norm_num
     rw[<-w8,h1,k8];nlinarith only [hlu_ge64]
    have h2:(2:ℝ)<=(q3 (u:ℝ))^((2:ℝ)/3):=by
     by_contra hlt;push_neg at hlt;have hnn:0<=(q3 (u:ℝ))^((2:ℝ)/3):=vg uf.le _
     nlinarith only [hlt,h8,hnn]
    have hmul:=q7 h2 (vg uf.le ((1:ℝ)/3))
    rw[<-vh uf,show (2:ℝ)/3+(1:ℝ)/3=1 by norm_num,za] at hmul;exact hmul
   have hreal:(h:ℝ)<=(u:ℝ):=by
    calc (h:ℝ)<=qb (2*(q3 (u:ℝ))^((1:ℝ)/3)):=hl
     _ <=qb (q3 (u:ℝ)):=w9.mpr h2cub
     _ = (u:ℝ):=cl vu
   have hnat:h<=u:=by exact_mod_cast hreal
   dsimp[Ch];omega
  have h9:u<=2*u:=by omega
  have wv:1<=h:=hlo
  have uv:=qlk vi va (fp x (2^(r+1)))
   (hf r).1 (hf r).2 hz (v (r+1) (by omega)) ho
   (w1 u h (u3.trans h6) wv hl hg)
   (hp (2*u) ((hd.trans h6).trans h9)).2
   (h8 u (ht.trans h6))
   (h8 (2*u) ((ht.trans h6).trans h9))
  exact uv.trans_eq (by dsimp[η];ring)
 rw[u2]
 have hq:|∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (p+h):ℝ)|<=(l/4)*(x:ℝ)/(2*q3 (x:ℝ)):=by{
calc _ <=∑ r∈qi R,|∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (p+h):ℝ)|:=zv _ _
 _ <=∑ _r∈qi R,((l/(4*(R:ℝ)))*(x:ℝ)/(2*q3 (x:ℝ))):=qc hj
 _ = (l/4)*(x:ℝ)/(2*q3 (x:ℝ)):=by{
rw[qz,ky,w4];have w2:(R:ℝ)≠0:=(by positivity);field_simp [w2]}}
 calc |∑ p∈(q9 1 (s R)).filter vm,(moebius (p+h):ℝ)+∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (p+h):ℝ)|
   <= (l/2)*((x:ℝ)/(2*q3 (x:ℝ))):=
       ((lf _ _).trans (zb j1 hq)).trans_eq (by ring)
  _ <=l*(((q9 1 x).filter vm).card:ℝ):=by{
have h1:=q5 j0 (by linarith only [ha]:0<=l/2)
exact h1.trans (q7 (by linarith only [ha]) (qf _))}
  _ <=ε*(((q9 1 x).filter vm).card:ℝ):=q7 hv (qf _)
end
end GoldbachMod8Subexp

end SubexpMod8

theorem Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift :
    by
      classical
      exact ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ, 1 ≤ h → Even h → (h : ℝ) ≤ Real.exp (Real.log x ^ ((1 : ℝ) / 3)) →
        |∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (ArithmeticFunction.moebius (p + h) : ℝ)| ≤ ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) := by
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := GoldbachMod8Subexp.mod8_main_theorem_subexp hε
  exact ⟨x₀, fun x hx h hh _ hsub => hx₀ x hx h hh hsub⟩
