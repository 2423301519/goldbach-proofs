import Mathlib

namespace ErdosP460

open Finset BigOperators
open scoped Classical

/-! ### Section 1: Greedy Coprime-Difference Sequence -/

def greedyPrefix (n : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 =>
      let S := greedyPrefix n k
      if ∀ b ∈ S, Nat.Coprime (n - k) (n - b) then insert k S else S

lemma greedyPrefix_subset_range (n k : ℕ) : greedyPrefix n k ⊆ Finset.range k := by
  induction k with
  | zero => simp [greedyPrefix]
  | succ k ih =>
    intro x hx
    simp only [greedyPrefix] at hx
    split_ifs at hx
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr (Nat.lt_succ_self x)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (ih hx')))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (ih hx)))

lemma greedyPrefix_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) :
    greedyPrefix n j ⊆ greedyPrefix n k := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro x hx
    have hx' := ih hx
    simp only [greedyPrefix]
    split_ifs
    · exact Finset.mem_insert_of_mem hx'
    · exact hx'

lemma mem_greedyPrefix_iff_of_lt (n k a : ℕ) (ha : a < k) :
    a ∈ greedyPrefix n k ↔ a ∈ greedyPrefix n (a + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : a = k
    · subst h; rfl
    · have ha' : a < k := by omega
      constructor
      · intro hmem
        simp only [greedyPrefix] at hmem
        split_ifs at hmem
        · rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact absurd rfl h
          · exact (ih ha').mp hmem'
        · exact (ih ha').mp hmem
      · intro hmem
        exact greedyPrefix_mono n (Nat.succ_le_of_lt ha) hmem

def greedySet (n : ℕ) : Finset ℕ := greedyPrefix n n

lemma greedySet_spec (n : ℕ) :
    greedySet n ⊆ Finset.range n ∧
      ∀ a < n, a ∈ greedySet n ↔ ∀ b ∈ greedySet n, b < a → Nat.Coprime (n - a) (n - b) := by
  refine ⟨greedyPrefix_subset_range n n, fun a ha => ?_⟩
  rw [greedySet, mem_greedyPrefix_iff_of_lt n n a ha]
  simp only [greedyPrefix]
  have hsub : ∀ b, (b ∈ greedyPrefix n a) ↔ (b ∈ greedyPrefix n n ∧ b < a) := by
    intro b
    constructor
    · intro hb
      have hlt : b < a := Finset.mem_range.mp (greedyPrefix_subset_range n a hb)
      exact ⟨greedyPrefix_mono n (Nat.le_of_lt ha) hb, hlt⟩
    · rintro ⟨hb, hlt⟩
      have hb' := (mem_greedyPrefix_iff_of_lt n n b (lt_trans hlt ha)).mp hb
      exact greedyPrefix_mono n (Nat.succ_le_of_lt hlt) hb'
  split_ifs with hcond
  · constructor
    · intro _ b hb hba
      exact hcond b ((hsub b).mpr ⟨hb, hba⟩)
    · intro _
      exact Finset.mem_insert_self a _
  · constructor
    · intro hmem
      have hlt := Finset.mem_range.mp (greedyPrefix_subset_range n a hmem)
      exact absurd hlt (Nat.lt_irrefl a)
    · intro hforall
      exfalso
      apply hcond
      intro b hb
      rcases (hsub b).mp hb with ⟨hb', hba⟩
      exact hforall b hb' hba

lemma greedySet_coprime {n a b : ℕ} (ha : a ∈ greedySet n) (hb : b ∈ greedySet n) (hne : a ≠ b) :
    Nat.Coprime (n - a) (n - b) := by
  have hspec := greedySet_spec n
  have ha_lt : a < n := Finset.mem_range.mp (hspec.1 ha)
  have hb_lt : b < n := Finset.mem_range.mp (hspec.1 hb)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ((hspec.2 b hb_lt).mp hb a ha hlt).symm
  · exact (hspec.2 a ha_lt).mp ha b hb hgt

/-! ### Section 2: Elementary Harmonic, Chebyshev, and Series Bounds -/

lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hps (le_trans hfa hfga)

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hun : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
      linarith
    linarith

lemma harmonic_le_log2 (m : ℕ) (_hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (r : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by
  have hsub : Finset.Icc (1 : ℕ) m ⊆
      (Finset.range (Nat.log 2 m + 1)).biUnion (fun j => Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 r, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right hr.2)
    · rw [Finset.mem_Ico]
      exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) r⟩
  calc ∑ r ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (r : ℝ)
      ≤ ∑ r ∈ (Finset.range (Nat.log 2 m + 1)).biUnion
          (fun j => Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)), (1 : ℝ) / (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          ∑ r ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), (1 : ℝ) / (r : ℝ) :=
        sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 m + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        calc ∑ r ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), (1 : ℝ) / (r : ℝ)
            ≤ ∑ _r ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro r hr
              rw [Finset.mem_Ico] at hr
              exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hr.1)
          _ = ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)).card : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := by
              rw [Nat.card_Ico, show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by rw [pow_succ]; omega]
              have hpos : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hpos]
    _ = (Nat.log 2 m : ℝ) + 1 := by
        simp [Finset.sum_const, nsmul_eq_mul]

lemma harmonic_ge_half_exp (e : ℕ) :
    (1 : ℝ) + (e : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ e), (1 : ℝ) / (n : ℝ) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ e)) (Finset.Ioc (2 ^ e : ℕ) (2 ^ (e + 1) : ℕ)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1
      rw [Finset.mem_Ioc] at hx2
      omega
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (e + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ e) ∪ Finset.Ioc (2 ^ e : ℕ) (2 ^ (e + 1) : ℕ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have : 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e)
      omega
    rw [hunion, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Ioc (2 ^ e : ℕ) (2 ^ (e + 1) : ℕ), (1 : ℝ) / (n : ℝ) := by
      calc (1 : ℝ) / 2
          = ((Finset.Ioc (2 ^ e : ℕ) (2 ^ (e + 1) : ℕ)).card : ℝ) *
              ((1 : ℝ) / ((2 ^ (e + 1) : ℕ) : ℝ)) := by
            rw [Nat.card_Ioc, show 2 ^ (e + 1) - 2 ^ e = 2 ^ e by rw [pow_succ]; omega]
            push_cast
            rw [pow_succ]
            have hpos : (2 : ℝ) ^ e ≠ 0 := by positivity
            field_simp [hpos]
        _ = ∑ _n ∈ Finset.Ioc (2 ^ e : ℕ) (2 ^ (e + 1) : ℕ), (1 : ℝ) / ((2 ^ (e + 1) : ℕ) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ioc (2 ^ e : ℕ) (2 ^ (e + 1) : ℕ), (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Finset.mem_Ioc] at hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
              exact_mod_cast (by omega : 0 < n)
            exact one_div_le_one_div_of_le hn_pos (Nat.cast_le.mpr hn.2)
    push_cast
    linarith

lemma prime_dvd_centralBinom {m p : ℕ} (hp : p.Prime) (hlo : m < p) (hhi : p ≤ 2 * m) :
    p ∣ Nat.choose (2 * m) m := by
  have h1 : p ∣ (2 * m).factorial := hp.dvd_factorial.mpr hhi
  have h2 : ¬ p ∣ m.factorial := by
    rw [hp.dvd_factorial]; omega
  have h3 : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at this
    linarith
  rw [← h3] at h1
  rcases hp.dvd_mul.mp h1 with h | h
  · exact h
  · exfalso
    rcases hp.dvd_mul.mp h with h' | h' <;> exact h2 h'

lemma dyadic_prime_card (r : ℕ) (hr : 1 ≤ r) :
    (((Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime).card : ℝ) ≤
      (2 ^ (r + 1) : ℝ) / (r : ℝ) := by
  set m := 2 ^ r
  set P := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hPeq : (Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime = P := by
    simp only [P, m, pow_succ, mul_comm]
  rw [hPeq]
  have hdvd : ∏ p ∈ P, p ∣ Nat.choose (2 * m) m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr⟩
      rw [Finset.mem_Ioc] at hIoc
      exact prime_dvd_centralBinom hpr hIoc.1 hIoc.2
  have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hle1 : ∏ p ∈ P, p ≤ Nat.choose (2 * m) m := Nat.le_of_dvd hpos hdvd
  have hle2 : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
    have hsum := Nat.sum_range_choose (2 * m)
    have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    calc Nat.choose (2 * m) m
        ≤ ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ (2 * m) := hsum
  have hle3 : m ^ P.card ≤ ∏ p ∈ P, p := by
    calc m ^ P.card = ∏ _p ∈ P, m := by simp
      _ ≤ ∏ p ∈ P, p := by
          apply Finset.prod_le_prod
          intro p hp
          exact le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hpow : 2 ^ (r * P.card) ≤ 2 ^ (2 * m) := by
    rw [pow_mul]
    exact le_trans hle3 (le_trans hle1 hle2)
  have hexp : r * P.card ≤ 2 * m := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hreal : (r : ℝ) * (P.card : ℝ) ≤ (2 ^ (r + 1) : ℝ) := by
    have : (r * P.card : ℕ) ≤ 2 ^ (r + 1) := by
      simpa [m, pow_succ, mul_comm] using hexp
    exact_mod_cast this
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  exact (le_div_iff₀ hrpos).mpr (by linarith)

lemma dyadic_prime_recip_sum (r : ℕ) (hr : 1 ≤ r) :
    ∑ p ∈ (Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 / (r : ℝ) := by
  set P := (Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ P, (1 : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hlt : 2 ^ r < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (le_of_lt hlt))
    _ = (P.card : ℝ) * ((1 : ℝ) / ((2 ^ r : ℕ) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ (r + 1) : ℝ) / (r : ℝ)) * ((1 : ℝ) / ((2 ^ r : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (dyadic_prime_card r hr) (by positivity)
    _ = 2 / (r : ℝ) := by
        push_cast
        rw [pow_succ]
        have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
        have hrne : (r : ℝ) ≠ 0 := by positivity
        field_simp [hpos, hrne]

lemma prime_recip_sum_le (Y : ℕ) (hY : 2 ≤ Y) :
    ∑ p ∈ (Finset.Iic Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * (Nat.log 2 (Nat.log 2 Y) : ℝ) + 3 := by
  have hlogY : 1 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by norm_num) (by simpa using hY)
  have hsub : (Finset.Iic Y).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc (1 : ℕ) (Nat.log 2 Y)).biUnion
        (fun r => (Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIic, hpr⟩
    rw [Finset.mem_Iic] at hIic
    by_cases hp2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl hp2)
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      refine ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨Nat.le_log_of_pow_le (by norm_num) (by omega), ?_⟩
        exact Nat.log_mono_right (by omega)
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hpr⟩
        · have h1 := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
          omega
        · have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
          omega
  calc ∑ p ∈ (Finset.Iic Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ insert 2 ((Finset.Icc (1 : ℕ) (Nat.log 2 Y)).biUnion
          (fun r => (Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime)), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1 : ℝ) / 2 + ∑ p ∈ (Finset.Icc (1 : ℕ) (Nat.log 2 Y)).biUnion
          (fun r => (Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) := by
        by_cases h2 : 2 ∈ (Finset.Icc (1 : ℕ) (Nat.log 2 Y)).biUnion
            (fun r => (Finset.Ioc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime)
        · rw [Finset.insert_eq_of_mem h2]; linarith
        · rw [Finset.sum_insert h2]; norm_num
    _ ≤ (1 : ℝ) / 2 + ∑ r ∈ Finset.Icc (1 : ℕ) (Nat.log 2 Y),
          ∑ p ∈ (Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        gcongr
        exact sum_biUnion_le_of_nonneg _ _ (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun _ => by positivity)
    _ ≤ (1 : ℝ) / 2 + ∑ r ∈ Finset.Icc (1 : ℕ) (Nat.log 2 Y), (2 : ℝ) / (r : ℝ) := by
        gcongr with r hr
        exact dyadic_prime_recip_sum r (Finset.mem_Icc.mp hr).1
    _ = (1 : ℝ) / 2 + 2 * ∑ r ∈ Finset.Icc (1 : ℕ) (Nat.log 2 Y), (1 : ℝ) / (r : ℝ) := by
        rw [Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ (1 : ℝ) / 2 + 2 * ((Nat.log 2 (Nat.log 2 Y) : ℝ) + 1) := by
        gcongr
        exact harmonic_le_log2 (Nat.log 2 Y) hlogY
    _ ≤ 2 * (Nat.log 2 (Nat.log 2 Y) : ℝ) + 3 := by linarith

lemma euler_prod_aux (z : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ (Finset.Icc (1 : ℕ) z).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ P), (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ P, ∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc (1 : ℕ) z).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIcc, hfac⟩
      rw [Finset.mem_singleton]
      by_contra hne
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hmin := Nat.minFac_prime (by omega : n ≠ 1)
      exact absurd (hfac n.minFac hmin (Nat.minFac_dvd n)) (Finset.notMem_empty _)
    calc ∑ n ∈ (Finset.Icc (1 : ℕ) z).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ (∅ : Finset ℕ)),
            (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p P' hpP' ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpP']
    set S := (Finset.Icc (1 : ℕ) z).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ insert p P')
    set S' := (Finset.Icc (1 : ℕ) z).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ P')
    have hstep : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
        (∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j) * (∑ m ∈ S', (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
      have hf_mem : ∀ n ∈ S, f n ∈ (Finset.range (z + 1)) ×ˢ S' := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hIcc, hfac⟩
        rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnz⟩
        set j := n.factorization p
        have hpdvd : p ^ j ∣ n := Nat.ordProj_dvd n p
        set m := n / p ^ j
        have hmul : m * p ^ j = n := Nat.div_mul_cancel hpdvd
        have hj_le : j ≤ z := by
          have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
          have hpj_le : p ^ j ≤ n := Nat.le_of_dvd (by omega) hpdvd
          have hj2 : j < 2 ^ j := Nat.lt_two_pow_self
          omega
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · rw [h0, zero_mul] at hmul; omega
          · exact hpos
        have hm_le : m ≤ z := by
          have : 1 ≤ p ^ j := Nat.one_le_pow j p (by have := hp.two_le; omega)
          have : m ≤ m * p ^ j := Nat.le_mul_of_pos_right m (by omega)
          omega
        have hm_fac : ∀ q, q.Prime → q ∣ m → q ∈ P' := by
          intro q hq hqm
          have hqn : q ∣ n := dvd_trans hqm ⟨p ^ j, hmul.symm⟩
          have hqins := hfac q hq hqn
          rcases Finset.mem_insert.mp hqins with rfl | hqP'
          · exfalso
            have hpm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq (by omega)
            exact hpm hqm
          · exact hqP'
        rw [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hj_le, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_fac⟩⟩
      have hf_inj : Set.InjOn f (S : Set ℕ) := by
        intro n1 _ n2 _ heq
        have h1 := Nat.div_mul_cancel (Nat.ordProj_dvd n1 p)
        have h2 := Nat.div_mul_cancel (Nat.ordProj_dvd n2 p)
        have heq1 : n1.factorization p = n2.factorization p := congrArg Prod.fst heq
        have heq2 : n1 / p ^ (n1.factorization p) = n2 / p ^ (n2.factorization p) := congrArg Prod.snd heq
        rw [← h1, ← h2, heq2, heq1]
      calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ S, ((1 : ℝ) / (p : ℝ)) ^ (f n).1 * ((1 : ℝ) / ((f n).2 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro n hn
            have hmul : (f n).2 * p ^ (f n).1 = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
            have hn_pos : (n : ℝ) ≠ 0 := by
              have : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
              positivity
            have hp_pos : (p : ℝ) ≠ 0 := by have := hp.two_le; positivity
            have hmulR : ((f n).2 : ℝ) * (p : ℝ) ^ (f n).1 = (n : ℝ) := by exact_mod_cast hmul
            rw [← hmulR, one_div_pow]
            have hm_pos : ((f n).2 : ℝ) ≠ 0 := by
              intro h0; rw [h0, zero_mul] at hmulR; exact hn_pos hmulR.symm
            field_simp [hp_pos, hm_pos]
        _ = ∑ x ∈ S.image f, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
            rw [Finset.sum_image (fun a ha b hb h => hf_inj ha hb h)]
        _ ≤ ∑ x ∈ (Finset.range (z + 1)) ×ˢ S', ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
              exact hf_mem n hn
            · intro _ _ _; positivity
    exact le_trans hstep (mul_le_mul_of_nonneg_left (ih hP') (Finset.sum_nonneg (fun _ _ => by positivity)))

lemma euler_prod_lower (z : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) z, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ (Finset.Iic z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  set P := (Finset.Iic z).filter Nat.Prime
  have hfilter : (Finset.Icc (1 : ℕ) z).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ P) = Finset.Icc 1 z := by
    apply Finset.filter_true_of_mem
    intro n hn q hq hqn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnz⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_trans (Nat.le_of_dvd (by omega) hqn) hnz), hq⟩
  have h1 := euler_prod_aux z P (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hfilter] at h1
  calc ∑ n ∈ Finset.Icc (1 : ℕ) z, (1 : ℝ) / (n : ℝ)
      ≤ ∏ p ∈ P, ∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j := h1
    _ ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
        apply real_prod_le_prod
        · intro p _; exact Finset.sum_nonneg (fun _ _ => by positivity)
        · intro p hp
          have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
          have hlt : (1 : ℝ) / (p : ℝ) < 1 := by
            rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p)
          rw [geom_sum_eq (ne_of_lt hlt)]
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
          rw [div_eq_mul_inv, show (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) by ring, inv_neg]
          have hpow_nn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
          have hinv_pos : 0 < (1 - (1 : ℝ) / (p : ℝ))⁻¹ := inv_pos.mpr hpos
          nlinarith

lemma prod_one_sub_inv_prime_le (e : ℕ) (he : 1 ≤ e) :
    ∏ p ∈ (Finset.Iic (2 ^ e)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) ≤ 2 / (e : ℝ) := by
  have h1 := harmonic_ge_half_exp e
  have h2 := euler_prod_lower (2 ^ e)
  have hprod_pos : 0 < ∏ p ∈ (Finset.Iic (2 ^ e)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hlt : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p)
    linarith
  have h3 : (e : ℝ) / 2 ≤ (∏ p ∈ (Finset.Iic (2 ^ e)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    linarith
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have h4 : (e : ℝ) / 2 * (∏ p ∈ (Finset.Iic (2 ^ e)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) ≤ 1 := by
    calc (e : ℝ) / 2 * (∏ p ∈ (Finset.Iic (2 ^ e)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)))
        ≤ (∏ p ∈ (Finset.Iic (2 ^ e)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ *
            (∏ p ∈ (Finset.Iic (2 ^ e)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt hprod_pos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hprod_pos)
  rw [le_div_iff₀ he_pos]
  linarith

lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hy0 : 0 ≤ 2 * x := by linarith
  have hy1 : 2 * x ≤ 1 := by linarith
  have hexp : 1 + 2 * x + (2 * x) ^ 2 / 2 ≤ Real.exp (2 * x) := by
    have h := Real.sum_le_exp_of_nonneg hy0 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h1 : 1 ≤ (1 - x) * (1 + 2 * x + (2 * x) ^ 2 / 2) := by nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp (by linarith))
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)

lemma finset_sum_inv_k_sq_le (U : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) U, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) by
    rcases Nat.eq_zero_or_pos U with rfl | hpos
    · simp
    · have := h U hpos
      have : (0 : ℝ) ≤ 1 / (U : ℝ) := by positivity
      linarith
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp; norm_num
    · have hunion : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc (1 : ℕ) m := by simp
      rw [hunion, Finset.sum_insert hnotmem]
      have hih := ih hmpos
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hdiff : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        rw [div_sub_div _ _ (ne_of_gt hm_pos) (ne_of_gt hm1_pos)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

lemma finset_sum_lin_div_two_pow_le (U : ℕ) :
    ∑ u ∈ Finset.range U, ((u : ℝ) + 1) / (2 : ℝ) ^ u ≤ 4 := by
  suffices h : ∀ m : ℕ,
      ∑ u ∈ Finset.range m, ((u : ℝ) + 1) / (2 : ℝ) ^ u = 4 - ((m : ℝ) + 2) / (2 : ℝ) ^ m * 2 by
    rw [h U]
    have : 0 ≤ ((U : ℝ) + 2) / (2 : ℝ) ^ U * 2 := by positivity
    linarith
  intro m
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpos]
    ring

/-! ### Section 3: Brun's Pure Sieve over Finite Sets of Primes -/

def setProd (T : Finset ℕ) : ℕ := ∏ r ∈ T, r

lemma setProd_pos {T : Finset ℕ} (hT : ∀ r ∈ T, 1 ≤ r) : 1 ≤ setProd T := by
  unfold setProd
  exact Finset.one_le_prod hT

lemma setProd_dvd_iff {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) {x : ℕ} :
    setProd T ∣ x ↔ ∀ r ∈ T, r ∣ x := by
  constructor
  · intro h r hr
    exact dvd_trans (Finset.dvd_prod_of_mem _ hr) h
  · intro h
    exact Finset.prod_primes_dvd _ (fun r hr => (hT r hr).prime) h

lemma alt_binom_sum (r m : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) =
      (-1 : ℝ) ^ m * ((r - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : r.choose (m + 1) = (r - 1).choose m + (r - 1).choose (m + 1) := by
      cases r with
      | zero => omega
      | succ r' => exact Nat.choose_succ_succ r' m
    rw [hpascal]
    push_cast
    rw [pow_succ]
    ring

lemma brun_sum_eq_binom (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) (m x : ℕ) :
    ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m),
        (-1 : ℝ) ^ T.card * (if setProd T ∣ x then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * ((P.filter (fun r => r ∣ x)).card.choose j : ℝ) := by
  set Q := P.filter (fun r => r ∣ x)
  have h1 : ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m),
        (-1 : ℝ) ^ T.card * (if setProd T ∣ x then (1 : ℝ) else 0) =
      ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ m), (-1 : ℝ) ^ T.card := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have heq : (P.powerset.filter (fun T => T.card ≤ m)).filter (fun T => setProd T ∣ x) =
        Q.powerset.filter (fun T => T.card ≤ m) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hTP, hcard⟩, hdvd⟩
        refine ⟨fun r hr => Finset.mem_filter.mpr ⟨hTP hr, ?_⟩, hcard⟩
        exact (setProd_dvd_iff (fun r' hr' => hP r' (hTP hr'))).mp hdvd r hr
      · rintro ⟨hTQ, hcard⟩
        have hTP : T ⊆ P := fun r hr => (Finset.mem_filter.mp (hTQ hr)).1
        refine ⟨⟨hTP, hcard⟩, ?_⟩
        exact (setProd_dvd_iff (fun r' hr' => hP r' (hTP hr'))).mpr
          (fun r hr => (Finset.mem_filter.mp (hTQ hr)).2)
    rw [heq]
  rw [h1]
  have h2 : Q.powerset.filter (fun T => T.card ≤ m) =
      (Finset.range (m + 1)).biUnion (fun j => Q.powersetCard j) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTQ, hcard⟩
      exact ⟨T.card, Nat.lt_succ_of_le hcard, hTQ, rfl⟩
    · rintro ⟨j, hj, hTQ, hcard⟩
      exact ⟨hTQ, by omega⟩
  rw [h2, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    calc ∑ T ∈ Q.powersetCard j, (-1 : ℝ) ^ T.card
        = ∑ _T ∈ Q.powersetCard j, (-1 : ℝ) ^ j := by
          apply Finset.sum_congr rfl; intro T hT
          rw [(Finset.mem_powersetCard.mp hT).2]
      _ = ((Q.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (-1 : ℝ) ^ j * (Q.card.choose j : ℝ) := by rw [Finset.card_powersetCard]; ring
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    have hi := (Finset.mem_powersetCard.mp hTi).2
    have hj := (Finset.mem_powersetCard.mp hTj).2
    exact hij (hi.symm.trans hj)

lemma brun_indicator_upper (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) (s x : ℕ) :
    (if ∀ r ∈ P, ¬ r ∣ x then (1 : ℝ) else 0) ≤
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * s),
        (-1 : ℝ) ^ T.card * (if setProd T ∣ x then (1 : ℝ) else 0) := by
  rw [brun_sum_eq_binom P hP (2 * s) x]
  set Q := P.filter (fun r => r ∣ x)
  split_ifs with hall
  · have hQ : Q.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hall
    rw [hQ, Finset.sum_range_succ']
    simp [Nat.choose_zero_succ]
  · have hQ : 1 ≤ Q.card := by
      rw [not_forall] at hall
      rcases hall with ⟨r, hr⟩
      rw [not_imp, not_not] at hr
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr hr⟩
    rw [alt_binom_sum Q.card (2 * s) hQ]
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    positivity

lemma brun_indicator_lower (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) (s x : ℕ) :
    ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * s + 1),
        (-1 : ℝ) ^ T.card * (if setProd T ∣ x then (1 : ℝ) else 0) ≤
      (if ∀ r ∈ P, ¬ r ∣ x then (1 : ℝ) else 0) := by
  rw [brun_sum_eq_binom P hP (2 * s + 1) x]
  set Q := P.filter (fun r => r ∣ x)
  split_ifs with hall
  · have hQ : Q.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hall
    rw [hQ, Finset.sum_range_succ']
    simp [Nat.choose_zero_succ]
  · have hQ : 1 ≤ Q.card := by
      rw [not_forall] at hall
      rcases hall with ⟨r, hr⟩
      rw [not_imp, not_not] at hr
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr hr⟩
    rw [alt_binom_sum Q.card (2 * s + 1) hQ]
    rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    have : (0 : ℝ) ≤ ((Q.card - 1).choose (2 * s + 1) : ℝ) := by positivity
    linarith

lemma prod_one_sub_eq_powerset_sum (P : Finset ℕ) :
    ∏ r ∈ P, (1 - (1 : ℝ) / (r : ℝ)) =
      ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / (setProd T : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp [setProd]
  | @insert p P' hpP' ih =>
    rw [Finset.prod_insert hpP', ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro T hT
        have hpT : p ∉ T := fun h => hpP' (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hpT]
        simp only [setProd, Finset.prod_insert hpT]
        push_cast
        rw [pow_succ]
        ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have hp₁ : p ∉ T₁ := fun h => hpP' (Finset.mem_powerset.mp hT₁ h)
        have hp₂ : p ∉ T₂ := fun h => hpP' (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun S => S.erase p) heq
        simpa [Finset.erase_insert hp₁, Finset.erase_insert hp₂] using this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact hpP' (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self p T'))

lemma powersetCard_recip_sum_le (P : Finset ℕ) (_hP : ∀ r ∈ P, 1 ≤ r) (j : ℕ) :
    (j.factorial : ℝ) * ∑ T ∈ P.powersetCard j, (1 : ℝ) / (setProd T : ℝ) ≤
      (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) ^ j := by
  induction j with
  | zero => simp [setProd]
  | succ j ih =>
    have hstep : ((j + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (j + 1), (1 : ℝ) / (setProd S : ℝ) ≤
        (∑ T ∈ P.powersetCard j, (1 : ℝ) / (setProd T : ℝ)) * (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) := by
      have h1 : ((j + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (j + 1), (1 : ℝ) / (setProd S : ℝ) =
          ∑ S ∈ P.powersetCard (j + 1), ∑ r ∈ S, (1 : ℝ) / (setProd S : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
      rw [h1]
      have h2 : ∑ S ∈ P.powersetCard (j + 1), ∑ r ∈ S, (1 : ℝ) / (setProd S : ℝ) =
          ∑ T ∈ P.powersetCard j, ∑ r ∈ P \ T, (1 : ℝ) / ((setProd T : ℝ) * (r : ℝ)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_sigma.mp hx with ⟨hS, hrS⟩
          rcases Finset.mem_powersetCard.mp hS with ⟨hSP, hScard⟩
          rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
          refine ⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hSP, ?_⟩, hSP hrS, Finset.notMem_erase _ _⟩
          rw [Finset.card_erase_of_mem hrS, hScard]; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases Finset.mem_sigma.mp hx₁ with ⟨_, hr1⟩
          rcases Finset.mem_sigma.mp hx₂ with ⟨_, hr2⟩
          have hfst : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := congrArg Sigma.fst heq
          have hsnd : x₁.2 = x₂.2 := by simpa using congrArg Sigma.snd heq
          have hS : x₁.1 = x₂.1 := by
            rw [← Finset.insert_erase hr1, ← Finset.insert_erase hr2, hfst, hsnd]
          exact Sigma.ext hS (heq_of_eq hsnd)
        · intro y hy
          rcases Finset.mem_sigma.mp hy with ⟨hT, hrPT⟩
          rcases Finset.mem_powersetCard.mp hT with ⟨hTP, hTcard⟩
          rcases Finset.mem_sdiff.mp hrPT with ⟨hrP, hrT⟩
          refine ⟨⟨insert y.2 y.1, y.2⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset hrP hTP, ?_⟩, Finset.mem_insert_self _ _⟩
            rw [Finset.card_insert_of_notMem hrT, hTcard]
          · simp [Finset.erase_insert hrT]
        · intro x hx
          rcases Finset.mem_sigma.mp hx with ⟨_, hrS⟩
          dsimp only
          unfold setProd
          rw [← Finset.mul_prod_erase x.1 (fun r => r) hrS]
          push_cast
          ring
      rw [h2, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro T _
      rw [Finset.mul_sum]
      calc ∑ r ∈ P \ T, (1 : ℝ) / ((setProd T : ℝ) * (r : ℝ))
          = ∑ r ∈ P \ T, (1 : ℝ) / (setProd T : ℝ) * ((1 : ℝ) / (r : ℝ)) := by
            apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ ∑ r ∈ P, (1 : ℝ) / (setProd T : ℝ) * ((1 : ℝ) / (r : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    calc ((j : ℝ) + 1) * (j.factorial : ℝ) * ∑ S ∈ P.powersetCard (j + 1), (1 : ℝ) / (setProd S : ℝ)
        = (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (j + 1), (1 : ℝ) / (setProd S : ℝ)) := by
          push_cast; ring
      _ ≤ (j.factorial : ℝ) * ((∑ T ∈ P.powersetCard j, (1 : ℝ) / (setProd T : ℝ)) * (∑ r ∈ P, (1 : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((j.factorial : ℝ) * ∑ T ∈ P.powersetCard j, (1 : ℝ) / (setProd T : ℝ)) * (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) := by
          ring
      _ ≤ (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) ^ j * (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg (fun _ _ => by positivity))

lemma factorial_mul_three_pow_ge (j : ℕ) :
    (j : ℝ) ^ j ≤ (j.factorial : ℝ) * (3 : ℝ) ^ j := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg j) (j + 1)
  have hsingle : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) := by
    calc (j : ℝ) ^ j / (j.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (j + 1), (j : ℝ) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => (j : ℝ) ^ i / (i.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
      _ ≤ Real.exp (j : ℝ) := hsum
  have hexp3 : Real.exp (j : ℝ) ≤ (3 : ℝ) ^ j := by
    have h1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp (j : ℝ) = Real.exp ((j : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ j := Real.exp_nat_mul 1 j
      _ ≤ (3 : ℝ) ^ j := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 j
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hle := (div_le_iff₀ hfac_pos).mp (le_trans hsingle hexp3)
  linarith

lemma powerset_tail_bound (P : Finset ℕ) (hP : ∀ r ∈ P, 1 ≤ r) (m : ℕ)
    (hm : 9 * (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) ≤ (m : ℝ)) :
    ∑ T ∈ P.powerset.filter (fun T => m < T.card), (1 : ℝ) / (setProd T : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp (-2 * ∑ r ∈ P, (1 : ℝ) / (r : ℝ)) := by
  set H := ∑ r ∈ P, (1 : ℝ) / (r : ℝ)
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
  have hsplit : P.powerset.filter (fun T => m < T.card) =
      (Finset.Ioc m P.card).biUnion (fun j => P.powersetCard j) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTP, hcard⟩
      exact ⟨T.card, ⟨hcard, Finset.card_le_card hTP⟩, hTP, rfl⟩
    · rintro ⟨j, ⟨hmj, _⟩, hTP, rfl⟩
      exact ⟨hTP, hmj⟩
  rw [hsplit, Finset.sum_biUnion]
  · calc ∑ j ∈ Finset.Ioc m P.card, ∑ T ∈ P.powersetCard j, (1 : ℝ) / (setProd T : ℝ)
        ≤ ∑ j ∈ Finset.Ioc m P.card, ((1 : ℝ) / 3) ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          have hmj : m < j := (Finset.mem_Ioc.mp hj).1
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
          have h1 : ∑ T ∈ P.powersetCard j, (1 : ℝ) / (setProd T : ℝ) ≤ H ^ j / (j.factorial : ℝ) := by
            rw [le_div_iff₀ hfac_pos, mul_comm]
            exact powersetCard_recip_sum_le P hP j
          have h2 : H ^ j / (j.factorial : ℝ) ≤ (3 * H / (j : ℝ)) ^ j := by
            rw [div_pow, mul_pow]
            rw [div_le_div_iff₀ hfac_pos (by positivity)]
            have h3 := factorial_mul_three_pow_ge j
            have hHj : 0 ≤ H ^ j := pow_nonneg hH0 j
            nlinarith
          have h3 : 3 * H / (j : ℝ) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ hj_pos (by norm_num : (0 : ℝ) < 3)]
            have : (m : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hmj
            linarith
          exact le_trans (le_trans h1 h2) (pow_le_pow_left₀ (by positivity) h3 j)
      _ ≤ (1 / 2 : ℝ) * ((1 : ℝ) / 3) ^ m := by
          by_cases hle : m ≤ P.card
          · have hIoc : Finset.Ioc m P.card = (Finset.range (P.card - m)).image (fun i => m + 1 + i) := by
              ext j
              simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨h1, h2⟩
                exact ⟨j - (m + 1), by omega, by omega⟩
              · rintro ⟨i, hi, rfl⟩
                omega
            rw [hIoc, Finset.sum_image (fun a _ b _ h => by omega)]
            have hpow : ∀ i, ((1 : ℝ) / 3) ^ (m + 1 + i) = ((1 : ℝ) / 3) ^ (m + 1) * ((1 : ℝ) / 3) ^ i :=
              fun i => pow_add _ _ _
            simp_rw [hpow, ← Finset.mul_sum]
            rw [geom_sum_eq (by norm_num : (1 : ℝ) / 3 ≠ 1)]
            have hnn : 0 ≤ ((1 : ℝ) / 3) ^ (P.card - m) := by positivity
            have hpm : 0 ≤ ((1 : ℝ) / 3) ^ m := by positivity
            have hsimp : ((1 : ℝ) / 3) ^ (m + 1) * ((((1 : ℝ) / 3) ^ (P.card - m) - 1) / ((1 : ℝ) / 3 - 1)) =
                (1 / 2 : ℝ) * ((1 : ℝ) / 3) ^ m * (1 - ((1 : ℝ) / 3) ^ (P.card - m)) := by
              rw [pow_succ]; ring
            rw [hsimp]
            nlinarith
          · have hempty : Finset.Ioc m P.card = ∅ := Finset.Ioc_eq_empty (by omega)
            rw [hempty, Finset.sum_empty]
            positivity
      _ ≤ (1 / 2 : ℝ) * Real.exp (-2 * H) := by
          gcongr
          have hexp1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
          have hpow : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
            calc Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul]; simp
              _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp1 m
          calc ((1 : ℝ) / 3) ^ m = ((3 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
            _ ≤ (Real.exp (m : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hpow
            _ = Real.exp (-(m : ℝ)) := (Real.exp_neg _).symm
            _ ≤ Real.exp (-2 * H) := Real.exp_le_exp.mpr (by linarith)
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

lemma powerset_union_recip_sum (P : Finset ℕ) (hP : ∀ r ∈ P, 1 ≤ r) :
    ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) =
      ∏ r ∈ P, (1 + (3 : ℝ) / (r : ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp [setProd]
  | @insert p P' hpP' ih =>
    have hP' : ∀ r ∈ P', 1 ≤ r := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    have hp1 : 1 ≤ p := hP p (Finset.mem_insert_self p P')
    rw [Finset.prod_insert hpP', ← ih hP', Finset.powerset_insert]
    have hdisj : Disjoint P'.powerset (P'.powerset.image (insert p)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨_, _, rfl⟩
      exact hpP' (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self p _))
    have hinj : ∀ T₁ ∈ P'.powerset, ∀ T₂ ∈ P'.powerset, insert p T₁ = insert p T₂ → T₁ = T₂ := by
      intro T₁ hT₁ T₂ hT₂ heq
      have hp1' : p ∉ T₁ := fun h => hpP' (Finset.mem_powerset.mp hT₁ h)
      have hp2' : p ∉ T₂ := fun h => hpP' (Finset.mem_powerset.mp hT₂ h)
      have := congrArg (fun S => S.erase p) heq
      simpa [Finset.erase_insert hp1', Finset.erase_insert hp2'] using this
    rw [Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hpnot : ∀ T₁ ∈ P'.powerset, ∀ T₂ ∈ P'.powerset, p ∉ T₁ ∪ T₂ := by
      intro T₁ hT₁ T₂ hT₂ hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hpP' (Finset.mem_powerset.mp hT₁ h1)
      · exact hpP' (Finset.mem_powerset.mp hT₂ h2)
    have hA : ∑ T₁ ∈ P'.powerset, ∑ T₂ ∈ P'.powerset, (1 : ℝ) / (setProd (T₁ ∪ insert p T₂) : ℝ) =
        ((1 : ℝ) / (p : ℝ)) * ∑ T₁ ∈ P'.powerset, ∑ T₂ ∈ P'.powerset, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T₁ hT₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T₂ hT₂
      rw [Finset.union_insert]
      simp only [setProd, Finset.prod_insert (hpnot T₁ hT₁ T₂ hT₂)]
      push_cast; ring
    have hB : ∑ T₁ ∈ P'.powerset, ∑ T₂ ∈ P'.powerset, (1 : ℝ) / (setProd (insert p T₁ ∪ T₂) : ℝ) =
        ((1 : ℝ) / (p : ℝ)) * ∑ T₁ ∈ P'.powerset, ∑ T₂ ∈ P'.powerset, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T₁ hT₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T₂ hT₂
      rw [Finset.insert_union]
      simp only [setProd, Finset.prod_insert (hpnot T₁ hT₁ T₂ hT₂)]
      push_cast; ring
    have hC : ∑ T₁ ∈ P'.powerset, ∑ T₂ ∈ P'.powerset, (1 : ℝ) / (setProd (insert p T₁ ∪ insert p T₂) : ℝ) =
        ((1 : ℝ) / (p : ℝ)) * ∑ T₁ ∈ P'.powerset, ∑ T₂ ∈ P'.powerset, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T₁ hT₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T₂ hT₂
      have heq : insert p T₁ ∪ insert p T₂ = insert p (T₁ ∪ T₂) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [heq]
      simp only [setProd, Finset.prod_insert (hpnot T₁ hT₁ T₂ hT₂)]
      push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC]
    ring

lemma prod_one_add_le_exp (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ r ∈ P, 0 ≤ f r) :
    ∏ r ∈ P, (1 + f r) ≤ Real.exp (∑ r ∈ P, f r) := by
  rw [Real.exp_sum]
  apply real_prod_le_prod
  · intro r hr; linarith [hf r hr]
  · intro r _; linarith [Real.add_one_le_exp (f r)]

/-! ### Section 4: Interval Congruence Counting and Second Moment Variance -/

lemma card_Ico_mod_le_one_of_le (a L ℓ r₀ : ℕ) (hL : L ≤ ℓ) :
    ((Finset.Ico a (a + L)).filter (fun m => HMod.hMod m ℓ = r₀)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rcases Finset.mem_filter.mp hx with ⟨hxI, hxmod⟩
  rcases Finset.mem_filter.mp hy with ⟨hyI, hymod⟩
  rcases Finset.mem_Ico.mp hxI with ⟨hax, hxL⟩
  rcases Finset.mem_Ico.mp hyI with ⟨hay, hyL⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmod_eq : Nat.ModEq ℓ y x := by
      change HMod.hMod y ℓ = HMod.hMod x ℓ
      rw [hymod, hxmod]
    have hdvd : ℓ ∣ (y - x) := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod_eq.symm
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hmod_eq : Nat.ModEq ℓ x y := by
      change HMod.hMod x ℓ = HMod.hMod y ℓ
      rw [hxmod, hymod]
    have hdvd : ℓ ∣ (x - y) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmod_eq.symm
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

lemma card_Ico_mod_eq_one (a ℓ r₀ : ℕ) (hℓ : 1 ≤ ℓ) (hr₀ : r₀ < ℓ) :
    ((Finset.Ico a (a + ℓ)).filter (fun m => HMod.hMod m ℓ = r₀)).card = 1 := by
  apply le_antisymm (card_Ico_mod_le_one_of_le a ℓ ℓ r₀ le_rfl)
  rw [Finset.one_le_card]
  set d := HMod.hMod (r₀ + ℓ - HMod.hMod a ℓ) ℓ
  have hd_lt : d < ℓ := Nat.mod_lt _ (by omega)
  refine ⟨a + d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  have hmod_a : HMod.hMod a ℓ < ℓ := Nat.mod_lt a (by omega)
  have hme : Nat.ModEq ℓ (a + d) r₀ := by
    calc a + d ≡ HMod.hMod a ℓ + (r₀ + ℓ - HMod.hMod a ℓ) [MOD ℓ] := by
          apply Nat.ModEq.add (Nat.mod_modEq a ℓ).symm (Nat.mod_modEq _ ℓ)
      _ = r₀ + ℓ := by omega
      _ ≡ r₀ [MOD ℓ] := Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr ⟨1, by omega⟩)
  change HMod.hMod (a + d) ℓ = HMod.hMod r₀ ℓ at hme
  rwa [Nat.mod_eq_of_lt hr₀] at hme

lemma card_Ico_mod_bound (a L ℓ r₀ : ℕ) (hℓ : 1 ≤ ℓ) (hr₀ : r₀ < ℓ) :
    |(((Finset.Ico a (a + L)).filter (fun m => HMod.hMod m ℓ = r₀)).card : ℝ) -
      (L : ℝ) / (ℓ : ℝ)| ≤ 1 := by
  induction L using Nat.strong_induction_on generalizing a with
  | ind L ih =>
    by_cases hL : L < ℓ
    · have hle1 : ((Finset.Ico a (a + L)).filter (fun m => HMod.hMod m ℓ = r₀)).card ≤ 1 :=
        card_Ico_mod_le_one_of_le a L ℓ r₀ (le_of_lt hL)
      have hcard_le : (((Finset.Ico a (a + L)).filter (fun m => HMod.hMod m ℓ = r₀)).card : ℝ) ≤ 1 := by
        exact_mod_cast hle1
      have hcard_nn : (0 : ℝ) ≤ ((Finset.Ico a (a + L)).filter (fun m => HMod.hMod m ℓ = r₀)).card :=
        Nat.cast_nonneg _
      have hdiv_nn : (0 : ℝ) ≤ (L : ℝ) / (ℓ : ℝ) := by positivity
      have hdiv_lt : (L : ℝ) / (ℓ : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact Nat.cast_le.mpr (le_of_lt hL)
      rw [abs_le]
      constructor <;> linarith
    · have hge : ℓ ≤ L := by omega
      have hunion : Finset.Ico a (a + L) = Finset.Ico a (a + ℓ) ∪ Finset.Ico (a + ℓ) (a + ℓ + (L - ℓ)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Ico a (a + ℓ)) (Finset.Ico (a + ℓ) (a + ℓ + (L - ℓ))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Ico] at hx1 hx2
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      rw [card_Ico_mod_eq_one a ℓ r₀ hℓ hr₀]
      push_cast
      have hsub : (L : ℝ) / (ℓ : ℝ) = 1 + ((L - ℓ : ℕ) : ℝ) / (ℓ : ℝ) := by
        rw [Nat.cast_sub hge]
        have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
        field_simp [hℓne]
        ring
      rw [hsub, show (1 : ℝ) + (((Finset.Ico (a + ℓ) (a + ℓ + (L - ℓ))).filter
            (fun m => HMod.hMod m ℓ = r₀)).card : ℝ) - (1 + ((L - ℓ : ℕ) : ℝ) / (ℓ : ℝ)) =
          (((Finset.Ico (a + ℓ) (a + ℓ + (L - ℓ))).filter
            (fun m => HMod.hMod m ℓ = r₀)).card : ℝ) - ((L - ℓ : ℕ) : ℝ) / (ℓ : ℝ) by ring]
      exact ih (L - ℓ) (by omega) (a + ℓ)

lemma card_Icc_mod_bound (m_lo m_hi ℓ r₀ : ℕ) (hℓ : 1 ≤ ℓ) (hr₀ : r₀ < ℓ) :
    |(((Finset.Icc m_lo m_hi).filter (fun m => HMod.hMod m ℓ = r₀)).card : ℝ) -
      ((Finset.Icc m_lo m_hi).card : ℝ) / (ℓ : ℝ)| ≤ 1 := by
  by_cases hle : m_lo ≤ m_hi
  · have hIcc : Finset.Icc m_lo m_hi = Finset.Ico m_lo (m_lo + (m_hi + 1 - m_lo)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Nat.card_Ico, show m_lo + (m_hi + 1 - m_lo) - m_lo = m_hi + 1 - m_lo by omega]
    exact card_Ico_mod_bound m_lo (m_hi + 1 - m_lo) ℓ r₀ hℓ hr₀
  · have hempty : Finset.Icc m_lo m_hi = ∅ := Finset.Icc_eq_empty hle
    rw [hempty]
    simp

lemma linear_mod_unique {p d : ℕ} (c : ℕ) (hd : 1 ≤ d) (hcop : Nat.Coprime d p) :
    ∃ r₀ < d, ∀ m : ℕ, d ∣ p * m + c ↔ HMod.hMod m d = r₀ := by
  have : NeZero d := ⟨by omega⟩
  have hunit : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hcop.symm
  rcases hunit with ⟨u, hu⟩
  let z : ZMod d := -(↑u⁻¹ * (c : ZMod d))
  refine ⟨z.val, ZMod.val_lt z, fun m => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hiff : (p : ZMod d) * (m : ZMod d) + (c : ZMod d) = 0 ↔ (m : ZMod d) = z := by
    rw [← hu]
    constructor
    · intro h
      have h1 : (u : ZMod d) * (m : ZMod d) = -(c : ZMod d) := eq_neg_of_add_eq_zero_left h
      calc (m : ZMod d) = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * (m : ZMod d)) := by
            rw [← mul_assoc]; simp
        _ = (u⁻¹ : (ZMod d)ˣ) * (-(c : ZMod d)) := by rw [h1]
        _ = z := by simp [z]
    · intro h
      rw [h]
      simp only [z, mul_neg, ← mul_assoc]
      simp
  rw [hiff]
  constructor
  · intro hm
    have hval := congrArg ZMod.val hm
    rw [ZMod.val_natCast] at hval
    exact hval
  · intro hmod
    have h1 : ((HMod.hMod m d : ℕ) : ZMod d) = (z.val : ZMod d) := congrArg Nat.cast hmod
    rw [ZMod.natCast_zmod_val] at h1
    have h2 : ((HMod.hMod m d : ℕ) : ZMod d) = (m : ZMod d) := by
      have hdiv := Nat.div_add_mod m d
      have := congrArg (Nat.cast : ℕ → ZMod d) hdiv
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at this
      exact this
    exact h2.symm.trans h1

lemma card_Icc_linear_div_bound {p d c : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime d p)
    (m_lo m_hi : ℕ) :
    |(((Finset.Icc m_lo m_hi).filter (fun m => d ∣ p * m + c)).card : ℝ) -
      ((Finset.Icc m_lo m_hi).card : ℝ) / (d : ℝ)| ≤ 1 := by
  rcases linear_mod_unique c hd hcop with ⟨r₀, hr₀, hiff⟩
  have hfilt : (Finset.Icc m_lo m_hi).filter (fun m => d ∣ p * m + c) =
      (Finset.Icc m_lo m_hi).filter (fun m => HMod.hMod m d = r₀) := by
    ext m; simp [hiff]
  rw [hfilt]
  exact card_Icc_mod_bound m_lo m_hi d r₀ hd hr₀

lemma prime_dvd_setProd_iff {T : Finset ℕ} {q : ℕ} (hq : q.Prime) (hT : ∀ r ∈ T, r.Prime) :
    q ∣ setProd T ↔ q ∈ T := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [setProd, Finset.prod_empty, Finset.notMem_empty, iff_false]
    exact hq.not_dvd_one
  | @insert a s has ih =>
    have ha : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    simp only [setProd, Finset.prod_insert has, Finset.mem_insert]
    rw [hq.dvd_mul]
    change (q ∣ a ∨ q ∣ setProd s) ↔ q = a ∨ q ∈ s
    rw [ih hs]
    constructor
    · rintro (h | h)
      · left
        rcases ha.eq_one_or_self_of_dvd q h with h1 | h2
        · exact absurd h1 hq.ne_one
        · exact h2
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl dvd_rfl
      · exact Or.inr h

lemma setProd_coprime_of_disjoint {T₁ T₂ : Finset ℕ}
    (hT₁ : ∀ r ∈ T₁, r.Prime) (hT₂ : ∀ r ∈ T₂, r.Prime) (hdisj : Disjoint T₁ T₂) :
    Nat.Coprime (setProd T₁) (setProd T₂) := by
  refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
  have hq1 : q ∈ T₁ := (prime_dvd_setProd_iff hq hT₁).mp h1
  have hq2 : q ∈ T₂ := (prime_dvd_setProd_iff hq hT₂).mp h2
  exact Finset.disjoint_left.mp hdisj hq1 hq2

lemma setProd_coprime_of_lt {T : Finset ℕ} {p : ℕ} (hT : ∀ r ∈ T, r.Prime ∧ r < p) (hp : p.Prime) :
    Nat.Coprime (setProd T) p := by
  refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
  rcases hp.eq_one_or_self_of_dvd q h2 with h | rfl
  · exact hq.ne_one h
  · have hqT : q ∈ T := (prime_dvd_setProd_iff hq (fun r hr => (hT r hr).1)).mp h1
    have := (hT q hqT).2
    omega

lemma setProd_union_eq_mul_sdiff (T₁ T₂ : Finset ℕ) :
    setProd (T₁ ∪ T₂) = setProd T₁ * setProd (T₂ \ T₁) := by
  unfold setProd
  have hunion : T₁ ∪ T₂ = T₁ ∪ (T₂ \ T₁) := Finset.union_sdiff_self_eq_union.symm
  rw [hunion, Finset.prod_union Finset.disjoint_sdiff]

lemma setProd_inter_mul_union (T₁ T₂ : Finset ℕ) :
    setProd (T₁ ∩ T₂) * setProd (T₁ ∪ T₂) = setProd T₁ * setProd T₂ := by
  rw [setProd_union_eq_mul_sdiff T₁ T₂]
  have hT2 : T₂ = (T₁ ∩ T₂) ∪ (T₂ \ T₁) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (T₁ ∩ T₂) (T₂ \ T₁) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hprod2 : setProd T₂ = setProd (T₁ ∩ T₂) * setProd (T₂ \ T₁) := by
    unfold setProd
    conv_lhs => rw [hT2]
    rw [Finset.prod_union hdisj]
  rw [hprod2]
  ring

lemma two_linear_mod_zero {p Y t₀ t₁ t₂ : ℕ} {T₁ T₂ : Finset ℕ}
    (hT₁ : ∀ r ∈ T₁, r.Prime ∧ r ≤ Y) (hT₂ : ∀ r ∈ T₂, r.Prime ∧ r ≤ Y)
    (hne : HMod.hMod t₁ (setProd (T₁ ∩ T₂)) ≠ HMod.hMod t₂ (setProd (T₁ ∩ T₂)))
    (m_lo m_hi : ℕ) :
    ((Finset.Icc m_lo m_hi).filter
      (fun m => setProd T₁ ∣ p * m + t₀ + t₁ ∧ setProd T₂ ∣ p * m + t₀ + t₂)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ ⟨h1, h2⟩
  set g := setProd (T₁ ∩ T₂)
  have hg1 : g ∣ setProd T₁ := by
    rw [setProd_dvd_iff (fun r hr => (hT₁ r (Finset.mem_inter.mp hr).1).1)]
    intro r hr
    exact Finset.dvd_prod_of_mem _ (Finset.mem_inter.mp hr).1
  have hg2 : g ∣ setProd T₂ := by
    rw [setProd_dvd_iff (fun r hr => (hT₂ r (Finset.mem_inter.mp hr).2).1)]
    intro r hr
    exact Finset.dvd_prod_of_mem _ (Finset.mem_inter.mp hr).2
  have hd1 : g ∣ p * m + t₀ + t₁ := dvd_trans hg1 h1
  have hd2 : g ∣ p * m + t₀ + t₂ := dvd_trans hg2 h2
  have hmod : HMod.hMod t₁ g = HMod.hMod t₂ g := by
    have h1' : Nat.ModEq g (p * m + t₀ + t₁) 0 := Nat.modEq_zero_iff_dvd.mpr hd1
    have h2' : Nat.ModEq g (p * m + t₀ + t₂) 0 := Nat.modEq_zero_iff_dvd.mpr hd2
    have h3 : Nat.ModEq g (p * m + t₀ + t₁) (p * m + t₀ + t₂) := h1'.trans h2'.symm
    exact Nat.ModEq.add_left_cancel' (p * m + t₀) h3
  exact hne hmod

lemma two_linear_mod_bound {p Y t₀ t₁ t₂ : ℕ} {T₁ T₂ : Finset ℕ}
    (hp : p.Prime) (hYp : Y < p)
    (hT₁ : ∀ r ∈ T₁, r.Prime ∧ r ≤ Y) (hT₂ : ∀ r ∈ T₂, r.Prime ∧ r ≤ Y)
    (heq : HMod.hMod t₁ (setProd (T₁ ∩ T₂)) = HMod.hMod t₂ (setProd (T₁ ∩ T₂)))
    (m_lo m_hi : ℕ) :
    |(((Finset.Icc m_lo m_hi).filter
        (fun m => setProd T₁ ∣ p * m + t₀ + t₁ ∧ setProd T₂ ∣ p * m + t₀ + t₂)).card : ℝ) -
      ((Finset.Icc m_lo m_hi).card : ℝ) / (setProd (T₁ ∪ T₂) : ℝ)| ≤ 1 := by
  set d₁ := setProd T₁
  set b := setProd (T₂ \ T₁)
  set g := setProd (T₁ ∩ T₂)
  set ℓ := setProd (T₁ ∪ T₂)
  have hd₁_pos : 1 ≤ d₁ := setProd_pos (fun r hr => (hT₁ r hr).1.one_le)
  have hb_pos : 1 ≤ b := setProd_pos (fun r hr => (hT₂ r (Finset.mem_sdiff.mp hr).1).1.one_le)
  have hℓ_eq : ℓ = d₁ * b := setProd_union_eq_mul_sdiff T₁ T₂
  have hℓ_pos : 1 ≤ ℓ := by rw [hℓ_eq]; exact Nat.mul_pos hd₁_pos hb_pos
  have hcop1 : Nat.Coprime d₁ p :=
    setProd_coprime_of_lt (fun r hr => ⟨(hT₁ r hr).1, lt_of_le_of_lt (hT₁ r hr).2 hYp⟩) hp
  have hcop2 : Nat.Coprime b p :=
    setProd_coprime_of_lt (fun r hr =>
      ⟨(hT₂ r (Finset.mem_sdiff.mp hr).1).1, lt_of_le_of_lt (hT₂ r (Finset.mem_sdiff.mp hr).1).2 hYp⟩) hp
  have hcop12 : Nat.Coprime d₁ b :=
    setProd_coprime_of_disjoint (fun r hr => (hT₁ r hr).1)
      (fun r hr => (hT₂ r (Finset.mem_sdiff.mp hr).1).1) Finset.disjoint_sdiff
  have hiff_div : ∀ m : ℕ,
      (d₁ ∣ p * m + t₀ + t₁ ∧ setProd T₂ ∣ p * m + t₀ + t₂) ↔
        (d₁ ∣ p * m + (t₀ + t₁) ∧ b ∣ p * m + (t₀ + t₂)) := by
    intro m
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa [add_assoc] using h1, ?_⟩
      have hbdvd : b ∣ setProd T₂ := by
        rw [setProd_dvd_iff (fun r hr => (hT₂ r (Finset.mem_sdiff.mp hr).1).1)]
        intro r hr
        exact Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mp hr).1
      exact dvd_trans hbdvd (by simpa [add_assoc] using h2)
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa [add_assoc] using h1, ?_⟩
      rw [setProd_dvd_iff (fun r hr => (hT₂ r hr).1)]
      intro r hr
      by_cases hr1 : r ∈ T₁
      · have hrg : r ∈ T₁ ∩ T₂ := Finset.mem_inter.mpr ⟨hr1, hr⟩
        have hr_dvd_g : r ∣ g := Finset.dvd_prod_of_mem _ hrg
        have hr_dvd_1 : r ∣ p * m + t₀ + t₁ :=
          dvd_trans (Finset.dvd_prod_of_mem _ hr1) (by simpa [add_assoc] using h1)
        have hmod_r : Nat.ModEq r t₁ t₂ := Nat.ModEq.of_dvd hr_dvd_g heq
        have hmod_sum : Nat.ModEq r (p * m + t₀ + t₁) (p * m + t₀ + t₂) :=
          Nat.ModEq.add_left (p * m + t₀) hmod_r
        exact Nat.modEq_zero_iff_dvd.mp (hmod_sum.symm.trans (Nat.modEq_zero_iff_dvd.mpr hr_dvd_1))
      · have hrb : r ∈ T₂ \ T₁ := Finset.mem_sdiff.mpr ⟨hr, hr1⟩
        exact dvd_trans (Finset.dvd_prod_of_mem _ hrb) (by simpa [add_assoc] using h2)
  rcases linear_mod_unique (t₀ + t₁) hd₁_pos hcop1 with ⟨r₁, hr₁, hiff1⟩
  rcases linear_mod_unique (t₀ + t₂) hb_pos hcop2 with ⟨r₂, hr₂, hiff2⟩
  let crt := Nat.chineseRemainder hcop12 r₁ r₂
  set r₀ := HMod.hMod crt.1 ℓ
  have hr₀_lt : r₀ < ℓ := Nat.mod_lt _ hℓ_pos
  have hmod_iff : ∀ m : ℕ, (HMod.hMod m d₁ = r₁ ∧ HMod.hMod m b = r₂) ↔ HMod.hMod m ℓ = r₀ := by
    intro m
    have hcrt1 : Nat.ModEq d₁ r₀ r₁ := by
      have h1 : Nat.ModEq d₁ r₀ crt.1 :=
        Nat.ModEq.of_dvd ⟨b, hℓ_eq⟩ (Nat.mod_modEq crt.1 ℓ)
      exact h1.trans crt.2.1
    have hcrt2 : Nat.ModEq b r₀ r₂ := by
      have h2 : Nat.ModEq b r₀ crt.1 :=
        Nat.ModEq.of_dvd ⟨d₁, by rw [hℓ_eq, mul_comm]⟩ (Nat.mod_modEq crt.1 ℓ)
      exact h2.trans crt.2.2
    constructor
    · rintro ⟨hm1, hm2⟩
      have hme1 : Nat.ModEq d₁ m r₀ := by
        have : Nat.ModEq d₁ m r₁ := by
          change HMod.hMod m d₁ = HMod.hMod r₁ d₁
          rw [hm1, Nat.mod_eq_of_lt hr₁]
        exact this.trans hcrt1.symm
      have hme2 : Nat.ModEq b m r₀ := by
        have : Nat.ModEq b m r₂ := by
          change HMod.hMod m b = HMod.hMod r₂ b
          rw [hm2, Nat.mod_eq_of_lt hr₂]
        exact this.trans hcrt2.symm
      have hmeℓ : Nat.ModEq ℓ m r₀ := by
        rw [hℓ_eq]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop12).mp ⟨hme1, hme2⟩
      change HMod.hMod m ℓ = HMod.hMod r₀ ℓ at hmeℓ
      rwa [Nat.mod_eq_of_lt hr₀_lt] at hmeℓ
    · intro hmℓ
      have hmeℓ : Nat.ModEq ℓ m r₀ := by
        change HMod.hMod m ℓ = HMod.hMod r₀ ℓ
        rw [hmℓ, Nat.mod_eq_of_lt hr₀_lt]
      have hme1 : Nat.ModEq d₁ m r₁ := (Nat.ModEq.of_dvd ⟨b, hℓ_eq⟩ hmeℓ).trans hcrt1
      have hme2 : Nat.ModEq b m r₂ := (Nat.ModEq.of_dvd ⟨d₁, by rw [hℓ_eq, mul_comm]⟩ hmeℓ).trans hcrt2
      change HMod.hMod m d₁ = HMod.hMod r₁ d₁ at hme1
      change HMod.hMod m b = HMod.hMod r₂ b at hme2
      rw [Nat.mod_eq_of_lt hr₁] at hme1
      rw [Nat.mod_eq_of_lt hr₂] at hme2
      exact ⟨hme1, hme2⟩
  have hfilt : (Finset.Icc m_lo m_hi).filter
        (fun m => d₁ ∣ p * m + t₀ + t₁ ∧ setProd T₂ ∣ p * m + t₀ + t₂) =
      (Finset.Icc m_lo m_hi).filter (fun m => HMod.hMod m ℓ = r₀) := by
    ext m
    simp only [Finset.mem_filter, hiff_div, hiff1, hiff2, hmod_iff]
  rw [hfilt]
  exact card_Icc_mod_bound m_lo m_hi ℓ r₀ hℓ_pos hr₀_lt

lemma congruent_pairs_bound (M g : ℕ) (hg : 1 ≤ g) :
    let C := ((Finset.range M ×ˢ Finset.range M).filter
      (fun t => HMod.hMod t.1 g = HMod.hMod t.2 g)).card
    (M : ℝ) ^ 2 / (g : ℝ) ≤ (C : ℝ) ∧ (C : ℝ) ≤ (M : ℝ) ^ 2 / (g : ℝ) + (M : ℝ) := by
  intro C
  let c : ℕ → ℕ := fun r => ((Finset.range M).filter (fun t => HMod.hMod t g = r)).card
  have hsum_c : ∑ r ∈ Finset.range g, c r = M := by
    have hpart : (Finset.range M) = (Finset.range g).biUnion
        (fun r => (Finset.range M).filter (fun t => HMod.hMod t g = r)) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ht
        exact ⟨HMod.hMod t g, Nat.mod_lt t (by omega), ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩
        exact ht
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range g) : Set ℕ)
        (fun r => (Finset.range M).filter (fun t => HMod.hMod t g = r)) := by
      intro r₁ _ r₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_range, Finset.card_biUnion hdisj] at hcard
    exact hcard.symm
  have hC_eq : C = ∑ r ∈ Finset.range g, (c r) ^ 2 := by
    have hpart : (Finset.range M ×ˢ Finset.range M).filter
        (fun t => HMod.hMod t.1 g = HMod.hMod t.2 g) =
      (Finset.range g).biUnion (fun r =>
        ((Finset.range M).filter (fun t => HMod.hMod t g = r)) ×ˢ
        ((Finset.range M).filter (fun t => HMod.hMod t g = r))) := by
      ext ⟨t₁, t₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨h1, h2⟩, hmod⟩
        exact ⟨HMod.hMod t₁ g, Nat.mod_lt t₁ (by omega), ⟨h1, rfl⟩, ⟨h2, hmod.symm⟩⟩
      · rintro ⟨r, _, ⟨h1, hm1⟩, ⟨h2, hm2⟩⟩
        exact ⟨⟨h1, h2⟩, hm1.trans hm2.symm⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range g) : Set ℕ)
        (fun r => ((Finset.range M).filter (fun t => HMod.hMod t g = r)) ×ˢ
          ((Finset.range M).filter (fun t => HMod.hMod t g = r))) := by
      intro r₁ _ r₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨t₁, t₂⟩ ht1 ht2
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp ht1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp ht2).1).2
      exact hne (h1.symm.trans h2)
    dsimp only [C]
    rw [hpart, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_product, sq]
  have hc_le : ∀ r < g, c r ≤ M / g + 1 := by
    intro r hr
    have hsub : (Finset.range M).filter (fun t => HMod.hMod t g = r) ⊆
        (Finset.range (M / g + 1)).image (fun q => q * g + r) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htM, htmod⟩
      rw [Finset.mem_range] at htM
      rw [Finset.mem_image]
      refine ⟨t / g, Finset.mem_range.mpr ?_, ?_⟩
      · have hq : t / g ≤ M / g := Nat.div_le_div_right (le_of_lt htM)
        omega
      · have hdiv := Nat.div_add_mod t g
        rw [htmod] at hdiv
        linarith
    calc c r ≤ ((Finset.range (M / g + 1)).image (fun q => q * g + r)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (M / g + 1)).card := Finset.card_image_le
      _ = M / g + 1 := Finset.card_range _
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range g) (fun _ => (1 : ℝ)) (fun r => (c r : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have h1 : (∑ r ∈ Finset.range g, (c r : ℝ)) = (M : ℝ) := by exact_mod_cast hsum_c
    have h2 : (∑ r ∈ Finset.range g, (c r : ℝ) ^ 2) = (C : ℝ) := by
      rw [hC_eq]; push_cast; rfl
    rw [h1, h2] at hcs
    exact (div_le_iff₀ hg_pos).mpr (by linarith)
  · have hup : C ≤ (M / g + 1) * M := by
      calc C = ∑ r ∈ Finset.range g, c r * c r := by
            rw [hC_eq]; apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ ∑ r ∈ Finset.range g, (M / g + 1) * c r := by
            apply Finset.sum_le_sum
            intro r hr
            exact Nat.mul_le_mul_right (c r) (hc_le r (Finset.mem_range.mp hr))
        _ = (M / g + 1) * ∑ r ∈ Finset.range g, c r := (Finset.mul_sum ..).symm
        _ = (M / g + 1) * M := by rw [hsum_c]
    have hdiv_le : ((M / g : ℕ) : ℝ) ≤ (M : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hg_pos]
      exact_mod_cast Nat.div_mul_le_self M g
    have hupR : (C : ℝ) ≤ (((M / g : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hup
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hmul : ((M : ℝ) / (g : ℝ) + 1) * (M : ℝ) = (M : ℝ) ^ 2 / (g : ℝ) + (M : ℝ) := by ring
    nlinarith

lemma brun_pair_bound {p Y t₀ M m_lo m_hi : ℕ} {T₁ T₂ : Finset ℕ}
    (hp : p.Prime) (hYp : Y < p)
    (hT₁_le : ∀ r ∈ T₁, r.Prime ∧ r ≤ Y) (hT₂_le : ∀ r ∈ T₂, r.Prime ∧ r ≤ Y) :
    let Im := Finset.Icc m_lo m_hi
    let L := Im.card
    let N_d : Finset ℕ → ℕ → ℝ := fun T m =>
      (((Finset.range M).filter (fun t => setProd T ∣ p * m + t₀ + t)).card : ℝ)
    |∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (setProd T₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (setProd T₂ : ℝ))| ≤
      (L : ℝ) * (M : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) + 3 * (M : ℝ) ^ 2 := by
  intro Im L N_d
  set d₁ := setProd T₁
  set d₂ := setProd T₂
  set g := setProd (T₁ ∩ T₂)
  set ℓ := setProd (T₁ ∪ T₂)
  have hd₁_pos : 1 ≤ d₁ := setProd_pos (fun r hr => (hT₁_le r hr).1.one_le)
  have hd₂_pos : 1 ≤ d₂ := setProd_pos (fun r hr => (hT₂_le r hr).1.one_le)
  have hg_pos : 1 ≤ g := setProd_pos (fun r hr => (hT₁_le r (Finset.mem_inter.mp hr).1).1.one_le)
  have hℓ_pos : 1 ≤ ℓ := setProd_pos (fun r hr => by
    rcases Finset.mem_union.mp hr with h | h
    · exact (hT₁_le r h).1.one_le
    · exact (hT₂_le r h).1.one_le)
  have hcop1 : Nat.Coprime d₁ p :=
    setProd_coprime_of_lt (fun r hr => ⟨(hT₁_le r hr).1, lt_of_le_of_lt (hT₁_le r hr).2 hYp⟩) hp
  have hcop2 : Nat.Coprime d₂ p :=
    setProd_coprime_of_lt (fun r hr => ⟨(hT₂_le r hr).1, lt_of_le_of_lt (hT₂_le r hr).2 hYp⟩) hp
  have hS1 : |∑ m ∈ Im, N_d T₁ m - (L : ℝ) * (M : ℝ) / (d₁ : ℝ)| ≤ (M : ℝ) := by
    have hswap : ∑ m ∈ Im, N_d T₁ m = ∑ t ∈ Finset.range M,
        ((Im.filter (fun m => d₁ ∣ p * m + (t₀ + t))).card : ℝ) := by
      dsimp only [N_d]
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro m _
      simp only [add_assoc, d₁]
    rw [hswap, show (L : ℝ) * (M : ℝ) / (d₁ : ℝ) = ∑ _t ∈ Finset.range M, (L : ℝ) / (d₁ : ℝ) by
      simp [Finset.sum_const, nsmul_eq_mul]; ring]
    rw [← Finset.sum_sub_distrib]
    calc |∑ t ∈ Finset.range M, (((Im.filter (fun m => d₁ ∣ p * m + (t₀ + t))).card : ℝ) -
            (L : ℝ) / (d₁ : ℝ))|
        ≤ ∑ t ∈ Finset.range M, |((Im.filter (fun m => d₁ ∣ p * m + (t₀ + t))).card : ℝ) -
            (L : ℝ) / (d₁ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range M, (1 : ℝ) :=
          Finset.sum_le_sum (fun t _ => card_Icc_linear_div_bound hd₁_pos hcop1 m_lo m_hi)
      _ = (M : ℝ) := by simp
  have hS2 : |∑ m ∈ Im, N_d T₂ m - (L : ℝ) * (M : ℝ) / (d₂ : ℝ)| ≤ (M : ℝ) := by
    have hswap : ∑ m ∈ Im, N_d T₂ m = ∑ t ∈ Finset.range M,
        ((Im.filter (fun m => d₂ ∣ p * m + (t₀ + t))).card : ℝ) := by
      dsimp only [N_d]
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro m _
      simp only [add_assoc, d₂]
    rw [hswap, show (L : ℝ) * (M : ℝ) / (d₂ : ℝ) = ∑ _t ∈ Finset.range M, (L : ℝ) / (d₂ : ℝ) by
      simp [Finset.sum_const, nsmul_eq_mul]; ring]
    rw [← Finset.sum_sub_distrib]
    calc |∑ t ∈ Finset.range M, (((Im.filter (fun m => d₂ ∣ p * m + (t₀ + t))).card : ℝ) -
            (L : ℝ) / (d₂ : ℝ))|
        ≤ ∑ t ∈ Finset.range M, |((Im.filter (fun m => d₂ ∣ p * m + (t₀ + t))).card : ℝ) -
            (L : ℝ) / (d₂ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range M, (1 : ℝ) :=
          Finset.sum_le_sum (fun t _ => card_Icc_linear_div_bound hd₂_pos hcop2 m_lo m_hi)
      _ = (M : ℝ) := by simp
  set C := ((Finset.range M ×ˢ Finset.range M).filter (fun t => HMod.hMod t.1 g = HMod.hMod t.2 g)).card
  have hS12 : |∑ m ∈ Im, N_d T₁ m * N_d T₂ m - (C : ℝ) * ((L : ℝ) / (ℓ : ℝ))| ≤ (M : ℝ) ^ 2 := by
    have hswap : ∑ m ∈ Im, N_d T₁ m * N_d T₂ m =
        ∑ x ∈ Finset.range M ×ˢ Finset.range M,
          ((Im.filter (fun m => d₁ ∣ p * m + t₀ + x.1 ∧ d₂ ∣ p * m + t₀ + x.2)).card : ℝ) := by
      dsimp only [N_d]
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_product]
      calc ∑ m ∈ Im, (∑ t₁ ∈ Finset.range M, if setProd T₁ ∣ p * m + t₀ + t₁ then (1 : ℝ) else 0) *
            (∑ t₂ ∈ Finset.range M, if setProd T₂ ∣ p * m + t₀ + t₂ then (1 : ℝ) else 0)
          = ∑ m ∈ Im, ∑ t₁ ∈ Finset.range M, ∑ t₂ ∈ Finset.range M,
              (if d₁ ∣ p * m + t₀ + t₁ ∧ d₂ ∣ p * m + t₀ + t₂ then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro m _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t₂ _
            dsimp only [d₁, d₂]
            split_ifs <;> simp_all
        _ = ∑ t₁ ∈ Finset.range M, ∑ m ∈ Im, ∑ t₂ ∈ Finset.range M,
              (if d₁ ∣ p * m + t₀ + t₁ ∧ d₂ ∣ p * m + t₀ + t₂ then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ t₁ ∈ Finset.range M, ∑ t₂ ∈ Finset.range M, ∑ m ∈ Im,
              (if d₁ ∣ p * m + t₀ + t₁ ∧ d₂ ∣ p * m + t₀ + t₂ then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro t₁ _
            exact Finset.sum_comm
    have hCsum : (C : ℝ) * ((L : ℝ) / (ℓ : ℝ)) =
        ∑ x ∈ Finset.range M ×ˢ Finset.range M,
          if HMod.hMod x.1 g = HMod.hMod x.2 g then (L : ℝ) / (ℓ : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [C, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, hCsum, ← Finset.sum_sub_distrib]
    calc |∑ x ∈ Finset.range M ×ˢ Finset.range M,
            (((Im.filter (fun m => d₁ ∣ p * m + t₀ + x.1 ∧ d₂ ∣ p * m + t₀ + x.2)).card : ℝ) -
              if HMod.hMod x.1 g = HMod.hMod x.2 g then (L : ℝ) / (ℓ : ℝ) else 0)|
        ≤ ∑ x ∈ Finset.range M ×ˢ Finset.range M,
            |((Im.filter (fun m => d₁ ∣ p * m + t₀ + x.1 ∧ d₂ ∣ p * m + t₀ + x.2)).card : ℝ) -
              if HMod.hMod x.1 g = HMod.hMod x.2 g then (L : ℝ) / (ℓ : ℝ) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.range M ×ˢ Finset.range M, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          split_ifs with hmod
          · exact two_linear_mod_bound hp hYp hT₁_le hT₂_le hmod m_lo m_hi
          · rw [two_linear_mod_zero hT₁_le hT₂_le hmod m_lo m_hi]; simp
      _ = (M : ℝ) ^ 2 := by simp [Finset.card_product, sq]
  have hC_bds := congruent_pairs_bound M g hg_pos
  have hgℓ : (g : ℝ) * (ℓ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast setProd_inter_mul_union T₁ T₂
  have hmain_eq : (M : ℝ) ^ 2 / (g : ℝ) * ((L : ℝ) / (ℓ : ℝ)) =
      (L : ℝ) * (M : ℝ) ^ 2 / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    have hgne : (g : ℝ) ≠ 0 := by positivity
    have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
    rw [← hgℓ]
    field_simp [hgne, hℓne]
  have hmul_sum : ∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (d₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (d₂ : ℝ)) =
      ∑ m ∈ Im, N_d T₁ m * N_d T₂ m - ((M : ℝ) / (d₂ : ℝ)) * ∑ m ∈ Im, N_d T₁ m -
      ((M : ℝ) / (d₁ : ℝ)) * ∑ m ∈ Im, N_d T₂ m +
      (L : ℝ) * (M : ℝ) ^ 2 / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    have hconst : ∑ _m ∈ Im, ((M : ℝ) / (d₁ : ℝ)) * ((M : ℝ) / (d₂ : ℝ)) =
        (L : ℝ) * (M : ℝ) ^ 2 / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      simp [L, Finset.sum_const, nsmul_eq_mul]; ring
    rw [← hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  have hexp_inner :
      ∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (d₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (d₂ : ℝ)) =
      (∑ m ∈ Im, N_d T₁ m * N_d T₂ m - (C : ℝ) * ((L : ℝ) / (ℓ : ℝ))) +
      ((C : ℝ) - (M : ℝ) ^ 2 / (g : ℝ)) * ((L : ℝ) / (ℓ : ℝ)) -
      ((M : ℝ) / (d₂ : ℝ)) * (∑ m ∈ Im, N_d T₁ m - (L : ℝ) * (M : ℝ) / (d₁ : ℝ)) -
      ((M : ℝ) / (d₁ : ℝ)) * (∑ m ∈ Im, N_d T₂ m - (L : ℝ) * (M : ℝ) / (d₂ : ℝ)) := by
    have hmul_div1 : ((M : ℝ) / (d₂ : ℝ)) * ((L : ℝ) * (M : ℝ) / (d₁ : ℝ)) =
        (L : ℝ) * (M : ℝ) ^ 2 / ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
    have hmul_div2 : ((M : ℝ) / (d₁ : ℝ)) * ((L : ℝ) * (M : ℝ) / (d₂ : ℝ)) =
        (L : ℝ) * (M : ℝ) ^ 2 / ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
    linarith [hmul_sum, hmain_eq, hmul_div1, hmul_div2]
  rw [hexp_inner]
  have hdiff_C : |((C : ℝ) - (M : ℝ) ^ 2 / (g : ℝ)) * ((L : ℝ) / (ℓ : ℝ))| ≤
      (L : ℝ) * (M : ℝ) / (ℓ : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by linarith [hC_bds.1]), abs_of_nonneg (by positivity)]
    have h1 : (C : ℝ) - (M : ℝ) ^ 2 / (g : ℝ) ≤ (M : ℝ) := by linarith [hC_bds.2]
    calc ((C : ℝ) - (M : ℝ) ^ 2 / (g : ℝ)) * ((L : ℝ) / (ℓ : ℝ))
        ≤ (M : ℝ) * ((L : ℝ) / (ℓ : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (L : ℝ) * (M : ℝ) / (ℓ : ℝ) := by ring
  have hd1_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁_pos
  have hd2_ge1 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂_pos
  have hterm1 : |((M : ℝ) / (d₂ : ℝ)) * (∑ m ∈ Im, N_d T₁ m - (L : ℝ) * (M : ℝ) / (d₁ : ℝ))| ≤
      (M : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hdiv : (M : ℝ) / (d₂ : ℝ) ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) hd2_ge1
    nlinarith [hS1, abs_nonneg (∑ m ∈ Im, N_d T₁ m - (L : ℝ) * (M : ℝ) / (d₁ : ℝ))]
  have hterm2 : |((M : ℝ) / (d₁ : ℝ)) * (∑ m ∈ Im, N_d T₂ m - (L : ℝ) * (M : ℝ) / (d₂ : ℝ))| ≤
      (M : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hdiv : (M : ℝ) / (d₁ : ℝ) ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) hd1_ge1
    nlinarith [hS2, abs_nonneg (∑ m ∈ Im, N_d T₂ m - (L : ℝ) * (M : ℝ) / (d₂ : ℝ))]
  have htri := abs_sub ((∑ m ∈ Im, N_d T₁ m * N_d T₂ m - (C : ℝ) * ((L : ℝ) / (ℓ : ℝ))) +
      ((C : ℝ) - (M : ℝ) ^ 2 / (g : ℝ)) * ((L : ℝ) / (ℓ : ℝ)) -
      ((M : ℝ) / (d₂ : ℝ)) * (∑ m ∈ Im, N_d T₁ m - (L : ℝ) * (M : ℝ) / (d₁ : ℝ)))
    (((M : ℝ) / (d₁ : ℝ)) * (∑ m ∈ Im, N_d T₂ m - (L : ℝ) * (M : ℝ) / (d₂ : ℝ)))
  have htri2 := abs_sub ((∑ m ∈ Im, N_d T₁ m * N_d T₂ m - (C : ℝ) * ((L : ℝ) / (ℓ : ℝ))) +
      ((C : ℝ) - (M : ℝ) ^ 2 / (g : ℝ)) * ((L : ℝ) / (ℓ : ℝ)))
    (((M : ℝ) / (d₂ : ℝ)) * (∑ m ∈ Im, N_d T₁ m - (L : ℝ) * (M : ℝ) / (d₁ : ℝ)))
  have htri3 := abs_add_le (∑ m ∈ Im, N_d T₁ m * N_d T₂ m - (C : ℝ) * ((L : ℝ) / (ℓ : ℝ)))
    (((C : ℝ) - (M : ℝ) ^ 2 / (g : ℝ)) * ((L : ℝ) / (ℓ : ℝ)))
  linarith

lemma brun_second_moment_bound {p Y t₀ M s m_lo m_hi : ℕ}
    (hp : p.Prime) (hYp : Y < p) :
    let P := (Finset.Iic Y).filter Nat.Prime
    let D := P.powerset.filter (fun T => T.card ≤ 2 * s + 1)
    let W := ∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ)
    let Im := Finset.Icc m_lo m_hi
    let L := Im.card
    let H := ∑ r ∈ P, (1 : ℝ) / (r : ℝ)
    0 < W →
      (((Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)).card : ℝ) *
        ((M : ℝ) * W) ^ 2) ≤
      (L : ℝ) * (M : ℝ) * Real.exp (3 * H) + 3 * (M : ℝ) ^ 2 * (D.card : ℝ) ^ 2 := by
  intro P D W Im L H hWpos
  have hP_prime : ∀ r ∈ P, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hP_le : ∀ r ∈ P, r.Prime ∧ r ≤ Y := fun r hr =>
    ⟨(Finset.mem_filter.mp hr).2, Finset.mem_Iic.mp (Finset.mem_filter.mp hr).1⟩
  let N_d : Finset ℕ → ℕ → ℝ := fun T m =>
    (((Finset.range M).filter (fun t => setProd T ∣ p * m + t₀ + t)).card : ℝ)
  let S : ℕ → ℝ := fun m =>
    ∑ t ∈ Finset.range M, ∑ T ∈ D,
      (-1 : ℝ) ^ T.card * (if setProd T ∣ p * m + t₀ + t then (1 : ℝ) else 0)
  have hS_eq : ∀ m, S m - (M : ℝ) * W =
      ∑ T ∈ D, (-1 : ℝ) ^ T.card * (N_d T m - (M : ℝ) / (setProd T : ℝ)) := by
    intro m
    have h1 : S m = ∑ T ∈ D, (-1 : ℝ) ^ T.card * N_d T m := by
      dsimp only [S, N_d]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_boole]
    have h2 : (M : ℝ) * W = ∑ T ∈ D, (-1 : ℝ) ^ T.card * ((M : ℝ) / (setProd T : ℝ)) := by
      dsimp only [W]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    ring
  have hbad_le : (((Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)).card : ℝ) *
      ((M : ℝ) * W) ^ 2) ≤ ∑ m ∈ Im, (S m - (M : ℝ) * W) ^ 2 := by
    have hmarkov : ∀ m ∈ Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t),
        ((M : ℝ) * W) ^ 2 ≤ (S m - (M : ℝ) * W) ^ 2 := by
      intro m hm
      have hbad := (Finset.mem_filter.mp hm).2
      have hSm_le : S m ≤ 0 := by
        apply Finset.sum_nonpos
        intro t ht
        have hlow := brun_indicator_lower P hP_prime s (p * m + t₀ + t)
        have hneg : ¬ ∀ r ∈ P, ¬ r ∣ p * m + t₀ + t := by
          intro hall
          rcases hbad t ht with ⟨r, hrP, hrdvd⟩
          exact hall r hrP hrdvd
        simpa [hneg] using hlow
      have hMW_nn : 0 ≤ (M : ℝ) * W := mul_nonneg (Nat.cast_nonneg M) (le_of_lt hWpos)
      nlinarith
    calc (((Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)).card : ℝ) *
          ((M : ℝ) * W) ^ 2)
        = ∑ _m ∈ Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t),
            ((M : ℝ) * W) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t),
            (S m - (M : ℝ) * W) ^ 2 := Finset.sum_le_sum hmarkov
      _ ≤ ∑ m ∈ Im, (S m - (M : ℝ) * W) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ m ∈ Im, (S m - (M : ℝ) * W) ^ 2 =
      ∑ T₁ ∈ D, ∑ T₂ ∈ D, (-1 : ℝ) ^ T₁.card * (-1 : ℝ) ^ T₂.card *
        ∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (setProd T₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (setProd T₂ : ℝ)) := by
    simp_rw [hS_eq, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T₂ _
    apply Finset.sum_congr rfl; intro m _
    ring
  have hsum_bound : ∑ m ∈ Im, (S m - (M : ℝ) * W) ^ 2 ≤
      (L : ℝ) * (M : ℝ) * Real.exp (3 * H) + 3 * (M : ℝ) ^ 2 * (D.card : ℝ) ^ 2 := by
    rw [hexpand]
    calc ∑ T₁ ∈ D, ∑ T₂ ∈ D, (-1 : ℝ) ^ T₁.card * (-1 : ℝ) ^ T₂.card *
            ∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (setProd T₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (setProd T₂ : ℝ))
        ≤ ∑ T₁ ∈ D, ∑ T₂ ∈ D,
            ((L : ℝ) * (M : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) + 3 * (M : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro T₁ hT₁
          apply Finset.sum_le_sum; intro T₂ hT₂
          have hT₁_le : ∀ r ∈ T₁, r.Prime ∧ r ≤ Y :=
            fun r hr => hP_le r (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1 hr)
          have hT₂_le : ∀ r ∈ T₂, r.Prime ∧ r ≤ Y :=
            fun r hr => hP_le r (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1 hr)
          calc (-1 : ℝ) ^ T₁.card * (-1 : ℝ) ^ T₂.card *
                  ∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (setProd T₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (setProd T₂ : ℝ))
              ≤ |(-1 : ℝ) ^ T₁.card * (-1 : ℝ) ^ T₂.card *
                  ∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (setProd T₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (setProd T₂ : ℝ))| :=
                le_abs_self _
            _ = |∑ m ∈ Im, (N_d T₁ m - (M : ℝ) / (setProd T₁ : ℝ)) * (N_d T₂ m - (M : ℝ) / (setProd T₂ : ℝ))| := by
                rw [abs_mul, abs_mul, abs_pow, abs_pow]; simp
            _ ≤ (L : ℝ) * (M : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) + 3 * (M : ℝ) ^ 2 :=
                brun_pair_bound hp hYp hT₁_le hT₂_le
      _ = (L : ℝ) * (M : ℝ) * (∑ T₁ ∈ D, ∑ T₂ ∈ D, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ)) +
            3 * (M : ℝ) ^ 2 * (D.card : ℝ) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl; intro T₁ _
            apply Finset.sum_congr rfl; intro T₂ _; ring
          · ring
      _ ≤ (L : ℝ) * (M : ℝ) * Real.exp (3 * H) + 3 * (M : ℝ) ^ 2 * (D.card : ℝ) ^ 2 := by
          gcongr
          calc ∑ T₁ ∈ D, ∑ T₂ ∈ D, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ)
              ≤ ∑ T₁ ∈ D, ∑ T₂ ∈ P.powerset, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) := by
                apply Finset.sum_le_sum; intro T₁ _
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ ≤ ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset, (1 : ℝ) / (setProd (T₁ ∪ T₂) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
            _ = ∏ r ∈ P, (1 + (3 : ℝ) / (r : ℝ)) :=
                powerset_union_recip_sum P (fun r hr => (hP_prime r hr).one_le)
            _ ≤ Real.exp (∑ r ∈ P, (3 : ℝ) / (r : ℝ)) :=
                prod_one_add_le_exp P _ (fun _ _ => by positivity)
            _ = Real.exp (3 * H) := by
                congr 1; dsimp only [H]; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro r _; ring
  exact le_trans hbad_le hsum_bound

/-! ### Section 5: Parameters, Deterministic Lemma, Subcase I & II Bounds, and Main Theorem -/

def smallPred (n a : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n - a

noncomputable def totalSum (A : Finset ℕ) : ℝ := ∑ a ∈ A.erase 0, (1 : ℝ) / (a : ℝ)

def K0 : ℕ := 60 ^ 4
def eParam (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)
def zParam (k : ℕ) : ℕ := 2 ^ eParam k
def MParam (k : ℕ) : ℕ := k ^ 25
def YParam (k : ℕ) : ℕ := 2 * MParam k * zParam k
def sParam (k : ℕ) : ℕ := 15 * (Nat.log 2 k + 1)
def primesUpTo (X : ℕ) : Finset ℕ := (Finset.Iic X).filter Nat.Prime

lemma choose_le_pow (n j : ℕ) : n.choose j ≤ n ^ j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ]
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 : n ^ j ≤ (n + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ n) j
      have h4 : (n + 1) ^ (j + 1) = (n + 1) * (n + 1) ^ j := by rw [pow_succ, mul_comm]
      have h5 : n ^ (j + 1) = n * n ^ j := by rw [pow_succ, mul_comm]
      nlinarith

lemma card_powerset_filter_le (P : Finset ℕ) (m : ℕ) :
    (P.powerset.filter (fun T => T.card ≤ m)).card ≤ (P.card + 1) ^ m := by
  have hpart : P.powerset.filter (fun T => T.card ≤ m) =
      (Finset.range (m + 1)).biUnion (fun j => P.powersetCard j) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTP, hle⟩
      exact ⟨T.card, Nat.lt_succ_of_le hle, hTP, rfl⟩
    · rintro ⟨j, hj, hTP, rfl⟩
      exact ⟨hTP, Nat.le_of_lt_succ hj⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ) (fun j => P.powersetCard j) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hpow : (P.card + 1) ^ m = ∑ j ∈ Finset.range (m + 1), P.card ^ j * 1 ^ (m - j) * m.choose j :=
    (add_pow P.card 1 m)
  rw [hpow]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.card_powersetCard, one_pow, mul_one]
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hch_pos : 1 ≤ m.choose j := Nat.choose_pos hjm
  have hle := choose_le_pow P.card j
  nlinarith

lemma primesUpTo_card_le (Y : ℕ) : (primesUpTo Y).card ≤ Y := by
  have hsub : primesUpTo Y ⊆ Finset.Icc (1 : ℕ) Y := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIic, hpr⟩
    rw [Finset.mem_Icc]
    exact ⟨hpr.one_le, Finset.mem_Iic.mp hIic⟩
  calc (primesUpTo Y).card ≤ (Finset.Icc (1 : ℕ) Y).card := Finset.card_le_card hsub
    _ = Y := by simp

lemma succ_pow_four_le_two_pow (m : ℕ) (hm : 18 ≤ m) : (m + 1) ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
      have h1 : 18 ≤ m := hm
      nlinarith [sq_nonneg (m : ℤ), sq_nonneg ((m : ℤ) - 18)]
    calc (m + 1 + 1) ^ 4 = (m + 2) ^ 4 := by ring
      _ ≤ 2 * (m + 1) ^ 4 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

lemma eParam_ge_60 {k : ℕ} (hk : K0 ≤ k) : 60 ≤ eParam k := by
  unfold eParam
  have h1 : 60 ^ 2 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by unfold K0 at hk; linarith)
  exact Nat.le_sqrt.mpr (by linarith)

lemma eParam_pow_four_le (k : ℕ) : (eParam k) ^ 4 ≤ k := by
  unfold eParam
  have h1 : Nat.sqrt (Nat.sqrt k) * Nat.sqrt (Nat.sqrt k) ≤ Nat.sqrt k := Nat.sqrt_le _
  have h2 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le _
  have h3 : (Nat.sqrt (Nat.sqrt k)) ^ 2 ≤ Nat.sqrt k := by simpa [sq] using h1
  calc (Nat.sqrt (Nat.sqrt k)) ^ 4 = ((Nat.sqrt (Nat.sqrt k)) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt k) ^ 2 := Nat.pow_le_pow_left h3 2
    _ ≤ k := by simpa [sq] using h2

lemma eParam_sq_bound {k : ℕ} (hk : K0 ≤ k) : 3600 * (eParam k) ^ 2 ≤ k := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  have hk4 : (eParam k) ^ 4 ≤ k := eParam_pow_four_le k
  have hsq : 3600 ≤ (eParam k) ^ 2 := by nlinarith
  calc 3600 * (eParam k) ^ 2 ≤ (eParam k) ^ 2 * (eParam k) ^ 2 := Nat.mul_le_mul_right _ hsq
    _ = (eParam k) ^ 4 := by ring
    _ ≤ k := hk4

lemma eParam_subcase1_exp {k : ℕ} (hk : K0 ≤ k) :
    5 + 1674 * (eParam k) ^ 2 + (16 * eParam k + 24) + eParam k + 4 * eParam k ≤ k := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  have hsq := eParam_sq_bound hk
  nlinarith

lemma lt_eParam_succ_pow_four (k : ℕ) : k < (eParam k + 1) ^ 4 := by
  unfold eParam
  have h1 : Nat.sqrt k < (Nat.sqrt (Nat.sqrt k) + 1) * (Nat.sqrt (Nat.sqrt k) + 1) :=
    Nat.lt_succ_sqrt _
  have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt _
  have h3 : Nat.sqrt k + 1 ≤ (Nat.sqrt (Nat.sqrt k) + 1) ^ 2 := by
    have : Nat.sqrt k < (Nat.sqrt (Nat.sqrt k) + 1) ^ 2 := by simpa [sq] using h1
    omega
  calc k < (Nat.sqrt k + 1) ^ 2 := by simpa [sq] using h2
    _ ≤ ((Nat.sqrt (Nat.sqrt k) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = (Nat.sqrt (Nat.sqrt k) + 1) ^ 4 := by ring

lemma k_lt_zParam {k : ℕ} (hk : K0 ≤ k) : k < zParam k := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  calc k < (eParam k + 1) ^ 4 := lt_eParam_succ_pow_four k
    _ ≤ 2 ^ eParam k := succ_pow_four_le_two_pow (eParam k) (by omega)
    _ = zParam k := rfl

lemma log2_k_succ_le_eParam {k : ℕ} (hk : K0 ≤ k) : Nat.log 2 k + 1 ≤ eParam k := by
  have hlt : k < 2 ^ eParam k := k_lt_zParam hk
  have hlog : Nat.log 2 k < eParam k := Nat.log_lt_of_lt_pow (by unfold K0 at hk; omega) hlt
  omega

lemma YParam_succ_le_pow {k : ℕ} (hk : K0 ≤ k) : YParam k + 1 ≤ 2 ^ (27 * eParam k) := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  have hk_lt : k < 2 ^ eParam k := k_lt_zParam hk
  have hM : MParam k ≤ 2 ^ (25 * eParam k) := by
    unfold MParam
    calc k ^ 25 ≤ (2 ^ eParam k) ^ 25 := Nat.pow_le_pow_left (le_of_lt hk_lt) 25
      _ = 2 ^ (25 * eParam k) := by rw [← pow_mul, mul_comm]
  have hY : YParam k ≤ 2 ^ (26 * eParam k + 1) := by
    unfold YParam zParam
    calc 2 * MParam k * 2 ^ eParam k
        ≤ 2 * 2 ^ (25 * eParam k) * 2 ^ eParam k := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM)
      _ = 2 ^ (26 * eParam k + 1) := by
          rw [show 26 * eParam k + 1 = 1 + 25 * eParam k + eParam k by omega,
            pow_add, pow_add, pow_one]
  have hpow : 2 ^ (26 * eParam k + 1) + 1 ≤ 2 ^ (27 * eParam k) := by
    have h1 : 2 ^ (26 * eParam k + 1) * 2 ≤ 2 ^ (27 * eParam k) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ (26 * eParam k + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  omega

lemma YParam_lt_two_pow_k {k : ℕ} (hk : K0 ≤ k) : YParam k < 2 ^ k := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  have hsq := eParam_sq_bound hk
  have h27 : 27 * eParam k ≤ k := by nlinarith
  have hY := YParam_succ_le_pow hk
  calc YParam k < YParam k + 1 := Nat.lt_succ_self _
    _ ≤ 2 ^ (27 * eParam k) := hY
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h27

lemma log2_YParam_le_k {k : ℕ} (hk : K0 ≤ k) : Nat.log 2 (YParam k) ≤ k := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  have hsq := eParam_sq_bound hk
  have h27 : 27 * eParam k ≤ k := by nlinarith
  have hY : YParam k < 2 ^ (27 * eParam k) := by
    have := YParam_succ_le_pow hk; omega
  have hY_pos : YParam k ≠ 0 := by
    unfold YParam MParam zParam
    have hk0 : 0 < k := by unfold K0 at hk; omega
    positivity
  have hlog : Nat.log 2 (YParam k) < 27 * eParam k := Nat.log_lt_of_lt_pow hY_pos hY
  omega

lemma prime_recip_sum_YParam_le {k : ℕ} (hk : K0 ≤ k) :
    ∑ r ∈ primesUpTo (YParam k), (1 : ℝ) / (r : ℝ) ≤ 2 * (Nat.log 2 k : ℝ) + 3 := by
  have hY2 : 2 ≤ YParam k := by
    unfold YParam MParam zParam
    have hk1 : 1 ≤ k := by unfold K0 at hk; omega
    have h1 : 1 ≤ k ^ 25 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ eParam k := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have h1 := prime_recip_sum_le (YParam k) hY2
  have h2 : Nat.log 2 (Nat.log 2 (YParam k)) ≤ Nat.log 2 k := Nat.log_mono_right (log2_YParam_le_k hk)
  have h2R : (Nat.log 2 (Nat.log 2 (YParam k)) : ℝ) ≤ (Nat.log 2 k : ℝ) := by exact_mod_cast h2
  unfold primesUpTo
  linarith

lemma zParam_le_YParam {k : ℕ} (hk : K0 ≤ k) : zParam k ≤ YParam k := by
  unfold YParam MParam
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hM : 1 ≤ k ^ 25 := Nat.one_le_pow _ _ (by omega)
  have hz : 1 ≤ zParam k := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

lemma prime_recip_sum_zParam_le {k : ℕ} (hk : K0 ≤ k) :
    ∑ q ∈ primesUpTo (zParam k), (1 : ℝ) / (q : ℝ) ≤ 2 * (Nat.log 2 k : ℝ) + 3 := by
  have hsub : primesUpTo (zParam k) ⊆ primesUpTo (YParam k) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hIic, hpr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hIic) (zParam_le_YParam hk)), hpr⟩
  calc ∑ q ∈ primesUpTo (zParam k), (1 : ℝ) / (q : ℝ)
      ≤ ∑ q ∈ primesUpTo (YParam k), (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 * (Nat.log 2 k : ℝ) + 3 := prime_recip_sum_YParam_le hk

lemma prod_one_sub_ge_exp_neg_two_sum (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) :
    Real.exp (-2 * ∑ r ∈ P, (1 : ℝ) / (r : ℝ)) ≤ ∏ r ∈ P, (1 - (1 : ℝ) / (r : ℝ)) := by
  have hsum : -2 * ∑ r ∈ P, (1 : ℝ) / (r : ℝ) = ∑ r ∈ P, (-2 * ((1 : ℝ) / (r : ℝ))) := by
    rw [Finset.mul_sum]
  rw [hsum, Real.exp_sum]
  apply real_prod_le_prod
  · intro r _; exact le_of_lt (Real.exp_pos _)
  · intro r hr
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hP r hr).two_le
    apply one_sub_ge_exp_neg_two (by positivity)
    exact one_div_le_one_div_of_le (by norm_num) hr2

lemma exp_two_le_eight : Real.exp 2 ≤ (2 : ℝ) ^ 3 := by
  have h1 : Real.exp 1 ≤ (272 : ℝ) / 100 := by
    have := Real.exp_one_lt_d9; linarith
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h2]
  have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  nlinarith

lemma exp_seven_H_le {k : ℕ} (hk : K0 ≤ k) :
    Real.exp (7 * ∑ r ∈ primesUpTo (YParam k), (1 : ℝ) / (r : ℝ)) ≤
      Real.exp 21 * (k : ℝ) ^ 21 := by
  have hH := prime_recip_sum_YParam_le hk
  have hle : 7 * ∑ r ∈ primesUpTo (YParam k), (1 : ℝ) / (r : ℝ) ≤
      21 + ((7 * Nat.log 2 k : ℕ) : ℝ) * 2 := by
    push_cast; linarith
  calc Real.exp (7 * ∑ r ∈ primesUpTo (YParam k), (1 : ℝ) / (r : ℝ))
      ≤ Real.exp (21 + ((7 * Nat.log 2 k : ℕ) : ℝ) * 2) := Real.exp_le_exp.mpr hle
    _ = Real.exp 21 * Real.exp (((7 * Nat.log 2 k : ℕ) : ℝ) * 2) := Real.exp_add _ _
    _ = Real.exp 21 * (Real.exp 2) ^ (7 * Nat.log 2 k) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp 21 * ((2 : ℝ) ^ 3) ^ (7 * Nat.log 2 k) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos 21))
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 2)) exp_two_le_eight _
    _ = Real.exp 21 * ((2 : ℝ) ^ (Nat.log 2 k)) ^ 21 := by
        congr 1; rw [← pow_mul, ← pow_mul, show 3 * (7 * Nat.log 2 k) = Nat.log 2 k * 21 by ring]
    _ ≤ Real.exp 21 * (k : ℝ) ^ 21 := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos 21))
        apply pow_le_pow_left₀ (by positivity)
        have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by unfold K0 at hk; omega)
        exact_mod_cast hpow

lemma card_D_le_pow {k m : ℕ} (hk : K0 ≤ k) (hm : m ≤ 31 * eParam k) :
    (((primesUpTo (YParam k)).powerset.filter (fun T => T.card ≤ m)).card : ℝ) ≤
      (2 : ℝ) ^ (837 * (eParam k) ^ 2) := by
  have h1 : ((primesUpTo (YParam k)).powerset.filter (fun T => T.card ≤ m)).card ≤
      ((primesUpTo (YParam k)).card + 1) ^ m := card_powerset_filter_le _ m
  have h2 : (primesUpTo (YParam k)).card + 1 ≤ 2 ^ (27 * eParam k) :=
    le_trans (Nat.add_le_add_right (primesUpTo_card_le _) 1) (YParam_succ_le_pow hk)
  have h3 : ((primesUpTo (YParam k)).powerset.filter (fun T => T.card ≤ m)).card ≤
      2 ^ (837 * (eParam k) ^ 2) := by
    calc ((primesUpTo (YParam k)).powerset.filter (fun T => T.card ≤ m)).card
        ≤ (2 ^ (27 * eParam k)) ^ m := le_trans h1 (Nat.pow_le_pow_left h2 m)
      _ = 2 ^ (27 * eParam k * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (837 * (eParam k) ^ 2) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have : 27 * eParam k * m ≤ 27 * eParam k * (31 * eParam k) := Nat.mul_le_mul_left _ hm
          nlinarith
  exact_mod_cast h3

lemma sum_inv_Ico_p_k {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    ∑ a ∈ Finset.Ico p (p * (k + 1)), (1 : ℝ) / (a : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by
  have hsub : Finset.Ico p (p * (k + 1)) ⊆
      (Finset.Icc (1 : ℕ) k).biUnion (fun j => Finset.Ico (j * p) ((j + 1) * p)) := by
    intro a ha
    rcases Finset.mem_Ico.mp ha with ⟨hlo, hhi⟩
    rw [Finset.mem_biUnion]
    refine ⟨a / p, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hlo), ?_⟩
      have hlt : a / p < k + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      omega
    · rw [Finset.mem_Ico]
      refine ⟨Nat.div_mul_le_self a p, ?_⟩
      have := Nat.lt_mul_div_succ a (by omega : 0 < p)
      linarith
  calc ∑ a ∈ Finset.Ico p (p * (k + 1)), (1 : ℝ) / (a : ℝ)
      ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) k).biUnion (fun j => Finset.Ico (j * p) ((j + 1) * p)),
          (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) k, ∑ a ∈ Finset.Ico (j * p) ((j + 1) * p), (1 : ℝ) / (a : ℝ) :=
        sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) k, (1 : ℝ) / (j : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        calc ∑ a ∈ Finset.Ico (j * p) ((j + 1) * p), (1 : ℝ) / (a : ℝ)
            ≤ ∑ _a ∈ Finset.Ico (j * p) ((j + 1) * p), (1 : ℝ) / ((j * p : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro a ha
              exact one_div_le_one_div_of_le (by positivity)
                (Nat.cast_le.mpr (Finset.mem_Ico.mp ha).1)
          _ = ((Finset.Ico (j * p) ((j + 1) * p)).card : ℝ) * ((1 : ℝ) / ((j * p : ℕ) : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (1 : ℝ) / (j : ℝ) := by
              rw [Nat.card_Ico, show (j + 1) * p - j * p = p by rw [add_mul, one_mul, Nat.add_sub_cancel_left]]
              push_cast
              have hpne : (p : ℝ) ≠ 0 := by positivity
              have hjne : (j : ℝ) ≠ 0 := by positivity
              field_simp [hpne, hjne]
    _ ≤ (Nat.log 2 k : ℝ) + 1 := harmonic_le_log2 k hk

lemma sum_k_log_div_e_le (U : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) U, ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ)) ≤ 64 := by
  let R := Nat.log 2 U + 1
  have hsub : Finset.Icc (1 : ℕ) U ⊆
      (Finset.range R).biUnion (fun r => Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ)) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkU⟩
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hkU)), ?_⟩
    rw [Finset.mem_Ico]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) k⟩
  have hr_block : ∀ r : ℕ,
      ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ),
        ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ)) ≤
      ((r : ℝ) + 1) / (2 : ℝ) ^ (r / 4) := by
    intro r
    calc ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ),
            ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ))
        ≤ ∑ _k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ),
            ((r : ℝ) + 1) / (((2 ^ r : ℕ) : ℝ) * ((2 ^ (r / 4) : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hlo, hhi⟩
          have hlog : Nat.log 2 k = r := by
            apply le_antisymm
            · have hk0 : k ≠ 0 := by have := Nat.one_le_pow r 2 (by norm_num); omega
              have hlt := Nat.log_lt_of_lt_pow hk0 hhi
              omega
            · exact Nat.le_log_of_pow_le (by norm_num) hlo
          have he_ge : 2 ^ (r / 4) ≤ eParam k := by
            unfold eParam
            have hpow : (2 ^ (r / 4)) ^ 4 ≤ k := by
              calc (2 ^ (r / 4)) ^ 4 = 2 ^ (4 * (r / 4)) := by rw [← pow_mul, mul_comm]
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
                _ ≤ k := hlo
            have h1 : (2 ^ (r / 4)) ^ 2 ≤ Nat.sqrt k :=
              Nat.le_sqrt.mpr (by calc (2 ^ (r / 4)) ^ 2 * (2 ^ (r / 4)) ^ 2 = (2 ^ (r / 4)) ^ 4 := by ring
                _ ≤ k := hpow)
            exact Nat.le_sqrt.mpr (by simpa [sq] using h1)
          rw [hlog]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul (Nat.cast_le.mpr hlo) (Nat.cast_le.mpr he_ge) (by positivity) (by positivity)
      _ = ((Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ)).card : ℝ) *
            (((r : ℝ) + 1) / (((2 ^ r : ℕ) : ℝ) * ((2 ^ (r / 4) : ℕ) : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((r : ℝ) + 1) / (2 : ℝ) ^ (r / 4) := by
          rw [Nat.card_Ico, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega]
          push_cast
          have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
          have hpos2 : (2 : ℝ) ^ (r / 4) ≠ 0 := by positivity
          field_simp [hpos, hpos2]
  have hr_sub : Finset.range R ⊆
      (Finset.range R).biUnion (fun u => Finset.Ico (4 * u : ℕ) (4 * u + 4 : ℕ)) := by
    intro r hr
    rw [Finset.mem_biUnion]
    refine ⟨r / 4, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), ?_⟩
    rw [Finset.mem_Ico]; omega
  calc ∑ k ∈ Finset.Icc (1 : ℕ) U, ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ))
      ≤ ∑ k ∈ (Finset.range R).biUnion (fun r => Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ)),
          ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ r ∈ Finset.range R, ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ),
          ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ)) :=
        sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ r ∈ Finset.range R, ((r : ℝ) + 1) / (2 : ℝ) ^ (r / 4) :=
        Finset.sum_le_sum (fun r _ => hr_block r)
    _ ≤ ∑ r ∈ (Finset.range R).biUnion (fun u => Finset.Ico (4 * u : ℕ) (4 * u + 4 : ℕ)),
          ((r : ℝ) + 1) / (2 : ℝ) ^ (r / 4) :=
        Finset.sum_le_sum_of_subset_of_nonneg hr_sub (fun _ _ _ => by positivity)
    _ ≤ ∑ u ∈ Finset.range R, ∑ r ∈ Finset.Ico (4 * u : ℕ) (4 * u + 4 : ℕ),
          ((r : ℝ) + 1) / (2 : ℝ) ^ (r / 4) :=
        sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ u ∈ Finset.range R, 16 * (((u : ℝ) + 1) / (2 : ℝ) ^ u) := by
        apply Finset.sum_le_sum
        intro u _
        calc ∑ r ∈ Finset.Ico (4 * u : ℕ) (4 * u + 4 : ℕ), ((r : ℝ) + 1) / (2 : ℝ) ^ (r / 4)
            ≤ ∑ _r ∈ Finset.Ico (4 * u : ℕ) (4 * u + 4 : ℕ),
                (4 * ((u : ℝ) + 1)) / (2 : ℝ) ^ u := by
              apply Finset.sum_le_sum
              intro r hr
              rcases Finset.mem_Ico.mp hr with ⟨hlo, hhi⟩
              have hdiv : r / 4 = u := by omega
              rw [hdiv]
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hr_le : r + 1 ≤ 4 * (u + 1) := by omega
              have hr_leR : (r : ℝ) + 1 ≤ 4 * ((u : ℝ) + 1) := by exact_mod_cast hr_le
              exact hr_leR
          _ = 16 * (((u : ℝ) + 1) / (2 : ℝ) ^ u) := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]; ring
    _ = 16 * ∑ u ∈ Finset.range R, ((u : ℝ) + 1) / (2 : ℝ) ^ u := (Finset.mul_sum ..).symm
    _ ≤ 16 * 4 := mul_le_mul_of_nonneg_left (finset_sum_lin_div_two_pow_le R) (by norm_num)
    _ = 64 := by norm_num

lemma card_Ioc_div_bound {N a d : ℕ} (ha : a < N) (hd : 1 ≤ d) (hdN : d ≤ N) :
    ((Finset.Icc ((N - a) / d + 1) ((2 * N - a) / d)).card : ℝ) ≤ 2 * (N : ℝ) / (d : ℝ) := by
  by_cases hle : (N - a) / d + 1 ≤ (2 * N - a) / d
  · have hcard : (Finset.Icc ((N - a) / d + 1) ((2 * N - a) / d)).card =
        (2 * N - a) / d - (N - a) / d := by
      rw [Nat.card_Icc]; omega
    rw [hcard]
    have hmul_hi : d * ((2 * N - a) / d) ≤ 2 * N - a := Nat.mul_div_le _ _
    have hmul_lo : N - a < d * ((N - a) / d + 1) := Nat.lt_mul_div_succ _ (by omega)
    have hdiff_nat : d * ((2 * N - a) / d - (N - a) / d) ≤ N + d := by
      have h1 : d * ((2 * N - a) / d - (N - a) / d) + d * ((N - a) / d) = d * ((2 * N - a) / d) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : d * ((N - a) / d + 1) = d * ((N - a) / d) + d := by ring
      omega
    have hdiff_R : (d : ℝ) * (((2 * N - a) / d - (N - a) / d : ℕ) : ℝ) ≤ (N : ℝ) + (d : ℝ) := by
      exact_mod_cast hdiff_nat
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdN_R : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    rw [le_div_iff₀ hd_pos]
    linarith
  · have hemp : Finset.Icc ((N - a) / d + 1) ((2 * N - a) / d) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

lemma card_Ioc_filter_dvd_le {N a d : ℕ} (ha : a < N) (hd : 1 ≤ d) (P : ℕ → Prop) :
    ((Finset.Ioc N (2 * N)).filter (fun n => d ∣ n - a ∧ P ((n - a) / d))).card ≤
      ((Finset.Icc ((N - a) / d + 1) ((2 * N - a) / d)).filter P).card := by
  refine Finset.card_le_card_of_injOn (fun n => (n - a) / d) ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIoc, hdvd, hP⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hN_lt, h_le_2N⟩
    have hmul : d * ((n - a) / d) = n - a := Nat.mul_div_cancel' hdvd
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    dsimp only
    refine ⟨⟨?_, ?_⟩, hP⟩
    · by_contra hlt
      have hle : (n - a) / d ≤ (N - a) / d := by omega
      have h1 : d * ((n - a) / d) ≤ d * ((N - a) / d) := Nat.mul_le_mul_left d hle
      have h2 : d * ((N - a) / d) ≤ N - a := Nat.mul_div_le _ _
      omega
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmul]; omega)
  · intro n₁ hn₁ n₂ hn₂ heq
    rcases Finset.mem_filter.mp hn₁ with ⟨hIoc1, hdvd1, _⟩
    rcases Finset.mem_filter.mp hn₂ with ⟨hIoc2, hdvd2, _⟩
    have h1 := (Finset.mem_Ioc.mp hIoc1).1
    have h2 := (Finset.mem_Ioc.mp hIoc2).1
    have hm1 : d * ((n₁ - a) / d) = n₁ - a := Nat.mul_div_cancel' hdvd1
    have hm2 : d * ((n₂ - a) / d) = n₂ - a := Nat.mul_div_cancel' hdvd2
    dsimp only at heq
    rw [heq] at hm1
    omega

lemma subcase1_deterministic {n a p q M Y : ℕ}
    (ha : a ∈ greedySet n) (_hp : p.Prime) (hq : q.Prime)
    (hdvd : p * q ∣ n - a) (hMq_a : M * q ≤ a) (hMq_Y : M * q ≤ Y) :
    ∀ t ∈ Finset.range M, ∃ r ∈ primesUpTo Y,
      r ∣ p * ((n - a) / (p * q)) + (a / q + 1 - M) + t := by
  intro t ht
  rw [Finset.mem_range] at ht
  by_contra hno
  have hall : ∀ r ∈ primesUpTo Y, ¬ r ∣ p * ((n - a) / (p * q)) + (a / q + 1 - M) + t := by
    intro r hr hrdvd
    exact hno ⟨r, hr, hrdvd⟩
  have ha_lt_n : a < n := Finset.mem_range.mp ((greedySet_spec n).1 ha)
  set K := a / q
  set r₀ := HMod.hMod a q
  set t₀ := K + 1 - M
  set m := (n - a) / (p * q)
  set j := M - 1 - t
  set b := j * q + r₀
  have hq_pos : 0 < q := hq.pos
  have hMK : M ≤ K := (Nat.le_div_iff_mul_le hq_pos).mpr hMq_a
  have hr₀_lt : r₀ < q := Nat.mod_lt a hq_pos
  have ha_eq : K * q + r₀ = a := by
    dsimp only [K, r₀]
    rw [mul_comm]
    exact Nat.div_add_mod a q
  have hj_lt_M : j < M := by omega
  have hb_lt_a : b < a := by
    have hjK : j < K := lt_of_lt_of_le hj_lt_M hMK
    have h1 : (j + 1) * q ≤ K * q := Nat.mul_le_mul_right q hjK
    dsimp only [b]; nlinarith
  have hb_lt_Y : b < Y := by
    have h1 : (j + 1) * q ≤ M * q := Nat.mul_le_mul_right q hj_lt_M
    dsimp only [b]; nlinarith
  have hb_lt_n : b < n := lt_trans hb_lt_a ha_lt_n
  have hsub_ab : a - b = q * (t₀ + t) := by
    have hK_eq : j + (t₀ + t) = K := by omega
    have h1 : b + q * (t₀ + t) = a := by
      dsimp only [b]
      calc j * q + r₀ + q * (t₀ + t) = (j + (t₀ + t)) * q + r₀ := by ring
        _ = K * q + r₀ := by rw [hK_eq]
        _ = a := ha_eq
    omega
  have hna_eq : n - a = p * q * m := (Nat.mul_div_cancel' hdvd).symm
  have hnb_eq : n - b = q * (p * m + t₀ + t) := by
    have h1 : n - b = (n - a) + (a - b) := by omega
    rw [h1, hna_eq, hsub_ab]
    ring
  have hb_mem : b ∈ greedySet n := by
    rw [(greedySet_spec n).2 b hb_lt_n]
    intro c hc hcb
    by_contra hncop
    have hgcd : Nat.gcd (n - b) (n - c) ≠ 1 := hncop
    rcases Nat.exists_prime_and_dvd hgcd with ⟨r, hr, hrgcd⟩
    have hr_nb : r ∣ n - b := dvd_trans hrgcd (Nat.gcd_dvd_left _ _)
    have hr_nc : r ∣ n - c := dvd_trans hrgcd (Nat.gcd_dvd_right _ _)
    by_cases hrq : r = q
    · subst hrq
      have hq_na : r ∣ n - a := dvd_trans (dvd_mul_left r p) hdvd
      have hcop := greedySet_coprime ha hc (by omega : a ≠ c)
      have h1 : r ∣ Nat.gcd (n - a) (n - c) := Nat.dvd_gcd hq_na hr_nc
      rw [hcop] at h1
      exact hr.not_dvd_one h1
    · rw [hnb_eq] at hr_nb
      have hr_fac : r ∣ p * m + t₀ + t := by
        rcases hr.dvd_mul.mp hr_nb with h1 | h2
        · exfalso
          rcases hq.eq_one_or_self_of_dvd r h1 with h1' | h2'
          · exact hr.ne_one h1'
          · exact hrq h2'
        · exact h2
      have hbc_eq : n - c = (n - b) + (b - c) := by omega
      have hr_bc : r ∣ b - c := by
        have hr_nb' : r ∣ n - b := by rw [hnb_eq]; exact dvd_mul_of_dvd_right hr_fac q
        rw [hbc_eq] at hr_nc
        exact (Nat.dvd_add_right hr_nb').mp hr_nc
      have hr_le_Y : r ≤ Y := by
        have h1 : r ≤ b - c := Nat.le_of_dvd (by omega) hr_bc
        omega
      exact hall r (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hr_le_Y, hr⟩) hr_fac
  have hcop_ab : Nat.Coprime (n - a) (n - b) := greedySet_coprime ha hb_mem (ne_of_gt hb_lt_a)
  have hq_na : q ∣ n - a := dvd_trans (dvd_mul_left q p) hdvd
  have hq_nb : q ∣ n - b := by rw [hnb_eq]; exact dvd_mul_right q _
  have hq_gcd : q ∣ Nat.gcd (n - a) (n - b) := Nat.dvd_gcd hq_na hq_nb
  rw [hcop_ab] at hq_gcd
  exact hq.not_dvd_one hq_gcd

lemma subcase2_count_bound {N k p a : ℕ} (hk : K0 ≤ k)
    (hp : p.Prime) (hp_lo : 2 ^ k < p) (hp_sq : p ^ 2 ≤ 2 * N)
    (ha_hi : a < p * (k + 1)) :
    (((Finset.Ioc N (2 * N)).filter
        (fun n => p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p)).card : ℝ) ≤
      7 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ)) := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  have hsq := eParam_sq_bound hk
  have hk_lt_z : k < zParam k := k_lt_zParam hk
  have ha_lt_N : a < N := by
    have h2k : 2 * (k + 1) ≤ 2 ^ k := by
      have h1 : k + 1 ≤ 2 ^ eParam k := hk_lt_z
      have h2 : 2 * 2 ^ eParam k ≤ 2 ^ k := by
        rw [mul_comm, ← pow_succ]
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith
      omega
    have h3 : 2 * (p * (k + 1)) ≤ p ^ 2 := by
      have : 2 * (k + 1) ≤ p := le_trans h2k (le_of_lt hp_lo)
      nlinarith
    omega
  have hp_le_N : p ≤ N := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  set P := primesUpTo (zParam k)
  set s := sParam k
  set D := P.powerset.filter (fun T => T.card ≤ 2 * s)
  set m_lo := (N - a) / p + 1
  set m_hi := (2 * N - a) / p
  set Im := Finset.Icc m_lo m_hi
  set L := Im.card
  set H := ∑ q ∈ P, (1 : ℝ) / (q : ℝ)
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hcard_le : (((Finset.Ioc N (2 * N)).filter
        (fun n => p ∣ n - a ∧ ∀ q ∈ P, ¬ q ∣ (n - a) / p)).card : ℝ) ≤
      ((Im.filter (fun m => ∀ q ∈ P, ¬ q ∣ m)).card : ℝ) := by
    have hnat : ((Finset.Ioc N (2 * N)).filter
          (fun n => p ∣ n - a ∧ ∀ q ∈ P, ¬ q ∣ (n - a) / p)).card ≤
        (Im.filter (fun m => ∀ q ∈ P, ¬ q ∣ m)).card := by
      convert card_Ioc_filter_dvd_le ha_lt_N hp.one_le (fun m => ∀ q ∈ P, ¬ q ∣ m)
    exact_mod_cast hnat
  have hbrun : ((Im.filter (fun m => ∀ q ∈ P, ¬ q ∣ m)).card : ℝ) ≤
      (L : ℝ) * (∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ)) + (D.card : ℝ) := by
    calc ((Im.filter (fun m => ∀ q ∈ P, ¬ q ∣ m)).card : ℝ)
        = ∑ m ∈ Im, if ∀ q ∈ P, ¬ q ∣ m then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
      _ ≤ ∑ m ∈ Im, ∑ T ∈ D, (-1 : ℝ) ^ T.card * (if setProd T ∣ m then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun m _ => brun_indicator_upper P hP_prime s m)
      _ = ∑ T ∈ D, (-1 : ℝ) ^ T.card * ((Im.filter (fun m => setProd T ∣ m)).card : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro T _
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ ≤ ∑ T ∈ D, ((-1 : ℝ) ^ T.card * ((L : ℝ) / (setProd T : ℝ)) + 1) := by
          apply Finset.sum_le_sum; intro T hT
          have hT_prime : ∀ r ∈ T, r.Prime := fun r hr =>
            hP_prime r (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hr)
          have hd_pos : 1 ≤ setProd T := setProd_pos (fun r hr => (hT_prime r hr).one_le)
          have hbd := card_Icc_linear_div_bound (p := 1) (c := 0) hd_pos (Nat.coprime_one_right _) m_lo m_hi
          simp only [one_mul, add_zero] at hbd
          have hdiff : (-1 : ℝ) ^ T.card * (((Im.filter (fun m => setProd T ∣ m)).card : ℝ) -
              (L : ℝ) / (setProd T : ℝ)) ≤ 1 := by
            calc (-1 : ℝ) ^ T.card * (((Im.filter (fun m => setProd T ∣ m)).card : ℝ) -
                    (L : ℝ) / (setProd T : ℝ))
                ≤ |(-1 : ℝ) ^ T.card * (((Im.filter (fun m => setProd T ∣ m)).card : ℝ) -
                    (L : ℝ) / (setProd T : ℝ))| := le_abs_self _
              _ = |((Im.filter (fun m => setProd T ∣ m)).card : ℝ) - (L : ℝ) / (setProd T : ℝ)| := by
                  rw [abs_mul, abs_pow]; simp
              _ ≤ 1 := hbd
          linarith
      _ = (L : ℝ) * (∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ)) + (D.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro T _; ring
  have hmain_le : ∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ) ≤ 3 / (eParam k : ℝ) := by
    have hsplit : ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / (setProd T : ℝ) =
        (∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ)) +
        ∑ T ∈ P.powerset.filter (fun T => 2 * s < T.card), (-1 : ℝ) ^ T.card / (setProd T : ℝ) := by
      have hunion : P.powerset = D ∪ P.powerset.filter (fun T => 2 * s < T.card) := by
        ext T; simp only [D, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hT; by_cases h : T.card ≤ 2 * s
          · exact Or.inl ⟨hT, h⟩
          · exact Or.inr ⟨hT, by omega⟩
        · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
      have hdisj : Disjoint D (P.powerset.filter (fun T => 2 * s < T.card)) := by
        rw [Finset.disjoint_left]; intro T h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    have htail_abs : -(∑ T ∈ P.powerset.filter (fun T => 2 * s < T.card),
          (-1 : ℝ) ^ T.card / (setProd T : ℝ)) ≤
        ∑ T ∈ P.powerset.filter (fun T => 2 * s < T.card), (1 : ℝ) / (setProd T : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro T _
      calc -((-1 : ℝ) ^ T.card / (setProd T : ℝ))
          ≤ |-((-1 : ℝ) ^ T.card / (setProd T : ℝ))| := le_abs_self _
        _ = (1 : ℝ) / (setProd T : ℝ) := by
            rw [abs_neg, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_nonneg (Nat.cast_nonneg _)]
    have h9H : 9 * H ≤ ((2 * s : ℕ) : ℝ) := by
      have hH_le : H ≤ 2 * (Nat.log 2 k : ℝ) + 3 := prime_recip_sum_zParam_le hk
      have hs_eq : ((2 * s : ℕ) : ℝ) = 30 * ((Nat.log 2 k : ℝ) + 1) := by
        dsimp only [s, sParam]; push_cast; ring
      linarith
    have htail : ∑ T ∈ P.powerset.filter (fun T => 2 * s < T.card), (1 : ℝ) / (setProd T : ℝ) ≤
        (1 / 2 : ℝ) * Real.exp (-2 * H) :=
      powerset_tail_bound P (fun r hr => (hP_prime r hr).one_le) (2 * s) h9H
    have hexp_le : Real.exp (-2 * H) ≤ ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ)) :=
      prod_one_sub_ge_exp_neg_two_sum P hP_prime
    have hprod_le : ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ)) ≤ 2 / (eParam k : ℝ) :=
      prod_one_sub_inv_prime_le (eParam k) (by omega)
    have hprod_eq := prod_one_sub_eq_powerset_sum P
    have h3e : 2 / (eParam k : ℝ) + (1 / 2 : ℝ) * (2 / (eParam k : ℝ)) = 3 / (eParam k : ℝ) := by ring
    linarith
  have hL_le : (L : ℝ) ≤ 2 * (N : ℝ) / (p : ℝ) := card_Ioc_div_bound ha_lt_N hp.one_le hp_le_N
  have hD_le : (D.card : ℝ) ≤ (N : ℝ) / ((p : ℝ) * (eParam k : ℝ)) := by
    have hsub : D ⊆ (primesUpTo (YParam k)).powerset.filter (fun T => T.card ≤ 2 * s) := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTP, hcard⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩
      intro r hr
      have hrP := Finset.mem_powerset.mp hTP hr
      rcases Finset.mem_filter.mp hrP with ⟨hIic, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hIic) (zParam_le_YParam hk)), hpr⟩
    have h2s : 2 * s ≤ 31 * eParam k := by
      have hlog := log2_k_succ_le_eParam hk
      dsimp only [s, sParam]; omega
    have hD_pow : (D.card : ℝ) ≤ (2 : ℝ) ^ (837 * (eParam k) ^ 2) := by
      calc (D.card : ℝ)
          ≤ (((primesUpTo (YParam k)).powerset.filter (fun T => T.card ≤ 2 * s)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ (2 : ℝ) ^ (837 * (eParam k) ^ 2) := card_D_le_pow hk h2s
    have hDe_le_p2 : (D.card : ℝ) * (eParam k : ℝ) ≤ (p : ℝ) / 2 := by
      have he_pow : (eParam k : ℝ) ≤ (2 : ℝ) ^ (eParam k) := by
        have h1 : eParam k ≤ 2 ^ eParam k := le_of_lt Nat.lt_two_pow_self
        exact_mod_cast h1
      have hexp_nat : 837 * (eParam k) ^ 2 + eParam k + 1 ≤ k := by nlinarith
      have hpow_le : (2 : ℝ) ^ (837 * (eParam k) ^ 2 + eParam k + 1) ≤ (p : ℝ) := by
        have h1 : 2 ^ (837 * (eParam k) ^ 2 + eParam k + 1) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) hexp_nat
        have h2 : 2 ^ (837 * (eParam k) ^ 2 + eParam k + 1) ≤ p := le_trans h1 (le_of_lt hp_lo)
        exact_mod_cast h2
      have hmul : (D.card : ℝ) * (eParam k : ℝ) * 2 ≤ (2 : ℝ) ^ (837 * (eParam k) ^ 2 + eParam k + 1) := by
        calc (D.card : ℝ) * (eParam k : ℝ) * 2
            ≤ (2 : ℝ) ^ (837 * (eParam k) ^ 2) * (2 : ℝ) ^ (eParam k) * 2 := by
              have : (D.card : ℝ) * (eParam k : ℝ) ≤ (2 : ℝ) ^ (837 * (eParam k) ^ 2) * (2 : ℝ) ^ (eParam k) :=
                mul_le_mul hD_pow he_pow (Nat.cast_nonneg _) (by positivity)
              linarith
          _ = (2 : ℝ) ^ (837 * (eParam k) ^ 2 + eParam k + 1) := by
              rw [pow_add, pow_add, pow_one]
      linarith
    have hp_sq_R : (p : ℝ) * (p : ℝ) ≤ 2 * (N : ℝ) := by
      have : p * p ≤ 2 * N := by simpa [sq] using hp_sq
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have he_pos : (0 : ℝ) < (eParam k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ (mul_pos hp_pos he_pos)]
    nlinarith
  have hmain_pos : (0 : ℝ) ≤ 3 / (eParam k : ℝ) := by positivity
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hprod_bound : (L : ℝ) * (∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ)) ≤
      6 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ)) := by
    calc (L : ℝ) * (∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ))
        ≤ (L : ℝ) * (3 / (eParam k : ℝ)) := mul_le_mul_of_nonneg_left hmain_le hL_nn
      _ ≤ (2 * (N : ℝ) / (p : ℝ)) * (3 / (eParam k : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_le hmain_pos
      _ = 6 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ)) := by ring
  calc (((Finset.Ioc N (2 * N)).filter
          (fun n => p ∣ n - a ∧ ∀ q ∈ P, ¬ q ∣ (n - a) / p)).card : ℝ)
      ≤ 6 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ)) + (N : ℝ) / ((p : ℝ) * (eParam k : ℝ)) := by linarith
    _ = 7 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ)) := by ring

lemma second_moment_div_helper {B L M W H D : ℝ}
    (hB : 0 ≤ B) (hM : 0 < M) (hW : (1 / 2 : ℝ) * Real.exp (-2 * H) ≤ W)
    (h2nd : B * (M * W) ^ 2 ≤ L * M * Real.exp (3 * H) + 3 * M ^ 2 * D ^ 2) :
    B ≤ 4 * L * Real.exp (7 * H) / M + 12 * D ^ 2 * Real.exp (4 * H) := by
  have hW_sq : (1 / 4 : ℝ) * Real.exp (-4 * H) ≤ W ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * Real.exp (-2 * H)) ^ 2 ≤ W ^ 2 :=
      pow_le_pow_left₀ (by positivity) hW 2
    have h2 : ((1 / 2 : ℝ) * Real.exp (-2 * H)) ^ 2 = (1 / 4 : ℝ) * Real.exp (-4 * H) := by
      rw [mul_pow, show (-4 * H : ℝ) = (-2 * H) + (-2 * H) by ring, Real.exp_add]; ring
    linarith
  have hmul_le : B * ((1 / 4 : ℝ) * M ^ 2 * Real.exp (-4 * H)) ≤
      L * M * Real.exp (3 * H) + 3 * M ^ 2 * D ^ 2 := by
    have h1 : (1 / 4 : ℝ) * M ^ 2 * Real.exp (-4 * H) ≤ (M * W) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg M]
    exact le_trans (mul_le_mul_of_nonneg_left h1 hB) h2nd
  have hscale_pos : (0 : ℝ) < 4 * Real.exp (4 * H) / M ^ 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hmul_le (le_of_lt hscale_pos)
  have hMne : M ≠ 0 := ne_of_gt hM
  have hexp0 : Real.exp (-4 * H) * Real.exp (4 * H) = 1 := by rw [← Real.exp_add]; simp
  have hexp7 : Real.exp (3 * H) * Real.exp (4 * H) = Real.exp (7 * H) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlhs : B * ((1 / 4 : ℝ) * M ^ 2 * Real.exp (-4 * H)) * (4 * Real.exp (4 * H) / M ^ 2) = B := by
    calc B * ((1 / 4 : ℝ) * M ^ 2 * Real.exp (-4 * H)) * (4 * Real.exp (4 * H) / M ^ 2)
        = B * (Real.exp (-4 * H) * Real.exp (4 * H)) * (M ^ 2 / M ^ 2) := by ring
      _ = B := by rw [hexp0, div_self (pow_ne_zero 2 hMne), mul_one, mul_one]
  have hrhs1 : L * M * Real.exp (3 * H) * (4 * Real.exp (4 * H) / M ^ 2) =
      4 * L * Real.exp (7 * H) / M := by
    calc L * M * Real.exp (3 * H) * (4 * Real.exp (4 * H) / M ^ 2)
        = (4 * L * (Real.exp (3 * H) * Real.exp (4 * H)) / M) * (M / M) := by ring
      _ = 4 * L * Real.exp (7 * H) / M := by rw [hexp7, div_self hMne, mul_one]
  have hrhs2 : 3 * M ^ 2 * D ^ 2 * (4 * Real.exp (4 * H) / M ^ 2) =
      12 * D ^ 2 * Real.exp (4 * H) := by
    calc 3 * M ^ 2 * D ^ 2 * (4 * Real.exp (4 * H) / M ^ 2)
        = 12 * D ^ 2 * Real.exp (4 * H) * (M ^ 2 / M ^ 2) := by ring
      _ = 12 * D ^ 2 * Real.exp (4 * H) := by rw [div_self (pow_ne_zero 2 hMne), mul_one]
  linarith

lemma subcase1_count_bound {N k p q a : ℕ} (hk : K0 ≤ k)
    (hp : p.Prime) (hp_lo : 2 ^ k < p) (hp_sq : p ^ 2 ≤ 2 * N)
    (hq : q ∈ primesUpTo (zParam k))
    (ha_lo : p ≤ a) (ha_hi : a < p * (k + 1)) :
    (((Finset.Ioc N (2 * N)).filter (fun n => a ∈ greedySet n ∧ p * q ∣ n - a)).card : ℝ) ≤
      (8 * Real.exp 21 + 1) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4) := by
  have he : 60 ≤ eParam k := eParam_ge_60 hk
  have hsq := eParam_sq_bound hk
  have hk_lt_z : k < zParam k := k_lt_zParam hk
  have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
  have hq_le_z : q ≤ zParam k := Finset.mem_Iic.mp (Finset.mem_filter.mp hq).1
  have hY_lt_p : YParam k < p := lt_trans (YParam_lt_two_pow_k hk) hp_lo
  have hMq_Y : MParam k * q ≤ YParam k := by
    unfold YParam
    have h1 : MParam k * q ≤ MParam k * zParam k := Nat.mul_le_mul_left _ hq_le_z
    have h2 : MParam k * zParam k ≤ 2 * MParam k * zParam k := by nlinarith
    exact le_trans h1 h2
  have hMq_a : MParam k * q ≤ a := le_trans hMq_Y (le_trans (le_of_lt hY_lt_p) ha_lo)
  have ha_lt_N : a < N := by
    have h2k : 2 * (k + 1) ≤ 2 ^ k := by
      have h1 : k + 1 ≤ 2 ^ eParam k := hk_lt_z
      have h2 : 2 * 2 ^ eParam k ≤ 2 ^ k := by
        rw [mul_comm, ← pow_succ]
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith
      omega
    have h3 : 2 * (p * (k + 1)) ≤ p ^ 2 := by
      have : 2 * (k + 1) ≤ p := le_trans h2k (le_of_lt hp_lo)
      nlinarith
    omega
  have hpq_le_N : p * q ≤ N := by
    have h2q : 2 * q ≤ p := by
      have h1 : 2 * zParam k ≤ 2 ^ k := by
        unfold zParam
        rw [mul_comm, ← pow_succ]
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith
      omega
    have h2pq : 2 * (p * q) ≤ p ^ 2 := by nlinarith
    omega
  set P := primesUpTo (YParam k)
  set s := sParam k
  set M := MParam k
  set t₀ := a / q + 1 - M
  set D := P.powerset.filter (fun T => T.card ≤ 2 * s + 1)
  set W := ∑ T ∈ D, (-1 : ℝ) ^ T.card / (setProd T : ℝ)
  set m_lo := (N - a) / (p * q) + 1
  set m_hi := (2 * N - a) / (p * q)
  set Im := Finset.Icc m_lo m_hi
  set L := Im.card
  set H := ∑ r ∈ P, (1 : ℝ) / (r : ℝ)
  have hP_prime : ∀ r ∈ P, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hW_lower : (1 / 2 : ℝ) * Real.exp (-2 * H) ≤ W := by
    have hsplit : ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / (setProd T : ℝ) =
        W + ∑ T ∈ P.powerset.filter (fun T => 2 * s + 1 < T.card),
              (-1 : ℝ) ^ T.card / (setProd T : ℝ) := by
      have hunion : P.powerset = D ∪ P.powerset.filter (fun T => 2 * s + 1 < T.card) := by
        ext T; simp only [D, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hT; by_cases h : T.card ≤ 2 * s + 1
          · exact Or.inl ⟨hT, h⟩
          · exact Or.inr ⟨hT, by omega⟩
        · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
      have hdisj : Disjoint D (P.powerset.filter (fun T => 2 * s + 1 < T.card)) := by
        rw [Finset.disjoint_left]; intro T h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    have htail_le : ∑ T ∈ P.powerset.filter (fun T => 2 * s + 1 < T.card),
          (-1 : ℝ) ^ T.card / (setProd T : ℝ) ≤
        ∑ T ∈ P.powerset.filter (fun T => 2 * s + 1 < T.card), (1 : ℝ) / (setProd T : ℝ) := by
      apply Finset.sum_le_sum; intro T _
      calc (-1 : ℝ) ^ T.card / (setProd T : ℝ)
          ≤ |(-1 : ℝ) ^ T.card / (setProd T : ℝ)| := le_abs_self _
        _ = (1 : ℝ) / (setProd T : ℝ) := by
            rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    have h9H : 9 * H ≤ ((2 * s + 1 : ℕ) : ℝ) := by
      have hH_le : H ≤ 2 * (Nat.log 2 k : ℝ) + 3 := prime_recip_sum_YParam_le hk
      have hs_eq : ((2 * s + 1 : ℕ) : ℝ) = 30 * ((Nat.log 2 k : ℝ) + 1) + 1 := by
        dsimp only [s, sParam]; push_cast; ring
      linarith
    have htail : ∑ T ∈ P.powerset.filter (fun T => 2 * s + 1 < T.card), (1 : ℝ) / (setProd T : ℝ) ≤
        (1 / 2 : ℝ) * Real.exp (-2 * H) :=
      powerset_tail_bound P (fun r hr => (hP_prime r hr).one_le) (2 * s + 1) h9H
    have hexp_le : Real.exp (-2 * H) ≤ ∏ r ∈ P, (1 - (1 : ℝ) / (r : ℝ)) :=
      prod_one_sub_ge_exp_neg_two_sum P hP_prime
    have hprod_eq := prod_one_sub_eq_powerset_sum P
    linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lower
  have hcard_bad_le : (((Finset.Ioc N (2 * N)).filter
        (fun n => a ∈ greedySet n ∧ p * q ∣ n - a)).card : ℝ) ≤
      ((Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)).card : ℝ) := by
    have hsub : (Finset.Ioc N (2 * N)).filter (fun n => a ∈ greedySet n ∧ p * q ∣ n - a) ⊆
        (Finset.Ioc N (2 * N)).filter (fun n => p * q ∣ n - a ∧
          ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * ((n - a) / (p * q)) + t₀ + t) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIoc, ha_mem, hdvd⟩
      exact Finset.mem_filter.mpr ⟨hIoc, hdvd, subcase1_deterministic ha_mem hp hq_prime hdvd hMq_a hMq_Y⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.Ioc N (2 * N)).filter (fun n => p * q ∣ n - a ∧
          ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * ((n - a) / (p * q)) + t₀ + t)).card ≤
        (Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)).card := by
      convert card_Ioc_filter_dvd_le ha_lt_N (Nat.mul_pos hp.pos hq_prime.pos)
        (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)
    exact_mod_cast le_trans h1 h2
  have h2nd := brun_second_moment_bound (t₀ := t₀) (M := M) (s := s) (m_lo := m_lo) (m_hi := m_hi)
    hp hY_lt_p hW_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hk_pos : 0 < k := by unfold K0 at hk; omega
    have hM_nat : 0 < M := Nat.pow_pos hk_pos
    exact Nat.cast_pos.mpr hM_nat
  have hbad_div : ((Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)).card : ℝ) ≤
      4 * (L : ℝ) * Real.exp (7 * H) / (M : ℝ) + 12 * (D.card : ℝ) ^ 2 * Real.exp (4 * H) :=
    second_moment_div_helper (Nat.cast_nonneg _) hM_pos hW_lower h2nd
  have hterm1 : 4 * (L : ℝ) * Real.exp (7 * H) / (M : ℝ) ≤
      (8 * Real.exp 21) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4) := by
    have hL_le : (L : ℝ) ≤ 2 * (N : ℝ) / ((p * q : ℕ) : ℝ) :=
      card_Ioc_div_bound ha_lt_N (Nat.mul_pos hp.pos hq_prime.pos) hpq_le_N
    have hexp7 : Real.exp (7 * H) ≤ Real.exp 21 * (k : ℝ) ^ 21 := exp_seven_H_le hk
    have hM_eq : (M : ℝ) = (k : ℝ) ^ 25 := by dsimp only [M, MParam]; push_cast; rfl
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by unfold K0 at hk; omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
    calc 4 * (L : ℝ) * Real.exp (7 * H) / (M : ℝ)
        ≤ 4 * (2 * (N : ℝ) / ((p * q : ℕ) : ℝ)) * (Real.exp 21 * (k : ℝ) ^ 21) / (k : ℝ) ^ 25 := by
          rw [hM_eq]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have h1 : 4 * (L : ℝ) ≤ 4 * (2 * (N : ℝ) / ((p * q : ℕ) : ℝ)) := by linarith
          exact mul_le_mul h1 hexp7 (by positivity) (by positivity)
      _ = (8 * Real.exp 21) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4) := by
          push_cast
          have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
          have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
          field_simp [hkne, hpne, hqne]
          ring
  have hterm2 : 12 * (D.card : ℝ) ^ 2 * Real.exp (4 * H) ≤
      (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4) := by
    have h2s1 : 2 * s + 1 ≤ 31 * eParam k := by
      have hlog := log2_k_succ_le_eParam hk
      dsimp only [s, sParam]; omega
    have hD_pow : (D.card : ℝ) ≤ (2 : ℝ) ^ (837 * (eParam k) ^ 2) := card_D_le_pow hk h2s1
    have hD_sq : (D.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (1674 * (eParam k) ^ 2) := by
      calc (D.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (837 * (eParam k) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hD_pow 2
        _ = (2 : ℝ) ^ (1674 * (eParam k) ^ 2) := by rw [← pow_mul]; congr 1; ring
    have hexp4 : Real.exp (4 * H) ≤ (2 : ℝ) ^ (16 * eParam k + 24) := by
      have hH_le : H ≤ 2 * (Nat.log 2 k : ℝ) + 3 := prime_recip_sum_YParam_le hk
      have hlog_le : (Nat.log 2 k : ℝ) ≤ (eParam k : ℝ) := by
        have := log2_k_succ_le_eParam hk; exact_mod_cast (by omega : Nat.log 2 k ≤ eParam k)
      have h4H : 4 * H ≤ ((8 * eParam k + 12 : ℕ) : ℝ) * (1 : ℝ) := by
        push_cast; linarith
      have hexp1 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
        have := Real.exp_one_lt_d9; norm_num; linarith
      calc Real.exp (4 * H) ≤ Real.exp (((8 * eParam k + 12 : ℕ) : ℝ) * (1 : ℝ)) :=
            Real.exp_le_exp.mpr h4H
        _ = (Real.exp 1) ^ (8 * eParam k + 12) := Real.exp_nat_mul 1 _
        _ ≤ ((2 : ℝ) ^ 2) ^ (8 * eParam k + 12) :=
            pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp1 _
        _ = (2 : ℝ) ^ (16 * eParam k + 24) := by rw [← pow_mul]; congr 1; ring
    have hq_pow : (q : ℝ) ≤ (2 : ℝ) ^ (eParam k) := by exact_mod_cast hq_le_z
    have hk_pow : (k : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * eParam k) := by
      have h1 : (k : ℝ) ≤ (2 : ℝ) ^ (eParam k) := by exact_mod_cast le_of_lt hk_lt_z
      calc (k : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (eParam k)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
        _ = (2 : ℝ) ^ (4 * eParam k) := by rw [← pow_mul, mul_comm]
    have hprod_le : 12 * (D.card : ℝ) ^ 2 * Real.exp (4 * H) * (q : ℝ) * (k : ℝ) ^ 4 * 2 ≤ (p : ℝ) := by
      have hexp_nat := eParam_subcase1_exp hk
      have h24 : (24 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      have hp_ge : (2 : ℝ) ^ (5 + 1674 * (eParam k) ^ 2 + (16 * eParam k + 24) + eParam k + 4 * eParam k) ≤ (p : ℝ) := by
        have h1 : 2 ^ (5 + 1674 * (eParam k) ^ 2 + (16 * eParam k + 24) + eParam k + 4 * eParam k) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) hexp_nat
        exact_mod_cast le_trans h1 (le_of_lt hp_lo)
      have h1 : 12 * (D.card : ℝ) ^ 2 * Real.exp (4 * H) * (q : ℝ) * (k : ℝ) ^ 4 * 2 =
          24 * ((D.card : ℝ) ^ 2 * Real.exp (4 * H) * (q : ℝ) * (k : ℝ) ^ 4) := by ring
      have h2 : (D.card : ℝ) ^ 2 * Real.exp (4 * H) ≤
          (2 : ℝ) ^ (1674 * (eParam k) ^ 2) * (2 : ℝ) ^ (16 * eParam k + 24) :=
        mul_le_mul hD_sq hexp4 (le_of_lt (Real.exp_pos _)) (by positivity)
      have h3 : (D.card : ℝ) ^ 2 * Real.exp (4 * H) * (q : ℝ) ≤
          (2 : ℝ) ^ (1674 * (eParam k) ^ 2) * (2 : ℝ) ^ (16 * eParam k + 24) * (2 : ℝ) ^ (eParam k) :=
        mul_le_mul h2 hq_pow (Nat.cast_nonneg _) (by positivity)
      have h4 : (D.card : ℝ) ^ 2 * Real.exp (4 * H) * (q : ℝ) * (k : ℝ) ^ 4 ≤
          (2 : ℝ) ^ (1674 * (eParam k) ^ 2) * (2 : ℝ) ^ (16 * eParam k + 24) * (2 : ℝ) ^ (eParam k) *
            (2 : ℝ) ^ (4 * eParam k) :=
        mul_le_mul h3 hk_pow (by positivity) (by positivity)
      have h5 : 24 * ((D.card : ℝ) ^ 2 * Real.exp (4 * H) * (q : ℝ) * (k : ℝ) ^ 4) ≤
          (2 : ℝ) ^ 5 * ((2 : ℝ) ^ (1674 * (eParam k) ^ 2) * (2 : ℝ) ^ (16 * eParam k + 24) *
            (2 : ℝ) ^ (eParam k) * (2 : ℝ) ^ (4 * eParam k)) :=
        mul_le_mul h24 h4 (by positivity) (by positivity)
      have h6 : (2 : ℝ) ^ 5 * ((2 : ℝ) ^ (1674 * (eParam k) ^ 2) * (2 : ℝ) ^ (16 * eParam k + 24) *
            (2 : ℝ) ^ (eParam k) * (2 : ℝ) ^ (4 * eParam k)) =
          (2 : ℝ) ^ (5 + 1674 * (eParam k) ^ 2 + (16 * eParam k + 24) + eParam k + 4 * eParam k) := by
        simp only [pow_add]; ring
      linarith only [h1, h5, h6, hp_ge]
    have hp_sq_R : (p : ℝ) * (p : ℝ) ≤ 2 * (N : ℝ) := by
      have : p * p ≤ 2 * N := by simpa [sq] using hp_sq
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by unfold K0 at hk; omega)
    rw [le_div_iff₀ (by positivity)]
    have hmul_p := mul_le_mul_of_nonneg_right hprod_le (le_of_lt hp_pos)
    linarith only [hmul_p, hp_sq_R]
  calc (((Finset.Ioc N (2 * N)).filter (fun n => a ∈ greedySet n ∧ p * q ∣ n - a)).card : ℝ)
      ≤ ((Im.filter (fun m => ∀ t ∈ Finset.range M, ∃ r ∈ P, r ∣ p * m + t₀ + t)).card : ℝ) := hcard_bad_le
    _ ≤ 4 * (L : ℝ) * Real.exp (7 * H) / (M : ℝ) + 12 * (D.card : ℝ) ^ 2 * Real.exp (4 * H) := hbad_div
    _ ≤ (8 * Real.exp 21) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4) +
          (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4) := add_le_add hterm1 hterm2
    _ = (8 * Real.exp 21 + 1) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4) := by ring

/-! ### Section 5C: Deterministic Parts, Averaging Over Dyadic Intervals, and Final Refutation -/

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

noncomputable def S_small (n : ℕ) : Finset ℕ := ((greedySet n).filter (smallPred n)).erase 0
noncomputable def S_high (n : ℕ) : Finset ℕ := (S_small n).filter (fun a => n / 2 ≤ a)
noncomputable def S_low (n : ℕ) : Finset ℕ := (S_small n).filter (fun a => a < n / 2)
noncomputable def S_large_a (n : ℕ) : Finset ℕ :=
  (S_low n).filter (fun a => Nat.minFac (n - a) * (Nat.log 2 (Nat.minFac (n - a)) + 1) ≤ a)
noncomputable def S_tiny_p (n : ℕ) : Finset ℕ :=
  (S_low n).filter (fun a => Nat.log 2 (Nat.minFac (n - a)) < K0)
noncomputable def S_main (n : ℕ) : Finset ℕ :=
  (S_low n).filter (fun a =>
    K0 ≤ Nat.log 2 (Nat.minFac (n - a)) ∧
    a < Nat.minFac (n - a) * (Nat.log 2 (Nat.minFac (n - a)) + 1))
noncomputable def S_main_II (n : ℕ) : Finset ℕ :=
  (S_main n).filter (fun a =>
    let p := Nat.minFac (n - a)
    ∀ q ∈ primesUpTo (zParam (Nat.log 2 p)), ¬ q ∣ (n - a) / p)
noncomputable def S_main_I (n : ℕ) : Finset ℕ :=
  (S_main n).filter (fun a =>
    let p := Nat.minFac (n - a)
    ∃ q ∈ primesUpTo (zParam (Nat.log 2 p)), q ∣ (n - a) / p)
def Pk (N k : ℕ) : Finset ℕ :=
  ((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).filter (fun p => p ^ 2 ≤ 2 * N)

lemma small_low_minFac_props {n a : ℕ} (ha : a ∈ S_low n) :
    let p := Nat.minFac (n - a)
    a ∈ greedySet n ∧ 1 ≤ a ∧ a < n / 2 ∧ p.Prime ∧ p ≤ a ∧ p ∣ n - a ∧ p ^ 2 ≤ n - a := by
  rcases Finset.mem_filter.mp ha with ⟨ha_small, ha_lt⟩
  rcases Finset.mem_erase.mp ha_small with ⟨ha_ne0, ha_filt⟩
  rcases Finset.mem_filter.mp ha_filt with ⟨ha_greedy, q, hq_prime, hq_le_a, hq_dvd⟩
  have ha_ge2 : 2 ≤ a := le_trans hq_prime.two_le hq_le_a
  have hna_gt_a : a < n - a := by omega
  have hna_ne1 : n - a ≠ 1 := by omega
  set p := Nat.minFac (n - a)
  have hp_prime : p.Prime := Nat.minFac_prime hna_ne1
  have hp_dvd : p ∣ n - a := Nat.minFac_dvd (n - a)
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd
  have hp_le_a : p ≤ a := le_trans hp_le_q hq_le_a
  have hp_sq : p ^ 2 ≤ n - a := by
    set m := (n - a) / p
    have hmul : p * m = n - a := Nat.mul_div_cancel' hp_dvd
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m ≤ 1 := by omega
      have : p * m ≤ p := by nlinarith
      omega
    have hm_ne1 : m ≠ 1 := by omega
    have hr_prime : (Nat.minFac m).Prime := Nat.minFac_prime hm_ne1
    have hr_dvd_m : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hr_dvd_na : Nat.minFac m ∣ n - a := dvd_trans hr_dvd_m ⟨p, by rw [mul_comm, hmul]⟩
    have hp_le_r : p ≤ Nat.minFac m := Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd_na
    have hr_le_m : Nat.minFac m ≤ m := Nat.le_of_dvd (by omega) hr_dvd_m
    have hp_le_m : p ≤ m := le_trans hp_le_r hr_le_m
    calc p ^ 2 = p * p := sq p
      _ ≤ p * m := Nat.mul_le_mul_left p hp_le_m
      _ = n - a := hmul
  exact ⟨ha_greedy, by omega, ha_lt, hp_prime, hp_le_a, hp_dvd, hp_sq⟩

lemma minFac_injOn_low (n : ℕ) :
    Set.InjOn (fun a => Nat.minFac (n - a)) (↑(S_low n) : Set ℕ) := by
  intro a₁ ha₁ a₂ ha₂ heq
  have h1 := small_low_minFac_props (Finset.mem_coe.mp ha₁)
  have h2 := small_low_minFac_props (Finset.mem_coe.mp ha₂)
  by_contra hne
  have hcop : Nat.Coprime (n - a₁) (n - a₂) := greedySet_coprime h1.1 h2.1 hne
  have hp1_prime : (Nat.minFac (n - a₁)).Prime := h1.2.2.2.1
  have hp1_dvd1 : Nat.minFac (n - a₁) ∣ n - a₁ := h1.2.2.2.2.2.1
  have hp1_dvd2 : Nat.minFac (n - a₁) ∣ n - a₂ := by dsimp only at heq; rw [heq]; exact h2.2.2.2.2.2.1
  have hgcd : Nat.minFac (n - a₁) ∣ Nat.gcd (n - a₁) (n - a₂) := Nat.dvd_gcd hp1_dvd1 hp1_dvd2
  rw [hcop] at hgcd
  exact hp1_prime.not_dvd_one hgcd

lemma sum_high_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ a ∈ S_high n, (1 : ℝ) / (a : ℝ) ≤ 2 := by
  have hsub : S_high n ⊆ Finset.Ico (n / 2) n := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_small, hge⟩
    have ha_greedy := (Finset.mem_filter.mp (Finset.mem_erase.mp ha_small).2).1
    have ha_lt := Finset.mem_range.mp ((greedySet_spec n).1 ha_greedy)
    exact Finset.mem_Ico.mpr ⟨hge, ha_lt⟩
  have hn2_pos : 1 ≤ n / 2 := by omega
  calc ∑ a ∈ S_high n, (1 : ℝ) / (a : ℝ)
      ≤ ∑ a ∈ Finset.Ico (n / 2) n, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ _a ∈ Finset.Ico (n / 2) n, (1 : ℝ) / ((n / 2 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (Finset.mem_Ico.mp ha).1)
    _ = ((n - n / 2 : ℕ) : ℝ) / ((n / 2 : ℕ) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, div_eq_mul_inv]
    _ ≤ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hnat : n - n / 2 ≤ 2 * (n / 2) := by omega
        exact_mod_cast hnat

lemma prime_odd_in_dyadic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let k := Nat.log 2 p
    1 ≤ k ∧ 2 ^ k < p ∧ p ≤ 2 ^ (k + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set k := Nat.log 2 p
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlo : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hhi : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hne : p ≠ 2 ^ k := by
    intro heq
    have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    rw [← heq] at h2dvd
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · exact hp2 h2.symm
  exact ⟨hk1, by omega, le_of_lt hhi⟩

lemma sum_large_a_le (n : ℕ) :
    ∑ a ∈ S_large_a n, (1 : ℝ) / (a : ℝ) ≤ 5 := by
  let g : ℕ → ℝ := fun p => (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))
  have h1 : ∑ a ∈ S_large_a n, (1 : ℝ) / (a : ℝ) ≤
      ∑ a ∈ S_large_a n, g (Nat.minFac (n - a)) := by
    apply Finset.sum_le_sum
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_low, ha_ge⟩
    have hpr := small_low_minFac_props ha_low
    have hp_pos : (0 : ℝ) < (Nat.minFac (n - a) : ℝ) := Nat.cast_pos.mpr hpr.2.2.2.1.pos
    dsimp only [g]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast ha_ge
  have hinj : Set.InjOn (fun a => Nat.minFac (n - a)) (↑(S_large_a n) : Set ℕ) :=
    (minFac_injOn_low n).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have h2 : ∑ a ∈ S_large_a n, g (Nat.minFac (n - a)) =
      ∑ p ∈ (S_large_a n).image (fun a => Nat.minFac (n - a)), g p :=
    (Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)).symm
  let U := Nat.log 2 n
  have hsub : (S_large_a n).image (fun a => Nat.minFac (n - a)) ⊆
      insert 2 ((Finset.Icc (1 : ℕ) U).biUnion
        (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have ha_low := (Finset.mem_filter.mp ha).1
    have hpr := small_low_minFac_props ha_low
    set q := Nat.minFac (n - a)
    have hq_prime : q.Prime := hpr.2.2.2.1
    have hq_le_n : q ≤ n := by
      have hsq := hpr.2.2.2.2.2.2
      have hq1 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
      exact le_trans hq1 (le_trans hsq (Nat.sub_le n a))
    by_cases hq2 : q = 2
    · exact Finset.mem_insert.mpr (Or.inl hq2)
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      have hdy := prime_odd_in_dyadic hq_prime hq2
      refine ⟨Nat.log 2 q, Finset.mem_Icc.mpr ⟨hdy.1, Nat.log_mono_right hq_le_n⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hdy.2.1, hdy.2.2⟩, hq_prime⟩
  calc ∑ a ∈ S_large_a n, (1 : ℝ) / (a : ℝ)
      ≤ ∑ p ∈ (S_large_a n).image (fun a => Nat.minFac (n - a)), g p := by linarith [h1, h2]
    _ ≤ ∑ p ∈ insert 2 ((Finset.Icc (1 : ℕ) U).biUnion
          (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)), g p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp only [g]; positivity)
    _ ≤ g 2 + ∑ p ∈ (Finset.Icc (1 : ℕ) U).biUnion
          (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), g p := by
        by_cases h2mem : 2 ∈ (Finset.Icc (1 : ℕ) U).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)
        · rw [Finset.insert_eq_of_mem h2mem]
          have : 0 ≤ g 2 := by dsimp only [g]; positivity
          linarith
        · rw [Finset.sum_insert h2mem]
    _ ≤ 1 + ∑ k ∈ Finset.Icc (1 : ℕ) U,
          ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, g p := by
        have hg2 : g 2 ≤ 1 := by
          dsimp only [g]
          have : (1 : ℝ) ≤ (2 : ℝ) * ((Nat.log 2 2 : ℝ) + 1) := by
            have : (0 : ℝ) ≤ (Nat.log 2 2 : ℝ) := Nat.cast_nonneg _
            linarith
          exact (div_le_one (by positivity)).mpr this
        have hbi := sum_biUnion_le_of_nonneg (Finset.Icc (1 : ℕ) U)
          (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) g
          (fun _ => by dsimp only [g]; positivity)
        linarith
    _ ≤ 1 + ∑ k ∈ Finset.Icc (1 : ℕ) U, 2 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        gcongr with k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        calc ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, g p
            ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
                (1 : ℝ) / (k : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
              apply Finset.sum_le_sum
              intro p hp
              have hlo : 2 ^ k < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              have hpr : p.Prime := (Finset.mem_filter.mp hp).2
              have hlog : k ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (le_of_lt hlo)
              have hlogR : (k : ℝ) ≤ (Nat.log 2 p : ℝ) + 1 := by
                have : (k : ℝ) ≤ (Nat.log 2 p : ℝ) := by exact_mod_cast hlog
                linarith
              dsimp only [g]
              rw [show (1 : ℝ) / (k : ℝ) * ((1 : ℝ) / (p : ℝ)) = (1 : ℝ) / ((p : ℝ) * (k : ℝ)) by ring]
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
              have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
              apply one_div_le_one_div_of_le (mul_pos hp_pos hk_pos)
              exact mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg p)
          _ = (1 : ℝ) / (k : ℝ) *
                ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
              (Finset.mul_sum ..).symm
          _ ≤ (1 : ℝ) / (k : ℝ) * (2 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (dyadic_prime_recip_sum k hk1) (by positivity)
          _ = 2 * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
    _ = 1 + 2 * ∑ k ∈ Finset.Icc (1 : ℕ) U, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 1 + 2 * 2 := by
        have := finset_sum_inv_k_sq_le U
        linarith
    _ = 5 := by norm_num

lemma sum_tiny_p_le :
    ∃ C_tiny : ℝ, 0 ≤ C_tiny ∧ ∀ n : ℕ, ∑ a ∈ S_tiny_p n, (1 : ℝ) / (a : ℝ) ≤ C_tiny := by
  refine ⟨((2 ^ K0 : ℕ) : ℝ), Nat.cast_nonneg _, fun n => ?_⟩
  have h1 : ∑ a ∈ S_tiny_p n, (1 : ℝ) / (a : ℝ) ≤ ((S_tiny_p n).card : ℝ) := by
    calc ∑ a ∈ S_tiny_p n, (1 : ℝ) / (a : ℝ)
        ≤ ∑ _a ∈ S_tiny_p n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro a ha
          have ha_low := (Finset.mem_filter.mp ha).1
          have ha1 : 1 ≤ a := (small_low_minFac_props ha_low).2.1
          exact (div_le_one (Nat.cast_pos.mpr ha1)).mpr (by exact_mod_cast ha1)
      _ = ((S_tiny_p n).card : ℝ) := by simp
  have hcard : (S_tiny_p n).card ≤ 2 ^ K0 := by
    have h2 : (S_tiny_p n).card ≤ (Finset.range (2 ^ K0)).card := by
      refine Finset.card_le_card_of_injOn (fun a => Nat.minFac (n - a)) ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp ha) with ⟨_, hlt⟩
        rw [Finset.mem_coe, Finset.mem_range]
        calc Nat.minFac (n - a) < 2 ^ (Nat.log 2 (Nat.minFac (n - a)) + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) _
          _ ≤ 2 ^ K0 := Nat.pow_le_pow_right (by norm_num) hlt
      · exact (minFac_injOn_low n).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    simpa [Finset.card_range] using h2
  have hcardR : ((S_tiny_p n).card : ℝ) ≤ ((2 ^ K0 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
  linarith only [h1, hcardR]

lemma subcase2_avg_le (N : ℕ) :
    ∑ n ∈ Finset.Ioc N (2 * N), ∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ) ≤ 896 * (N : ℝ) := by
  let Kmax := Nat.log 2 (2 * N)
  have hpoint : ∀ n ∈ Finset.Ioc N (2 * N),
      ∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ) ≤
        ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ a ∈ Finset.Ico p (p * (k + 1)),
          if p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p then (1 : ℝ) / (a : ℝ) else 0 := by
    intro n hn
    have hn_le : n ≤ 2 * N := (Finset.mem_Ioc.mp hn).2
    have hsub : S_main_II n ⊆
        (Finset.Icc K0 Kmax).biUnion (fun k => (Pk N k).biUnion (fun p =>
          (S_main_II n).filter (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p))) := by
      intro a ha
      have ha' : a ∈ S_main n ∧
          ∀ q ∈ primesUpTo (zParam (Nat.log 2 (Nat.minFac (n - a)))),
            ¬ q ∣ (n - a) / Nat.minFac (n - a) := Finset.mem_filter.mp ha
      have ha_main : a ∈ S_main n := ha'.1
      have ha_main' : a ∈ S_low n ∧
          K0 ≤ Nat.log 2 (Nat.minFac (n - a)) ∧
          a < Nat.minFac (n - a) * (Nat.log 2 (Nat.minFac (n - a)) + 1) :=
        Finset.mem_filter.mp ha_main
      have ha_low : a ∈ S_low n := ha_main'.1
      have hk_ge : K0 ≤ Nat.log 2 (Nat.minFac (n - a)) := ha_main'.2.1
      have hpr := small_low_minFac_props ha_low
      set p := Nat.minFac (n - a)
      set k := Nat.log 2 p
      have hp_prime : p.Prime := hpr.2.2.2.1
      have hp_sq : p ^ 2 ≤ 2 * N := le_trans hpr.2.2.2.2.2.2 (by omega)
      have hp_le_2N : p ≤ 2 * N := by have := hp_prime.one_le; nlinarith
      have hk_le : k ≤ Kmax := Nat.log_mono_right hp_le_2N
      have hp_ne2 : p ≠ 2 := by
        intro heq
        have : k = 1 := by dsimp only [k]; rw [heq]; norm_num
        unfold K0 at hk_ge; omega
      have hdy := prime_odd_in_dyadic hp_prime hp_ne2
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hdy.2.1, hdy.2.2⟩, hp_prime⟩, hp_sq⟩
      · exact Finset.mem_filter.mpr ⟨ha, rfl, rfl⟩
    calc ∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Finset.Icc K0 Kmax).biUnion (fun k => (Pk N k).biUnion (fun p =>
            (S_main_II n).filter (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p))),
            (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ a ∈ (Pk N k).biUnion (fun p =>
            (S_main_II n).filter (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p)),
            (1 : ℝ) / (a : ℝ) := sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k,
            ∑ a ∈ (S_main_II n).filter (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p),
              (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum (fun k _ => sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
      _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ a ∈ Finset.Ico p (p * (k + 1)),
            if p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p then (1 : ℝ) / (a : ℝ) else 0 := by
          apply Finset.sum_le_sum; intro k _
          apply Finset.sum_le_sum; intro p _
          have hsub_a : (S_main_II n).filter
              (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p) ⊆
              Finset.Ico p (p * (k + 1)) := by
            intro a ha
            rcases Finset.mem_filter.mp ha with ⟨ha_II, hk_eq, hp_eq⟩
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha_II).1 with ⟨ha_low, _, ha_hi⟩
            have hpr := small_low_minFac_props ha_low
            rw [Finset.mem_Ico]
            refine ⟨?_, ?_⟩
            · rw [← hp_eq]; exact hpr.2.2.2.2.1
            · rw [← hp_eq, ← hk_eq]; exact ha_hi
          calc ∑ a ∈ (S_main_II n).filter
                  (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p),
                  (1 : ℝ) / (a : ℝ)
              = ∑ a ∈ (S_main_II n).filter
                  (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p),
                  if p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p then (1 : ℝ) / (a : ℝ) else 0 := by
                apply Finset.sum_congr rfl
                intro a ha
                rcases Finset.mem_filter.mp ha with ⟨ha_II, hk_eq, hp_eq⟩
                rcases Finset.mem_filter.mp ha_II with ⟨ha_main, hnoq⟩
                have hpr := small_low_minFac_props (Finset.mem_filter.mp ha_main).1
                have hcond : p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p := by
                  refine ⟨by rw [← hp_eq]; exact hpr.2.2.2.2.2.1, ?_⟩
                  rw [← hp_eq, ← hk_eq]
                  exact hnoq
                split_ifs
                rfl
            _ ≤ ∑ a ∈ Finset.Ico p (p * (k + 1)),
                  if p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p then (1 : ℝ) / (a : ℝ) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_a (fun _ _ _ => by split_ifs <;> positivity)
  have hswap : ∑ n ∈ Finset.Ioc N (2 * N), ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k,
        ∑ a ∈ Finset.Ico p (p * (k + 1)),
          (if p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p then (1 : ℝ) / (a : ℝ) else 0) =
      ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ a ∈ Finset.Ico p (p * (k + 1)),
        (((Finset.Ioc N (2 * N)).filter
          (fun n => p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p)).card : ℝ) *
          ((1 : ℝ) / (a : ℝ)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ n ∈ Finset.Ioc N (2 * N), ∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ)
      ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ a ∈ Finset.Ico p (p * (k + 1)),
          (((Finset.Ioc N (2 * N)).filter
            (fun n => p ∣ n - a ∧ ∀ q ∈ primesUpTo (zParam k), ¬ q ∣ (n - a) / p)).card : ℝ) *
            ((1 : ℝ) / (a : ℝ)) := by
        rw [← hswap]
        exact Finset.sum_le_sum hpoint
    _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ a ∈ Finset.Ico p (p * (k + 1)),
          (7 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ))) * ((1 : ℝ) / (a : ℝ)) := by
        apply Finset.sum_le_sum; intro k hk
        have hk0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
        apply Finset.sum_le_sum; intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_dy, hp_sq⟩
        rcases Finset.mem_filter.mp hp_dy with ⟨hp_Ioc, hp_prime⟩
        have hp_lo : 2 ^ k < p := (Finset.mem_Ioc.mp hp_Ioc).1
        apply Finset.sum_le_sum; intro a ha
        have ha_hi : a < p * (k + 1) := (Finset.mem_Ico.mp ha).2
        exact mul_le_mul_of_nonneg_right (subcase2_count_bound hk0 hp_prime hp_lo hp_sq ha_hi) (by positivity)
    _ ≤ ∑ k ∈ Finset.Icc K0 Kmax,
          14 * (N : ℝ) * (((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ))) := by
        apply Finset.sum_le_sum; intro k hk
        have hk0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk1 : 1 ≤ k := by unfold K0 at hk0; omega
        calc ∑ p ∈ Pk N k, ∑ a ∈ Finset.Ico p (p * (k + 1)),
                (7 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ))) * ((1 : ℝ) / (a : ℝ))
            = ∑ p ∈ Pk N k, (7 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ))) *
                ∑ a ∈ Finset.Ico p (p * (k + 1)), (1 : ℝ) / (a : ℝ) := by
              apply Finset.sum_congr rfl; intro p _; rw [← Finset.mul_sum]
          _ ≤ ∑ p ∈ Pk N k, (7 * (N : ℝ) / ((p : ℝ) * (eParam k : ℝ))) * ((Nat.log 2 k : ℝ) + 1) := by
              apply Finset.sum_le_sum; intro p hp
              have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              exact mul_le_mul_of_nonneg_left (sum_inv_Ico_p_k hp_prime.one_le hk1) (by positivity)
          _ = (7 * (N : ℝ) * ((Nat.log 2 k : ℝ) + 1) / (eParam k : ℝ)) *
                ∑ p ∈ Pk N k, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _; ring
          _ ≤ (7 * (N : ℝ) * ((Nat.log 2 k : ℝ) + 1) / (eParam k : ℝ)) * (2 / (k : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc ∑ p ∈ Pk N k, (1 : ℝ) / (p : ℝ)
                  ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
                _ ≤ 2 / (k : ℝ) := dyadic_prime_recip_sum k hk1
          _ = 14 * (N : ℝ) * (((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ))) := by ring
    _ = 14 * (N : ℝ) * ∑ k ∈ Finset.Icc K0 Kmax,
          ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ 14 * (N : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) Kmax,
          ((Nat.log 2 k : ℝ) + 1) / ((k : ℝ) * (eParam k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by unfold K0 at h1; omega, h2⟩
    _ ≤ 14 * (N : ℝ) * 64 := mul_le_mul_of_nonneg_left (sum_k_log_div_e_le Kmax) (by positivity)
    _ = 896 * (N : ℝ) := by ring

lemma subcase1_avg_le (N : ℕ) :
    ∑ n ∈ Finset.Ioc N (2 * N), ∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ) ≤
      12 * (8 * Real.exp 21 + 1) * (N : ℝ) := by
  let Kmax := Nat.log 2 (2 * N)
  have hpoint : ∀ n ∈ Finset.Ioc N (2 * N),
      ∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ) ≤
        ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
          ∑ a ∈ Finset.Ico p (p * (k + 1)),
            if a ∈ greedySet n ∧ p * q ∣ n - a then (1 : ℝ) / (a : ℝ) else 0 := by
    intro n hn
    have hn_le : n ≤ 2 * N := (Finset.mem_Ioc.mp hn).2
    have hsub : S_main_I n ⊆
        (Finset.Icc K0 Kmax).biUnion (fun k => (Pk N k).biUnion (fun p =>
          (primesUpTo (zParam k)).biUnion (fun q =>
            (S_main_I n).filter (fun a =>
              Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p)))) := by
      intro a ha
      have ha' : a ∈ S_main n ∧
          ∃ q ∈ primesUpTo (zParam (Nat.log 2 (Nat.minFac (n - a)))),
            q ∣ (n - a) / Nat.minFac (n - a) := Finset.mem_filter.mp ha
      have ha_main : a ∈ S_main n := ha'.1
      have ha_main' : a ∈ S_low n ∧
          K0 ≤ Nat.log 2 (Nat.minFac (n - a)) ∧
          a < Nat.minFac (n - a) * (Nat.log 2 (Nat.minFac (n - a)) + 1) :=
        Finset.mem_filter.mp ha_main
      have ha_low : a ∈ S_low n := ha_main'.1
      have hk_ge : K0 ≤ Nat.log 2 (Nat.minFac (n - a)) := ha_main'.2.1
      have hpr := small_low_minFac_props ha_low
      set p := Nat.minFac (n - a)
      set k := Nat.log 2 p
      have hp_prime : p.Prime := hpr.2.2.2.1
      have hp_sq : p ^ 2 ≤ 2 * N := le_trans hpr.2.2.2.2.2.2 (by omega)
      have hp_le_2N : p ≤ 2 * N := by have := hp_prime.one_le; nlinarith
      have hk_le : k ≤ Kmax := Nat.log_mono_right hp_le_2N
      have hp_ne2 : p ≠ 2 := by
        intro heq
        have : k = 1 := by dsimp only [k]; rw [heq]; norm_num
        unfold K0 at hk_ge; omega
      have hdy := prime_odd_in_dyadic hp_prime hp_ne2
      let q := Classical.choose ha'.2
      have hq := Classical.choose_spec ha'.2
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hdy.2.1, hdy.2.2⟩, hp_prime⟩, hp_sq⟩
      · rw [Finset.mem_biUnion]
        refine ⟨q, hq.1, Finset.mem_filter.mpr ⟨ha, rfl, rfl, hq.2⟩⟩
    calc ∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Finset.Icc K0 Kmax).biUnion (fun k => (Pk N k).biUnion (fun p =>
            (primesUpTo (zParam k)).biUnion (fun q =>
              (S_main_I n).filter (fun a =>
                Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p)))),
            (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ a ∈ (Pk N k).biUnion (fun p =>
            (primesUpTo (zParam k)).biUnion (fun q =>
              (S_main_I n).filter (fun a =>
                Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p))),
            (1 : ℝ) / (a : ℝ) := sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k,
            ∑ a ∈ (primesUpTo (zParam k)).biUnion (fun q =>
              (S_main_I n).filter (fun a =>
                Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p)),
            (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum (fun k _ => sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
      _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
            ∑ a ∈ (S_main_I n).filter (fun a =>
              Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p),
            (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun p _ =>
            sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)))
      _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
            ∑ a ∈ Finset.Ico p (p * (k + 1)),
              if a ∈ greedySet n ∧ p * q ∣ n - a then (1 : ℝ) / (a : ℝ) else 0 := by
          apply Finset.sum_le_sum; intro k _
          apply Finset.sum_le_sum; intro p _
          apply Finset.sum_le_sum; intro q _
          have hsub_a : (S_main_I n).filter
              (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p) ⊆
              Finset.Ico p (p * (k + 1)) := by
            intro a ha
            rcases Finset.mem_filter.mp ha with ⟨ha_I, hk_eq, hp_eq, _⟩
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha_I).1 with ⟨ha_low, _, ha_hi⟩
            have hpr := small_low_minFac_props ha_low
            rw [Finset.mem_Ico]
            refine ⟨by rw [← hp_eq]; exact hpr.2.2.2.2.1, by rw [← hp_eq, ← hk_eq]; exact ha_hi⟩
          calc ∑ a ∈ (S_main_I n).filter
                  (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p),
                  (1 : ℝ) / (a : ℝ)
              = ∑ a ∈ (S_main_I n).filter
                  (fun a => Nat.log 2 (Nat.minFac (n - a)) = k ∧ Nat.minFac (n - a) = p ∧ q ∣ (n - a) / p),
                  if a ∈ greedySet n ∧ p * q ∣ n - a then (1 : ℝ) / (a : ℝ) else 0 := by
                apply Finset.sum_congr rfl
                intro a ha
                rcases Finset.mem_filter.mp ha with ⟨ha_I, _, hp_eq, hq_dvd⟩
                have ha_low := (Finset.mem_filter.mp (Finset.mem_filter.mp ha_I).1).1
                have hpr := small_low_minFac_props ha_low
                have hp_dvd : p ∣ n - a := by rw [← hp_eq]; exact hpr.2.2.2.2.2.1
                have hpq_dvd : p * q ∣ n - a := by
                  rcases hq_dvd with ⟨m, hm⟩
                  refine ⟨m, ?_⟩
                  have h1 := Nat.mul_div_cancel' hp_dvd
                  rw [hm] at h1
                  linarith
                have hcond : a ∈ greedySet n ∧ p * q ∣ n - a := ⟨hpr.1, hpq_dvd⟩
                split_ifs
                rfl
            _ ≤ ∑ a ∈ Finset.Ico p (p * (k + 1)),
                  if a ∈ greedySet n ∧ p * q ∣ n - a then (1 : ℝ) / (a : ℝ) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_a (fun _ _ _ => by split_ifs <;> positivity)
  have hswap : ∑ n ∈ Finset.Ioc N (2 * N), ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k,
        ∑ q ∈ primesUpTo (zParam k), ∑ a ∈ Finset.Ico p (p * (k + 1)),
          (if a ∈ greedySet n ∧ p * q ∣ n - a then (1 : ℝ) / (a : ℝ) else 0) =
      ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
        ∑ a ∈ Finset.Ico p (p * (k + 1)),
          (((Finset.Ioc N (2 * N)).filter (fun n => a ∈ greedySet n ∧ p * q ∣ n - a)).card : ℝ) *
            ((1 : ℝ) / (a : ℝ)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ n ∈ Finset.Ioc N (2 * N), ∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ)
      ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
          ∑ a ∈ Finset.Ico p (p * (k + 1)),
            (((Finset.Ioc N (2 * N)).filter (fun n => a ∈ greedySet n ∧ p * q ∣ n - a)).card : ℝ) *
              ((1 : ℝ) / (a : ℝ)) := by
        rw [← hswap]
        exact Finset.sum_le_sum hpoint
    _ ≤ ∑ k ∈ Finset.Icc K0 Kmax, ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
          ∑ a ∈ Finset.Ico p (p * (k + 1)),
            ((8 * Real.exp 21 + 1) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4)) *
              ((1 : ℝ) / (a : ℝ)) := by
        apply Finset.sum_le_sum; intro k hk
        have hk0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
        apply Finset.sum_le_sum; intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_dy, hp_sq⟩
        rcases Finset.mem_filter.mp hp_dy with ⟨hp_Ioc, hp_prime⟩
        have hp_lo : 2 ^ k < p := (Finset.mem_Ioc.mp hp_Ioc).1
        apply Finset.sum_le_sum; intro q hq
        apply Finset.sum_le_sum; intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha_lo, ha_hi⟩
        exact mul_le_mul_of_nonneg_right
          (subcase1_count_bound hk0 hp_prime hp_lo hp_sq hq ha_lo ha_hi) (by positivity)
    _ ≤ ∑ k ∈ Finset.Icc K0 Kmax,
          6 * (8 * Real.exp 21 + 1) * (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        apply Finset.sum_le_sum; intro k hk
        have hk0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk1 : 1 ≤ k := by unfold K0 at hk0; omega
        have hC_nn : 0 ≤ 8 * Real.exp 21 + 1 := by positivity
        have hlog_le_k : (Nat.log 2 k : ℝ) + 1 ≤ (k : ℝ) := by
          have h1 := log2_k_succ_le_eParam hk0
          have h2 := eParam_sq_bound hk0
          have h0 : eParam k ≤ (eParam k) ^ 2 := Nat.le_self_pow (by norm_num) (eParam k)
          have h3 : Nat.log 2 k + 1 ≤ k := by omega
          exact_mod_cast h3
        have hHz : ∑ q ∈ primesUpTo (zParam k), (1 : ℝ) / (q : ℝ) ≤ 3 * ((Nat.log 2 k : ℝ) + 1) := by
          have := prime_recip_sum_zParam_le hk0
          have : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) := Nat.cast_nonneg _
          linarith
        calc ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k), ∑ a ∈ Finset.Ico p (p * (k + 1)),
                ((8 * Real.exp 21 + 1) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4)) *
                  ((1 : ℝ) / (a : ℝ))
            = ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
                ((8 * Real.exp 21 + 1) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4)) *
                  ∑ a ∈ Finset.Ico p (p * (k + 1)), (1 : ℝ) / (a : ℝ) := by
              apply Finset.sum_congr rfl; intro p _
              apply Finset.sum_congr rfl; intro q _; rw [← Finset.mul_sum]
          _ ≤ ∑ p ∈ Pk N k, ∑ q ∈ primesUpTo (zParam k),
                ((8 * Real.exp 21 + 1) * (N : ℝ) / ((p : ℝ) * (q : ℝ) * (k : ℝ) ^ 4)) *
                  ((Nat.log 2 k : ℝ) + 1) := by
              apply Finset.sum_le_sum; intro p hp
              have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              apply Finset.sum_le_sum; intro q _
              exact mul_le_mul_of_nonneg_left (sum_inv_Ico_p_k hp_prime.one_le hk1) (by positivity)
          _ = ∑ p ∈ Pk N k,
                ((8 * Real.exp 21 + 1) * (N : ℝ) * ((Nat.log 2 k : ℝ) + 1) / ((p : ℝ) * (k : ℝ) ^ 4)) *
                  ∑ q ∈ primesUpTo (zParam k), (1 : ℝ) / (q : ℝ) := by
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro q _; ring
          _ ≤ ∑ p ∈ Pk N k,
                ((8 * Real.exp 21 + 1) * (N : ℝ) * ((Nat.log 2 k : ℝ) + 1) / ((p : ℝ) * (k : ℝ) ^ 4)) *
                  (3 * ((Nat.log 2 k : ℝ) + 1)) := by
              apply Finset.sum_le_sum; intro p _
              exact mul_le_mul_of_nonneg_left hHz (by positivity)
          _ = (3 * (8 * Real.exp 21 + 1) * (N : ℝ) * ((Nat.log 2 k : ℝ) + 1) ^ 2 / (k : ℝ) ^ 4) *
                ∑ p ∈ Pk N k, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _; ring
          _ ≤ (3 * (8 * Real.exp 21 + 1) * (N : ℝ) * ((Nat.log 2 k : ℝ) + 1) ^ 2 / (k : ℝ) ^ 4) *
                (2 / (k : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc ∑ p ∈ Pk N k, (1 : ℝ) / (p : ℝ)
                  ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
                _ ≤ 2 / (k : ℝ) := dyadic_prime_recip_sum k hk1
          _ = 6 * (8 * Real.exp 21 + 1) * (N : ℝ) *
                (((Nat.log 2 k : ℝ) + 1) ^ 2 / (k : ℝ) ^ 5) := by ring
          _ ≤ 6 * (8 * Real.exp 21 + 1) * (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              have hsq_le : ((Nat.log 2 k : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 3 := by
                have h1 : ((Nat.log 2 k : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hlog_le_k 2
                have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
                  rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hk_ge1
                exact le_trans h1 h2
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc ((Nat.log 2 k : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2
                  ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (by positivity)
                _ = 1 * (k : ℝ) ^ 5 := by ring
    _ = 6 * (8 * Real.exp 21 + 1) * (N : ℝ) *
          ∑ k ∈ Finset.Icc K0 Kmax, (1 : ℝ) / (k : ℝ) ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ 6 * (8 * Real.exp 21 + 1) * (N : ℝ) *
          ∑ k ∈ Finset.Icc (1 : ℕ) Kmax, (1 : ℝ) / (k : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by unfold K0 at h1; omega, h2⟩
    _ ≤ 6 * (8 * Real.exp 21 + 1) * (N : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (finset_sum_inv_k_sq_le Kmax) (by positivity)
    _ = 12 * (8 * Real.exp 21 + 1) * (N : ℝ) := by ring

lemma average_small_bound :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Ioc N (2 * N), totalSum ((greedySet n).filter (smallPred n)) ≤ C * (N : ℝ) := by
  rcases sum_tiny_p_le with ⟨C_tiny, _, hC_tiny⟩
  refine ⟨2 + 5 + C_tiny + 896 + 12 * (8 * Real.exp 21 + 1), fun N hN => ?_⟩
  have hpoint : ∀ n ∈ Finset.Ioc N (2 * N),
      totalSum ((greedySet n).filter (smallPred n)) ≤
        (2 + 5 + C_tiny) + (∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ)) +
          ∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hcov : S_small n ⊆ S_high n ∪ (S_large_a n ∪ (S_tiny_p n ∪ (S_main_II n ∪ S_main_I n))) := by
      intro a ha
      by_cases hhi : n / 2 ≤ a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hhi⟩)
      · apply Finset.mem_union_right
        have ha_low : a ∈ S_low n := Finset.mem_filter.mpr ⟨ha, by omega⟩
        by_cases hlg : Nat.minFac (n - a) * (Nat.log 2 (Nat.minFac (n - a)) + 1) ≤ a
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_low, hlg⟩)
        · apply Finset.mem_union_right
          by_cases htn : Nat.log 2 (Nat.minFac (n - a)) < K0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_low, htn⟩)
          · apply Finset.mem_union_right
            have ha_main : a ∈ S_main n := Finset.mem_filter.mpr ⟨ha_low, by omega, by omega⟩
            by_cases hII : ∀ q ∈ primesUpTo (zParam (Nat.log 2 (Nat.minFac (n - a)))),
                ¬ q ∣ (n - a) / Nat.minFac (n - a)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_main, hII⟩)
            · apply Finset.mem_union_right
              rw [not_forall] at hII
              rcases hII with ⟨q, hq⟩
              rw [not_imp, not_not] at hq
              exact Finset.mem_filter.mpr ⟨ha_main, q, hq.1, hq.2⟩
    have hsum_cov : totalSum ((greedySet n).filter (smallPred n)) ≤
        (∑ a ∈ S_high n, (1 : ℝ) / (a : ℝ)) +
        (∑ a ∈ S_large_a n, (1 : ℝ) / (a : ℝ)) +
        (∑ a ∈ S_tiny_p n, (1 : ℝ) / (a : ℝ)) +
        (∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ)) +
        (∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ)) := by
      change ∑ a ∈ S_small n, (1 : ℝ) / (a : ℝ) ≤ _
      have h0 : ∑ a ∈ S_small n, (1 : ℝ) / (a : ℝ) ≤
          ∑ a ∈ S_high n ∪ (S_large_a n ∪ (S_tiny_p n ∪ (S_main_II n ∪ S_main_I n))),
            (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      have h1 := sum_union_le_of_nonneg (s := S_high n)
        (t := S_large_a n ∪ (S_tiny_p n ∪ (S_main_II n ∪ S_main_I n))) (f := fun a => (1 : ℝ) / (a : ℝ))
        (fun _ => by positivity)
      have h2 := sum_union_le_of_nonneg (s := S_large_a n)
        (t := S_tiny_p n ∪ (S_main_II n ∪ S_main_I n)) (f := fun a => (1 : ℝ) / (a : ℝ))
        (fun _ => by positivity)
      have h3 := sum_union_le_of_nonneg (s := S_tiny_p n)
        (t := S_main_II n ∪ S_main_I n) (f := fun a => (1 : ℝ) / (a : ℝ))
        (fun _ => by positivity)
      have h4 := sum_union_le_of_nonneg (s := S_main_II n)
        (t := S_main_I n) (f := fun a => (1 : ℝ) / (a : ℝ))
        (fun _ => by positivity)
      linarith
    have hhi := sum_high_le hn2
    have hlg := sum_large_a_le n
    have htn := hC_tiny n
    linarith
  have hcard : (Finset.Ioc N (2 * N)).card = N := by
    rw [Nat.card_Ioc, two_mul, Nat.add_sub_cancel]
  calc ∑ n ∈ Finset.Ioc N (2 * N), totalSum ((greedySet n).filter (smallPred n))
      ≤ ∑ n ∈ Finset.Ioc N (2 * N),
          ((2 + 5 + C_tiny) + (∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ)) +
            ∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ)) :=
        Finset.sum_le_sum hpoint
    _ = (2 + 5 + C_tiny) * (N : ℝ) +
          (∑ n ∈ Finset.Ioc N (2 * N), ∑ a ∈ S_main_II n, (1 : ℝ) / (a : ℝ)) +
          (∑ n ∈ Finset.Ioc N (2 * N), ∑ a ∈ S_main_I n, (1 : ℝ) / (a : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
        ring
    _ ≤ (2 + 5 + C_tiny) * (N : ℝ) + 896 * (N : ℝ) + 12 * (8 * Real.exp 21 + 1) * (N : ℝ) := by
        linarith [subcase2_avg_le N, subcase1_avg_le N]
    _ = (2 + 5 + C_tiny + 896 + 12 * (8 * Real.exp 21 + 1)) * (N : ℝ) := by ring

lemma exists_small_le_const :
    ∃ C : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      totalSum ((greedySet n).filter (smallPred n)) ≤ C := by
  rcases average_small_bound with ⟨C, hC⟩
  refine ⟨C, fun N₀ => ?_⟩
  let N := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  by_contra hall
  have hgt : ∀ n ∈ Finset.Ioc N (2 * N), C < totalSum ((greedySet n).filter (smallPred n)) := by
    intro n hn
    have hn_ge : N₀ ≤ n := le_trans (le_max_left N₀ 1) (le_of_lt (Finset.mem_Ioc.mp hn).1)
    by_contra hle
    exact hall ⟨n, hn_ge, le_of_not_gt hle⟩
  have hne : (Finset.Ioc N (2 * N)).Nonempty :=
    ⟨N + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have hcard : (Finset.Ioc N (2 * N)).card = N := by
    rw [Nat.card_Ioc, two_mul, Nat.add_sub_cancel]
  have hsum_gt : C * (N : ℝ) <
      ∑ n ∈ Finset.Ioc N (2 * N), totalSum ((greedySet n).filter (smallPred n)) := by
    calc C * (N : ℝ)
        = ∑ _n ∈ Finset.Ioc N (2 * N), C := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
      _ < ∑ n ∈ Finset.Ioc N (2 * N), totalSum ((greedySet n).filter (smallPred n)) :=
          Finset.sum_lt_sum_of_nonempty hne hgt
  have hupper := hC N hN1
  exact not_lt_of_ge hupper hsum_gt

end ErdosP460

theorem Conjectures.Cuts.Refute67c36aea53fdff2481b4f9a2 : ¬ (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let greedy (n : ℕ) (A : Finset ℕ) := A ⊆ Finset.range n ∧
  ∀ a < n, a ∈ A ↔ ∀ b ∈ A, b < a → Nat.Coprime (n-a) (n-b);
let small (n a : ℕ) := ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n-a;
let total (A : Finset ℕ) : ℝ := ∑ a ∈ A.erase 0, (1 : ℝ)/a;
∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, greedy n A →
  B ≤ total A ∧ B ≤ total (A.filter (small n)) ∧ B ≤ total (A.filter (fun a => ¬ small n a))
) := by
  intro h
  rcases ErdosP460.exists_small_le_const with ⟨C, hC⟩
  rcases Filter.eventually_atTop.mp (h (C + 1)) with ⟨N₀, hN₀⟩
  rcases hC N₀ with ⟨n, hn_ge, hn_le⟩
  have hbound := (hN₀ n hn_ge (ErdosP460.greedySet n) (ErdosP460.greedySet_spec n)).2.1
  dsimp only at hbound
  have htot :
      (∑ a ∈ @Finset.erase ℕ (fun a b => Classical.propDecidable (a = b))
          (@Finset.filter ℕ (fun a => ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n - a)
            (fun a => Classical.propDecidable _) (ErdosP460.greedySet n)) 0, (1 : ℝ) / (a : ℝ)) =
        ErdosP460.totalSum (@Finset.filter ℕ (ErdosP460.smallPred n)
          (fun a => Classical.propDecidable _) (ErdosP460.greedySet n)) := by
    unfold ErdosP460.totalSum
    congr 1
    ext a
    simp only [Finset.mem_erase, Finset.mem_filter, ErdosP460.smallPred]
  have hle : C + 1 ≤ ErdosP460.totalSum (@Finset.filter ℕ (ErdosP460.smallPred n)
      (fun a => Classical.propDecidable _) (ErdosP460.greedySet n)) := by
    exact htot ▸ hbound
  linarith only [hle, hn_le]
