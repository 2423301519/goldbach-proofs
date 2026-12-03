import Mathlib

namespace Erdos879

lemma pow4_le_two_pow : ∀ t : ℕ, 16 ≤ t → t ^ 4 ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have h1 : k ^ 2 ≥ 256 := by nlinarith
      have h2 : k ^ 3 ≥ 4096 := by nlinarith
      nlinarith
    calc (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

lemma centralBinom_le_bound (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤
      (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
        (2 * m) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
  have hm_pos : 0 < m := by omega
  have hm2_pos : 1 ≤ 2 * m := by omega
  let f : ℕ → ℕ := fun p => p ^ m.centralBinom.factorization p
  let A : Finset ℕ := (Finset.range (2 * m / 3 + 1)).filter Nat.Prime
  let B : Finset ℕ := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hpA hpB
    omega
  have hsub : A ∪ B ⊆ Finset.range (2 * m + 1) := by
    intro p hp
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
    omega
  have hprod_eq : m.centralBinom = (∏ p ∈ A, f p) * (∏ p ∈ B, f p) := by
    rw [← Finset.prod_union hdisj, ← m.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_subset hsub ?_
    intro p hp hpnot
    simp only [Finset.mem_range] at hp
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc,
      not_or, not_and] at hpnot
    by_cases hpr : p.Prime
    · have hgt : 2 * m / 3 + 1 ≤ p := by
        by_contra hlt
        exact hpnot.1 (by omega) hpr
      have hle : p ≤ m := by
        by_contra hgt'
        exact hpnot.2 ⟨by omega, by omega⟩ hpr
      have h3 : 2 * m < 3 * p := by omega
      dsimp only [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hle h3, pow_zero]
    · dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom hpr, pow_zero]
  have hA_bound : ∏ p ∈ A, f p ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (· ≤ Nat.sqrt (2 * m))]
    refine Nat.mul_le_mul ?_ ?_
    · have h1 : ∏ p ∈ A.filter (· ≤ Nat.sqrt (2 * m)), f p ≤
          ∏ _p ∈ A.filter (· ≤ Nat.sqrt (2 * m)), (2 * m) := by
        refine Finset.prod_le_prod fun p _ => ?_
        exact Nat.pow_factorization_choose_le (by omega)
      rw [Finset.prod_const] at h1
      refine le_trans h1 (Nat.pow_le_pow_right hm2_pos ?_)
      have hsubI : A.filter (· ≤ Nat.sqrt (2 * m)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * m)) := by
        intro p hp
        simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.2.one_lt.le, hp.2⟩
      calc (A.filter (· ≤ Nat.sqrt (2 * m))).card
          ≤ (Finset.Icc 1 (Nat.sqrt (2 * m))).card := Finset.card_le_card hsubI
        _ = Nat.sqrt (2 * m) := by simp
    · have h2 : ∏ p ∈ A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m)), f p ≤
          ∏ p ∈ A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m)), p := by
        refine Finset.prod_le_prod fun p hp => ?_
        simp only [A, Finset.mem_filter, Finset.mem_range, not_le] at hp
        have hlt : 2 * m < p ^ 2 := by
          have := Nat.sqrt_lt'.mp hp.2
          simpa [sq] using this
        have hle1 : m.centralBinom.factorization p ≤ 1 := Nat.factorization_choose_le_one hlt
        calc f p = p ^ m.centralBinom.factorization p := rfl
          _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.2.pos hle1
          _ = p := pow_one p
      have h3 : ∏ p ∈ A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m)), p ≤ ∏ p ∈ A, p := by
        refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
        intro p hp _
        simp only [A, Finset.mem_filter] at hp
        exact hp.2.one_lt.le
      have h4 : ∏ p ∈ A, p ≤ 4 ^ (2 * m / 3) := by
        simpa [primorial, A] using primorial_le_four_pow (2 * m / 3)
      exact le_trans h2 (le_trans h3 h4)
  have hB_bound : ∏ p ∈ B, f p ≤ (2 * m) ^ B.card := by
    have h1 : ∏ p ∈ B, f p ≤ ∏ _p ∈ B, (2 * m) := by
      refine Finset.prod_le_prod fun p _ => ?_
      exact Nat.pow_factorization_choose_le (by omega)
    simpa only [Finset.prod_const] using h1
  rw [hprod_eq]
  exact Nat.mul_le_mul hA_bound hB_bound

lemma primes_in_Ioc_lower (m : ℕ) (hm : 2 ^ 24 ≤ m) :
    2 * Nat.sqrt (2 * m) + 6 ≤ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
  by_contra hlt
  push Not at hlt
  set P := (Finset.Ioc m (2 * m)).filter Nat.Prime
  set s := Nat.sqrt (2 * m)
  have hP_le : P.card ≤ 2 * s + 5 := by omega
  have hcb_lt : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have hcb_le : m.centralBinom ≤ (2 * m) ^ s * 4 ^ (2 * m / 3) * (2 * m) ^ P.card :=
    centralBinom_le_bound m (by omega)
  have hs_ge : 4096 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hexp_le : s + P.card + 1 ≤ 4 * s := by omega
  have h4_lt : 4 ^ (m / 3) < (2 * m) ^ (4 * s) := by
    have hmul : 4 ^ (m / 3) * 4 ^ (2 * m / 3) < 4 ^ (2 * m / 3) * (2 * m) ^ (4 * s) := by
      calc 4 ^ (m / 3) * 4 ^ (2 * m / 3)
          = 4 ^ (m / 3 + 2 * m / 3) := (pow_add 4 _ _).symm
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < m * m.centralBinom := hcb_lt
        _ ≤ (2 * m) * ((2 * m) ^ s * 4 ^ (2 * m / 3) * (2 * m) ^ P.card) :=
            Nat.mul_le_mul (by omega) hcb_le
        _ = 4 ^ (2 * m / 3) * ((2 * m) ^ s * (2 * m) ^ P.card * (2 * m) ^ 1) := by ring
        _ = 4 ^ (2 * m / 3) * (2 * m) ^ (s + P.card + 1) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 4 ^ (2 * m / 3) * (2 * m) ^ (4 * s) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_le)
    rw [mul_comm (4 ^ (m / 3)) (4 ^ (2 * m / 3))] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  set t := Nat.log 2 (2 * m)
  set k := t + 1
  have ht_ge : 25 ≤ t := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2m_lt : 2 * m < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (2 * m)
  have h2_lt : 2 ^ (2 * (m / 3)) < 2 ^ (k * (4 * s)) := by
    calc 2 ^ (2 * (m / 3)) = (2 ^ 2) ^ (m / 3) := by rw [← pow_mul]
      _ = 4 ^ (m / 3) := by norm_num
      _ < (2 * m) ^ (4 * s) := h4_lt
      _ ≤ (2 ^ k) ^ (4 * s) := Nat.pow_le_pow_left (le_of_lt h2m_lt) (4 * s)
      _ = 2 ^ (k * (4 * s)) := (pow_mul 2 k (4 * s)).symm
  have hexp_strict : 2 * (m / 3) < k * (4 * s) :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_lt
  have ht4 : t ^ 4 ≤ 2 * m :=
    le_trans (pow4_le_two_pow t (by omega)) (Nat.pow_log_le_self 2 (by omega))
  have hk4 : k ^ 4 ≤ 4 * m := by
    have hstep : (t + 1) ^ 4 ≤ 2 * t ^ 4 := by
      have h1 : t ^ 2 ≥ 625 := by nlinarith
      have h2 : t ^ 3 ≥ 15625 := by nlinarith
      nlinarith
    exact le_trans hstep (by omega)
  have hs2 : s ^ 2 ≤ 2 * m := by
    simpa [sq] using Nat.sqrt_le (2 * m)
  have hs4 : s ^ 4 ≤ 4 * m ^ 2 := by
    have : (s ^ 2) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hs2 2
    nlinarith
  have hm_lt_7ks : m < 7 * k * s := by
    have hk_ge : 26 ≤ k := by omega
    have hks_ge : 2 ≤ k * s := by nlinarith
    have h3 : m ≤ 3 * (m / 3) + 2 := by omega
    nlinarith
  have hm4_lt : m ^ 4 < 38416 * m ^ 3 := by
    have h1 : m ^ 4 < (7 * k * s) ^ 4 := Nat.pow_lt_pow_left hm_lt_7ks (by norm_num)
    have h2 : (7 * k * s) ^ 4 = 2401 * (k ^ 4 * s ^ 4) := by ring
    have h3 : k ^ 4 * s ^ 4 ≤ (4 * m) * (4 * m ^ 2) := Nat.mul_le_mul hk4 hs4
    nlinarith
  have hm_lt_38416 : m < 38416 := by
    by_contra hge
    push Not at hge
    have hmul : 38416 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) hge
    have hpow : m * m ^ 3 = m ^ 4 := by ring
    omega
  omega

def Adm (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 n ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b

lemma exists_maximizer (n : ℕ) :
    ∃ S : Finset ℕ, Adm n S ∧
      (∑ a ∈ S, a) = sSup {m : ℕ | ∃ T : Finset ℕ, Adm n T ∧ m = ∑ a ∈ T, a} ∧
      ∀ T : Finset ℕ, Adm n T → (∑ a ∈ T, a) ≤ ∑ a ∈ S, a := by
  let M : Set ℕ := {m : ℕ | ∃ T : Finset ℕ, Adm n T ∧ m = ∑ a ∈ T, a}
  have hne : M.Nonempty := by
    refine ⟨0, ∅, ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩, ?_⟩
    simp
  have hbdd : BddAbove M := by
    refine ⟨∑ a ∈ Finset.Icc 1 n, a, ?_⟩
    rintro m ⟨T, hT, rfl⟩
    exact Finset.sum_le_sum_of_subset hT.1
  have hmem : sSup M ∈ M := Nat.sSup_mem hne hbdd
  obtain ⟨S, hSadm, hSeq⟩ := hmem
  refine ⟨S, hSadm, hSeq.symm, ?_⟩
  intro T hTadm
  rw [← hSeq]
  exact le_csSup hbdd ⟨T, hTadm, rfl⟩

lemma bad_primes_card_le {n p : ℕ} {S : Finset ℕ}
    (hSadm : Adm n S)
    (hSmax : ∀ T : Finset ℕ, Adm n T → (∑ a ∈ T, a) ≤ ∑ a ∈ S, a)
    (hn : 2 ^ 40 ≤ n) (hp_pos : 0 < p) (hp3 : p ^ 3 < n) :
    let m := n / (2 * p)
    (((Finset.Ioc m (2 * m)).filter Nat.Prime).filter (fun q => q ∉ S)).card ≤ 2 * p := by
  classical
  intro m
  set Bad := ((Finset.Ioc m (2 * m)).filter Nat.Prime).filter (fun q => q ∉ S)
  have h2p_pos : 0 < 2 * p := by omega
  have h4p2_lt : 4 * p ^ 2 < n := by
    have h64 : 64 * (p ^ 3) ^ 2 < n ^ 3 := by
      have hp6 : (p ^ 3) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hp3 (by norm_num)
      have hn64 : 64 * n ^ 2 < n ^ 3 := by nlinarith
      nlinarith
    have heq : (4 * p ^ 2) ^ 3 = 64 * (p ^ 3) ^ 2 := by ring
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_left hge 3
    nlinarith
  have hex_r : ∀ q : ℕ, ∃ r : ℕ, q ∈ Bad →
      r < 2 * p ∧ r.Prime ∧ ∃ b ∈ S, q ∣ b ∧ r ∣ b := by
    intro q
    by_cases hq : q ∈ Bad
    · have hqIoc : m < q ∧ q ≤ 2 * m := by
        simp only [Bad, Finset.mem_filter, Finset.mem_Ioc] at hq
        exact hq.1.1
      have hqP : q.Prime := by
        simp only [Bad, Finset.mem_filter] at hq
        exact hq.1.2
      have hqS : q ∉ S := by
        simp only [Bad, Finset.mem_filter] at hq
        exact hq.2
      have hq_le_n : q ≤ n := by
        have h2m_le : 2 * m ≤ n := by
          have : 2 * p * m ≤ n := Nat.mul_div_le n (2 * p)
          nlinarith
        omega
      have hnot_cop : ∃ b ∈ S, ¬ Nat.Coprime q b := by
        by_contra hall
        push Not at hall
        have hins_adm : Adm n (insert q S) := by
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · exact Finset.mem_Icc.mpr ⟨hqP.one_lt.le, hq_le_n⟩
            · exact hSadm.1 hxS
          · intro x hx y hy hne
            rcases Finset.mem_insert.mp hx with rfl | hxS <;>
              rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact False.elim (hne rfl)
            · exact hall y hyS
            · exact (hall x hxS).symm
            · exact hSadm.2 x hxS y hyS hne
        have hle := hSmax (insert q S) hins_adm
        rw [Finset.sum_insert hqS] at hle
        have := hqP.pos
        omega
      obtain ⟨b, hbS, hnc⟩ := hnot_cop
      have hq_dvd_b : q ∣ b := by
        by_contra hnd
        exact hnc (hqP.coprime_iff_not_dvd.mpr hnd)
      obtain ⟨u, hbu⟩ := hq_dvd_b
      have hb_Icc := Finset.mem_Icc.mp (hSadm.1 hbS)
      have hu_ge_2 : 2 ≤ u := by
        by_contra hu_lt
        have hu01 : u = 0 ∨ u = 1 := by omega
        rcases hu01 with rfl | rfl
        · simp at hbu; omega
        · simp only [mul_one] at hbu
          rw [hbu] at hbS
          exact hqS hbS
      have hn_lt_2pq : n < 2 * p * q := by
        simpa [mul_comm] using (Nat.div_lt_iff_lt_mul h2p_pos).mp hqIoc.1
      have hu_lt_2p : u < 2 * p := by
        have hqu_lt : q * u < q * (2 * p) := by
          calc q * u = b := hbu.symm
            _ ≤ n := hb_Icc.2
            _ < 2 * p * q := hn_lt_2pq
            _ = q * (2 * p) := mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_left hqu_lt
      let r := u.minFac
      have hrP : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd_u : r ∣ u := Nat.minFac_dvd u
      have hr_le_u : r ≤ u := Nat.le_of_dvd (by omega) hr_dvd_u
      have hr_dvd_b : r ∣ b := by
        rw [hbu]
        exact dvd_mul_of_dvd_right hr_dvd_u q
      exact ⟨r, fun _ => ⟨lt_of_le_of_lt hr_le_u hu_lt_2p, hrP, b, hbS, ⟨u, hbu⟩, hr_dvd_b⟩⟩
    · exact ⟨0, fun h => False.elim (hq h)⟩
  let f : ℕ → ℕ := fun q => Classical.choose (hex_r q)
  have hf_spec : ∀ q ∈ Bad,
      f q < 2 * p ∧ (f q).Prime ∧ ∃ b ∈ S, q ∣ b ∧ f q ∣ b :=
    fun q hq => Classical.choose_spec (hex_r q) hq
  have hf_maps : ∀ q ∈ Bad, f q ∈ Finset.range (2 * p) := by
    intro q hq
    exact Finset.mem_range.mpr (hf_spec q hq).1
  have hf_inj : Set.InjOn f (Bad : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hs₁ := hf_spec q₁ hq₁
    have hs₂ := hf_spec q₂ hq₂
    obtain ⟨b₁, hb₁S, hq₁b₁, hrb₁⟩ := hs₁.2.2
    obtain ⟨b₂, hb₂S, hq₂b₂, hrb₂⟩ := hs₂.2.2
    rw [← heq] at hrb₂
    have hb_eq : b₁ = b₂ := by
      by_contra hbne
      have hcop := hSadm.2 b₁ hb₁S b₂ hb₂S hbne
      have hdvd1 : f q₁ ∣ Nat.gcd b₁ b₂ := Nat.dvd_gcd hrb₁ hrb₂
      rw [hcop.gcd_eq_one] at hdvd1
      exact hs₁.2.1.not_dvd_one hdvd1
    subst hb_eq
    by_contra hqne
    have hq₁P : q₁.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
    have hq₂P : q₂.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
    have hq₁_gt : m < q₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).1
    have hq₂_gt : m < q₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).1
    have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁P hq₂P).mpr hqne
    have hmul_dvd : q₁ * q₂ ∣ b₁ := hcop12.mul_dvd_of_dvd_of_dvd hq₁b₁ hq₂b₂
    have hb₁_Icc := Finset.mem_Icc.mp (hSadm.1 hb₁S)
    have hmul_le : q₁ * q₂ ≤ n := le_trans (Nat.le_of_dvd hb₁_Icc.1 hmul_dvd) hb₁_Icc.2
    have hn1 : n < 2 * p * q₁ := by
      simpa [mul_comm] using (Nat.div_lt_iff_lt_mul h2p_pos).mp hq₁_gt
    have hn2 : n < 2 * p * q₂ := by
      simpa [mul_comm] using (Nat.div_lt_iff_lt_mul h2p_pos).mp hq₂_gt
    have hnsq : n * n < (2 * p * q₁) * (2 * p * q₂) := Nat.mul_lt_mul'' hn1 hn2
    have hrew : (2 * p * q₁) * (2 * p * q₂) = (4 * p ^ 2) * (q₁ * q₂) := by ring
    rw [hrew] at hnsq
    have hupper : (4 * p ^ 2) * (q₁ * q₂) < n * (q₁ * q₂) :=
      Nat.mul_lt_mul_of_pos_right h4p2_lt (Nat.mul_pos hq₁P.pos hq₂P.pos)
    have hlt_n : n < q₁ * q₂ := Nat.lt_of_mul_lt_mul_left (lt_trans hnsq hupper)
    omega
  calc Bad.card = (Bad.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Finset.range (2 * p)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
    _ = 2 * p := Finset.card_range (2 * p)

lemma good_primes_ge_four {n p : ℕ} {S : Finset ℕ}
    (hSadm : Adm n S)
    (hSmax : ∀ T : Finset ℕ, Adm n T → (∑ a ∈ T, a) ≤ ∑ a ∈ S, a)
    (hn : 2 ^ 40 ≤ n) (hp_pos : 0 < p) (hp3 : p ^ 3 < n) :
    let m := n / (2 * p)
    4 ≤ (((Finset.Ioc m (2 * m)).filter Nat.Prime).filter (fun q => q ∈ S)).card := by
  classical
  intro m
  have h2p_pos : 0 < 2 * p := by omega
  have hm_ge : 2 ^ 24 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hn_lt : n < 2 ^ 24 * (2 * p) := (Nat.div_lt_iff_lt_mul h2p_pos).mp hlt
    have hn_lt' : n < 2 ^ 25 * p := by omega
    have hcube : n ^ 3 < (2 ^ 25 * p) ^ 3 := Nat.pow_lt_pow_left hn_lt' (by norm_num)
    have hrew : (2 ^ 25 * p) ^ 3 = 2 ^ 75 * p ^ 3 := by ring
    rw [hrew] at hcube
    have h75 : 2 ^ 75 * p ^ 3 < 2 ^ 75 * n := Nat.mul_lt_mul_of_pos_left hp3 (by positivity)
    have hn3_lt : n ^ 3 < 2 ^ 75 * n := lt_trans hcube h75
    have hn2_lt : n ^ 2 < 2 ^ 75 := by nlinarith
    have hn2_ge : 2 ^ 80 ≤ n ^ 2 := by
      have := Nat.pow_le_pow_left hn 2
      simpa [← pow_mul] using this
    omega
  have hp_le_sqrt : p ≤ Nat.sqrt (2 * m) + 1 := by
    have hdiv : n < 2 * p * (m + 1) := by
      have := Nat.lt_mul_div_succ n h2p_pos
      simpa only [m] using this
    have hp2_lt : p ^ 2 < 2 * (m + 1) := by
      have h1 : p * p ^ 2 < p * (2 * (m + 1)) := by
        calc p * p ^ 2 = p ^ 3 := by ring
          _ < n := hp3
          _ < 2 * p * (m + 1) := hdiv
          _ = p * (2 * (m + 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    by_contra hgt
    push Not at hgt
    have hs_lt : Nat.sqrt (2 * m) + 1 < p := by omega
    have h2m_lt : 2 * m < (Nat.sqrt (2 * m) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (2 * m)
    have hsq : (Nat.sqrt (2 * m) + 2) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  set P := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hP_ge : 2 * Nat.sqrt (2 * m) + 6 ≤ P.card := primes_in_Ioc_lower m hm_ge
  have hBad_le : (P.filter (fun q => q ∉ S)).card ≤ 2 * p :=
    bad_primes_card_le hSadm hSmax hn hp_pos hp3
  have hsplit : (P.filter (fun q => q ∈ S)).card + (P.filter (fun q => q ∉ S)).card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P) (p := fun q => q ∈ S)
  omega

lemma exists_four_small_prime_factors {n a : ℕ} (ha_pos : 0 < a) (ha_le : a ≤ n)
    (h6 : 6 ≤ a.primeFactors.card) :
    ∃ p : Fin 4 → ℕ,
      StrictMono p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, p i ∣ a) ∧
      2 ≤ p 0 ∧ 3 ≤ p 1 ∧ 5 ≤ p 2 ∧ 7 ≤ p 3 ∧
      (p 3) ^ 3 < n := by
  let e : Fin a.primeFactors.card ↪o ℕ := a.primeFactors.orderEmbOfFin rfl
  let p6 : Fin 6 → ℕ := fun i => e ⟨i.1, by omega⟩
  have hp6_mem : ∀ i : Fin 6, p6 i ∈ a.primeFactors := fun i =>
    Finset.orderEmbOfFin_mem a.primeFactors rfl ⟨i.1, by omega⟩
  have hp6_prime : ∀ i : Fin 6, (p6 i).Prime := fun i =>
    Nat.prime_of_mem_primeFactors (hp6_mem i)
  have hp6_dvd : ∀ i : Fin 6, p6 i ∣ a := fun i =>
    Nat.dvd_of_mem_primeFactors (hp6_mem i)
  have hp6_strict : StrictMono p6 := by
    intro i j hij
    exact e.strictMono (show (⟨i.1, by omega⟩ : Fin a.primeFactors.card) < ⟨j.1, by omega⟩ from hij)
  have hp0_ge : 2 ≤ p6 0 := (hp6_prime 0).two_le
  have hp1_ge : 3 ≤ p6 1 := by
    have := hp6_strict (by decide : (0 : Fin 6) < 1)
    omega
  have hp2_ge : 5 ≤ p6 2 := by
    have hlt := hp6_strict (by decide : (1 : Fin 6) < 2)
    have hne4 : p6 2 ≠ 4 := by
      intro h4
      have := hp6_prime 2
      rw [h4] at this
      norm_num at this
    omega
  have hp3_ge : 7 ≤ p6 3 := by
    have hlt := hp6_strict (by decide : (2 : Fin 6) < 3)
    have hne6 : p6 3 ≠ 6 := by
      intro h6'
      have := hp6_prime 3
      rw [h6'] at this
      norm_num at this
    omega
  have hp3_cube : (p6 3) ^ 3 < n := by
    have hlt34 : p6 3 < p6 4 := hp6_strict (by decide : (3 : Fin 6) < 4)
    have hlt45 : p6 4 < p6 5 := hp6_strict (by decide : (4 : Fin 6) < 5)
    have hcop34 : Nat.Coprime (p6 3) (p6 4) :=
      (Nat.coprime_primes (hp6_prime 3) (hp6_prime 4)).mpr (by omega)
    have hcop35 : Nat.Coprime (p6 3) (p6 5) :=
      (Nat.coprime_primes (hp6_prime 3) (hp6_prime 5)).mpr (by omega)
    have hcop45 : Nat.Coprime (p6 4) (p6 5) :=
      (Nat.coprime_primes (hp6_prime 4) (hp6_prime 5)).mpr (by omega)
    have hdvd34 : p6 3 * p6 4 ∣ a := hcop34.mul_dvd_of_dvd_of_dvd (hp6_dvd 3) (hp6_dvd 4)
    have hdvd345 : p6 3 * p6 4 * p6 5 ∣ a :=
      (hcop35.mul_left hcop45).mul_dvd_of_dvd_of_dvd hdvd34 (hp6_dvd 5)
    have hprod_le : p6 3 * p6 4 * p6 5 ≤ n := le_trans (Nat.le_of_dvd ha_pos hdvd345) ha_le
    have hcube_lt : (p6 3) ^ 3 < p6 3 * p6 4 * p6 5 := by
      have h1 : p6 3 * p6 3 < p6 3 * p6 4 := Nat.mul_lt_mul_of_pos_left hlt34 (hp6_prime 3).pos
      have h2 : (p6 3 * p6 3) * p6 3 < (p6 3 * p6 4) * p6 5 :=
        Nat.mul_lt_mul'' h1 (lt_trans hlt34 hlt45)
      simpa [pow_succ, mul_assoc] using h2
    exact lt_of_lt_of_le hcube_lt hprod_le
  refine ⟨fun i => p6 ⟨i.1, by omega⟩, ?_, ?_, ?_, hp0_ge, hp1_ge, hp2_ge, hp3_ge, hp3_cube⟩
  · intro i j hij
    exact hp6_strict (show (⟨i.1, by omega⟩ : Fin 6) < ⟨j.1, by omega⟩ from hij)
  · intro i
    exact hp6_prime ⟨i.1, by omega⟩
  · intro i
    exact hp6_dvd ⟨i.1, by omega⟩

lemma exists_injective_pick_four (G : Fin 4 → Finset ℕ) (hG : ∀ i, 4 ≤ (G i).card) :
    ∃ q : Fin 4 → ℕ, Function.Injective q ∧ ∀ i, q i ∈ G i := by
  classical
  have hne0 : (G 0).Nonempty := Finset.card_pos.mp (by have := hG 0; omega)
  obtain ⟨q0, hq0⟩ := hne0
  have hne1 : ((G 1).erase q0).Nonempty := by
    have h1 := hG 1
    have h2 : (G 1).card - 1 ≤ ((G 1).erase q0).card := Finset.pred_card_le_card_erase
    exact Finset.card_pos.mp (by omega)
  obtain ⟨q1, hq1'⟩ := hne1
  have hq1_ne0 : q1 ≠ q0 := (Finset.mem_erase.mp hq1').1
  have hq1 : q1 ∈ G 1 := (Finset.mem_erase.mp hq1').2
  have hne2 : (((G 2).erase q0).erase q1).Nonempty := by
    have h1 := hG 2
    have h2 : (G 2).card - 1 ≤ ((G 2).erase q0).card := Finset.pred_card_le_card_erase
    have h3 : ((G 2).erase q0).card - 1 ≤ (((G 2).erase q0).erase q1).card :=
      Finset.pred_card_le_card_erase
    exact Finset.card_pos.mp (by omega)
  obtain ⟨q2, hq2'⟩ := hne2
  have hq2_ne1 : q2 ≠ q1 := (Finset.mem_erase.mp hq2').1
  have hq2_ne0 : q2 ≠ q0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2').2).1
  have hq2 : q2 ∈ G 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2').2).2
  have hne3 : ((((G 3).erase q0).erase q1).erase q2).Nonempty := by
    have h1 := hG 3
    have h2 : (G 3).card - 1 ≤ ((G 3).erase q0).card := Finset.pred_card_le_card_erase
    have h3 : ((G 3).erase q0).card - 1 ≤ (((G 3).erase q0).erase q1).card :=
      Finset.pred_card_le_card_erase
    have h4 : (((G 3).erase q0).erase q1).card - 1 ≤
        ((((G 3).erase q0).erase q1).erase q2).card := Finset.pred_card_le_card_erase
    exact Finset.card_pos.mp (by omega)
  obtain ⟨q3, hq3'⟩ := hne3
  have hq3_ne2 : q3 ≠ q2 := (Finset.mem_erase.mp hq3').1
  have hq3_ne1 : q3 ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq3').2).1
  have hq3_ne0 : q3 ≠ q0 :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq3').2).2).1
  have hq3 : q3 ∈ G 3 :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq3').2).2).2
  let q : Fin 4 → ℕ := fun i =>
    match i.1 with
    | 0 => q0
    | 1 => q1
    | 2 => q2
    | _ => q3
  refine ⟨q, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Fin.ext
    interval_cases i <;> interval_cases j <;> dsimp only [q] at hij
    all_goals first | rfl | exact False.elim (hq1_ne0 hij) | exact False.elim (hq1_ne0 hij.symm)
                    | exact False.elim (hq2_ne0 hij) | exact False.elim (hq2_ne0 hij.symm)
                    | exact False.elim (hq2_ne1 hij) | exact False.elim (hq2_ne1 hij.symm)
                    | exact False.elim (hq3_ne0 hij) | exact False.elim (hq3_ne0 hij.symm)
                    | exact False.elim (hq3_ne1 hij) | exact False.elim (hq3_ne1 hij.symm)
                    | exact False.elim (hq3_ne2 hij) | exact False.elim (hq3_ne2 hij.symm)
  · intro ⟨i, hi⟩
    interval_cases i
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3

lemma swap_sum_strict_gt {n a : ℕ} {p q : Fin 4 → ℕ}
    (ha_le : a ≤ n)
    (hp0 : 2 ≤ p 0) (hp1 : 3 ≤ p 1) (hp2 : 5 ≤ p 2) (hp3 : 7 ≤ p 3)
    (h2pq : ∀ i : Fin 4, n < 2 * p i * q i) :
    a + ∑ i : Fin 4, q i < ∑ i : Fin 4, p i * q i := by
  have h0 : 105 * n < 420 * ((p 0 - 1) * q 0) := by
    have h1 : p 0 ≤ 2 * (p 0 - 1) := by omega
    calc 105 * n < 105 * (2 * p 0 * q 0) := Nat.mul_lt_mul_of_pos_left (h2pq 0) (by norm_num)
      _ = 210 * (p 0 * q 0) := by ring
      _ ≤ 210 * (2 * (p 0 - 1) * q 0) :=
          Nat.mul_le_mul_left 210 (Nat.mul_le_mul_right (q 0) h1)
      _ = 420 * ((p 0 - 1) * q 0) := by ring
  have h1 : 140 * n < 420 * ((p 1 - 1) * q 1) := by
    have h1' : 2 * p 1 ≤ 3 * (p 1 - 1) := by omega
    calc 140 * n < 140 * (2 * p 1 * q 1) := Nat.mul_lt_mul_of_pos_left (h2pq 1) (by norm_num)
      _ = 140 * ((2 * p 1) * q 1) := by ring
      _ ≤ 140 * ((3 * (p 1 - 1)) * q 1) :=
          Nat.mul_le_mul_left 140 (Nat.mul_le_mul_right (q 1) h1')
      _ = 420 * ((p 1 - 1) * q 1) := by ring
  have h2 : 168 * n < 420 * ((p 2 - 1) * q 2) := by
    have h1' : 4 * p 2 ≤ 5 * (p 2 - 1) := by omega
    calc 168 * n < 168 * (2 * p 2 * q 2) := Nat.mul_lt_mul_of_pos_left (h2pq 2) (by norm_num)
      _ = 84 * ((4 * p 2) * q 2) := by ring
      _ ≤ 84 * ((5 * (p 2 - 1)) * q 2) :=
          Nat.mul_le_mul_left 84 (Nat.mul_le_mul_right (q 2) h1')
      _ = 420 * ((p 2 - 1) * q 2) := by ring
  have h3 : 180 * n < 420 * ((p 3 - 1) * q 3) := by
    have h1' : 6 * p 3 ≤ 7 * (p 3 - 1) := by omega
    calc 180 * n < 180 * (2 * p 3 * q 3) := Nat.mul_lt_mul_of_pos_left (h2pq 3) (by norm_num)
      _ = 60 * ((6 * p 3) * q 3) := by ring
      _ ≤ 60 * ((7 * (p 3 - 1)) * q 3) :=
          Nat.mul_le_mul_left 60 (Nat.mul_le_mul_right (q 3) h1')
      _ = 420 * ((p 3 - 1) * q 3) := by ring
  have hsub_eq : ∀ i : Fin 4, 1 ≤ p i → (p i - 1) * q i + q i = p i * q i := by
    intro i hp_ge1
    calc (p i - 1) * q i + q i = (p i - 1 + 1) * q i := by ring
      _ = p i * q i := by rw [Nat.sub_add_cancel hp_ge1]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have e0 := hsub_eq 0 (by omega)
  have e1 := hsub_eq 1 (by omega)
  have e2 := hsub_eq 2 (by omega)
  have e3 := hsub_eq 3 (by omega)
  linarith only [h0, h1, h2, h3, ha_le, e0, e1, e2, e3]

lemma no_six_primeFactors_in_maximizer {n : ℕ} (hn : 2 ^ 40 ≤ n) {S : Finset ℕ}
    (hSadm : Adm n S)
    (hSmax : ∀ T : Finset ℕ, Adm n T → (∑ a ∈ T, a) ≤ ∑ a ∈ S, a)
    {a : ℕ} (haS : a ∈ S) (h6 : 6 ≤ a.primeFactors.card) : False := by
  classical
  have ha_Icc := Finset.mem_Icc.mp (hSadm.1 haS)
  obtain ⟨p, hp_strict, hp_prime, hp_dvd, hp0_ge, hp1_ge, hp2_ge, hp3_ge, hp3_cube⟩ :=
    exists_four_small_prime_factors (by omega) ha_Icc.2 h6
  have hpi_le_p3 : ∀ i : Fin 4, p i ≤ p 3 := by
    intro i
    exact hp_strict.monotone (Fin.le_last i)
  have hpi_cube : ∀ i : Fin 4, (p i) ^ 3 < n := fun i =>
    lt_of_le_of_lt (Nat.pow_le_pow_left (hpi_le_p3 i) 3) hp3_cube
  let Good : Fin 4 → Finset ℕ := fun i =>
    let mi := n / (2 * p i)
    ((Finset.Ioc mi (2 * mi)).filter Nat.Prime).filter (fun q => q ∈ S)
  have hGood_ge : ∀ i : Fin 4, 4 ≤ (Good i).card := fun i =>
    good_primes_ge_four hSadm hSmax hn (hp_prime i).pos (hpi_cube i)
  obtain ⟨q, hq_inj, hq_mem⟩ := exists_injective_pick_four Good hGood_ge
  have hq_S : ∀ i : Fin 4, q i ∈ S := fun i => (Finset.mem_filter.mp (hq_mem i)).2
  have hq_prime : ∀ i : Fin 4, (q i).Prime :=
    fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp (hq_mem i)).1).2
  have hq_Ioc : ∀ i : Fin 4, n / (2 * p i) < q i ∧ q i ≤ 2 * (n / (2 * p i)) :=
    fun i => Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hq_mem i)).1).1
  have h2pq_gt : ∀ i : Fin 4, n < 2 * p i * q i := by
    intro i
    have hpos : 0 < 2 * p i := by have := (hp_prime i).pos; omega
    simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hpos).mp (hq_Ioc i).1
  have hpq_le : ∀ i : Fin 4, p i * q i ≤ n := by
    intro i
    have h1 : 2 * p i * (n / (2 * p i)) ≤ n := Nat.mul_div_le n (2 * p i)
    have h2 : p i * q i ≤ p i * (2 * (n / (2 * p i))) :=
      Nat.mul_le_mul_left (p i) (hq_Ioc i).2
    nlinarith
  have hq_gt_p3 : ∀ i : Fin 4, p 3 < q i := by
    intro i
    have h1 : (p 3) ^ 3 < 2 * p 3 * q i := by
      calc (p 3) ^ 3 < n := hp3_cube
        _ < 2 * p i * q i := h2pq_gt i
        _ ≤ 2 * p 3 * q i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hpi_le_p3 i))
    have h2 : p 3 * (p 3 * p 3) < p 3 * (2 * q i) := by nlinarith
    have h3 : p 3 * p 3 < 2 * q i := Nat.lt_of_mul_lt_mul_left h2
    nlinarith
  have hp_ne_q : ∀ i j : Fin 4, p i ≠ q j := by
    intro i j
    have h1 := hpi_le_p3 i
    have h2 := hq_gt_p3 j
    omega
  have hq_ne_a : ∀ i : Fin 4, q i ≠ a := by
    intro i heq
    have h1 : (q i).primeFactors.card = 1 := by
      rw [(hq_prime i).primeFactors, Finset.card_singleton]
    rw [heq] at h1
    omega
  have hpq_cop : ∀ i j : Fin 4, i ≠ j → Nat.Coprime (p i * q i) (p j * q j) := by
    intro i j hij
    have hpp : Nat.Coprime (p i) (p j) :=
      (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr (fun h => hij (hp_strict.injective h))
    have hpq1 : Nat.Coprime (p i) (q j) :=
      (Nat.coprime_primes (hp_prime i) (hq_prime j)).mpr (hp_ne_q i j)
    have hqp : Nat.Coprime (q i) (p j) :=
      (Nat.coprime_primes (hq_prime i) (hp_prime j)).mpr (hp_ne_q j i).symm
    have hqq : Nat.Coprime (q i) (q j) :=
      (Nat.coprime_primes (hq_prime i) (hq_prime j)).mpr (fun h => hij (hq_inj h))
    exact (hpp.mul_right hpq1).mul_left (hqp.mul_right hqq)
  have hpq_inj : Function.Injective (fun i : Fin 4 => p i * q i) := by
    intro i j heq
    dsimp only at heq
    by_contra hij
    have hcop := hpq_cop i j hij
    rw [heq, Nat.coprime_self] at hcop
    have h1 : 2 ≤ p j := (hp_prime j).two_le
    have h2 : 2 ≤ q j := (hq_prime j).two_le
    nlinarith
  let R : Finset ℕ := insert a (Finset.univ.image q)
  let Nset : Finset ℕ := Finset.univ.image (fun i : Fin 4 => p i * q i)
  let S' : Finset ℕ := (S \ R) ∪ Nset
  have hR_sub : R ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact haS
    · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      exact hq_S i
  have hcop_SR_N : ∀ x ∈ S \ R, ∀ i : Fin 4, Nat.Coprime x (p i * q i) := by
    intro x hx i
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
    have hxa : x ≠ a := fun h => hxR (Finset.mem_insert.mpr (Or.inl h))
    have hxq : x ≠ q i := fun h =>
      hxR (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
    have hcop_a : Nat.Coprime x a := hSadm.2 x hxS a haS hxa
    have hcop_p : Nat.Coprime x (p i) := hcop_a.coprime_dvd_right (hp_dvd i)
    have hcop_q : Nat.Coprime x (q i) := hSadm.2 x hxS (q i) (hq_S i) hxq
    exact hcop_p.mul_right hcop_q
  have hdisj_SR_N : Disjoint (S \ R) Nset := by
    rw [Finset.disjoint_left]
    intro x hxSR hxN
    rcases Finset.mem_image.mp hxN with ⟨i, _, rfl⟩
    have hcop := hcop_SR_N (p i * q i) hxSR i
    rw [Nat.coprime_self] at hcop
    have h1 : 2 ≤ p i := (hp_prime i).two_le
    have h2 : 2 ≤ q i := (hq_prime i).two_le
    nlinarith
  have hS'_adm : Adm n S' := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxSR | hxN
      · exact hSadm.1 (Finset.mem_sdiff.mp hxSR).1
      · rcases Finset.mem_image.mp hxN with ⟨i, _, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hp_prime i).pos (hq_prime i).pos, hpq_le i⟩
    · intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hxSR | hxN <;>
        rcases Finset.mem_union.mp hy with hySR | hyN
      · exact hSadm.2 x (Finset.mem_sdiff.mp hxSR).1 y (Finset.mem_sdiff.mp hySR).1 hne
      · rcases Finset.mem_image.mp hyN with ⟨i, _, rfl⟩
        exact hcop_SR_N x hxSR i
      · rcases Finset.mem_image.mp hxN with ⟨i, _, rfl⟩
        exact (hcop_SR_N y hySR i).symm
      · rcases Finset.mem_image.mp hxN with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hyN with ⟨j, _, rfl⟩
        exact hpq_cop i j (fun h => hne (by rw [h]))
  have ha_not_qimg : a ∉ Finset.univ.image q := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, heq⟩
    exact hq_ne_a i heq
  have hsum_R : ∑ x ∈ R, x = a + ∑ i : Fin 4, q i := by
    rw [Finset.sum_insert ha_not_qimg, Finset.sum_image (fun i _ j _ h => hq_inj h)]
  have hsum_N : ∑ x ∈ Nset, x = ∑ i : Fin 4, p i * q i := by
    rw [Finset.sum_image (fun i _ j _ h => hpq_inj h)]
  have hgain : a + ∑ i : Fin 4, q i < ∑ i : Fin 4, p i * q i :=
    swap_sum_strict_gt ha_Icc.2 hp0_ge hp1_ge hp2_ge hp3_ge h2pq_gt
  have hsum_S : ∑ x ∈ S, x = (∑ x ∈ S \ R, x) + ∑ x ∈ R, x :=
    (Finset.sum_sdiff hR_sub).symm
  have hsum_S' : ∑ x ∈ S', x = (∑ x ∈ S \ R, x) + ∑ x ∈ Nset, x :=
    Finset.sum_union hdisj_SR_N
  have hle_max : ∑ x ∈ S', x ≤ ∑ x ∈ S, x := hSmax S' hS'_adm
  rw [hsum_S', hsum_S, hsum_N, hsum_R] at hle_max
  omega

end Erdos879

theorem Conjectures.Cuts.Refute9879674acc2e932028806c5d : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let adm (n : ℕ) (S : Finset ℕ) := S ⊆ Finset.Icc 1 n ∧
  ∀ a ∈ S, ∀ b ∈ S, a≠b → Nat.Coprime a b;
let G (n : ℕ) := sSup {m : ℕ | ∃ S : Finset ℕ, adm n S ∧ m=∑ a ∈ S, a};
let H (n : ℕ) := (∑ p ∈ (Finset.range n).filter Nat.Prime, p) + n * Nat.primeCounting (Nat.sqrt n);
(∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (H n : ℝ)-(n : ℝ)^(1+ε) < G n) ∧
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, adm n S →
    (∑ a ∈ S, a)=G n → ∃ a ∈ S, k ≤ a.primeFactors.card
)) := by
  intro h
  have h2 := h.2 6 (by norm_num)
  rw [Filter.eventually_atTop] at h2
  obtain ⟨N0, hN0⟩ := h2
  let n : ℕ := max N0 (2 ^ 40)
  have hn_N0 : N0 ≤ n := le_max_left _ _
  have hn_40 : 2 ^ 40 ≤ n := le_max_right _ _
  obtain ⟨S, hSadm, hSeq, hSmax⟩ := Erdos879.exists_maximizer n
  have hSadm' : S ⊆ Finset.Icc 1 n ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b := hSadm
  obtain ⟨a, haS, h6⟩ := hN0 n hn_N0 S hSadm' hSeq
  exact Erdos879.no_six_primeFactors_in_maximizer hn_40 hSadm hSmax haS h6
