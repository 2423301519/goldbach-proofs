import Mathlib

namespace Erdos870

open Filter

section Section1_Filler

def reps (k : ℕ) (A : Set ℕ) (n : ℕ) : Set (Multiset ℕ) :=
  {S : Multiset ℕ | S.card ≤ k ∧ (∀ a ∈ S, a ∈ A) ∧ S.sum = n}

def basis (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (reps k A n).Nonempty

lemma reps_finite (k : ℕ) (A : Set ℕ) (n : ℕ) : (reps k A n).Finite := by
  classical
  let big : Finset (Multiset ℕ) :=
    (Finset.range (k + 1)).biUnion (fun j =>
      (Finset.univ : Finset (Fin j → Fin (n + 1))).image
        (fun f => ((List.ofFn (fun i => (f i).val) : List ℕ) : Multiset ℕ)))
  refine (big.finite_toSet).subset ?_
  intro S hS
  rcases hS with ⟨hcard, _, hsum⟩
  let L : List ℕ := S.toList
  have hLS : (L : Multiset ℕ) = S := Multiset.coe_toList S
  rw [Finset.mem_coe, Finset.mem_biUnion]
  have hlen : L.length ≤ k := by
    have : L.length = S.card := Multiset.length_toList S
    omega
  refine ⟨L.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), ?_⟩
  rw [Finset.mem_image]
  let f : Fin L.length → Fin (n + 1) := fun i =>
    ⟨L.get i, by
      have hmem : L.get i ∈ S := by
        rw [← hLS]
        exact Multiset.mem_coe.mpr (List.get_mem L i)
      have hle : L.get i ≤ S.sum := Multiset.le_sum_of_mem hmem
      omega⟩
  refine ⟨f, Finset.mem_univ f, ?_⟩
  have hof : List.ofFn (fun i => (f i).val) = L := by
    dsimp [f]
    exact List.ofFn_get L
  rw [hof, hLS]

lemma multiset_map_mul_sum (M : ℕ) (U : Multiset ℕ) :
    (U.map (fun x => M * x)).sum = M * U.sum := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

lemma multiset_map_6a_add_sum (c : ℕ) (U : Multiset ℕ) :
    (U.map (fun a => 6 * a + c)).sum = 6 * U.sum + c * U.card := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    ring

lemma multiset_sum_le_card_mul (B : ℕ) (T : Multiset ℕ) (h : ∀ x ∈ T, x ≤ B) :
    T.sum ≤ T.card * B := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha : a ≤ B := h a (by simp)
    have ihs : s.sum ≤ s.card * B := ih (fun x hx => h x (by simp [hx]))
    have : (s.card + 1) * B = s.card * B + B := by ring
    omega

lemma multiset_dvd_sum (M : ℕ) (T : Multiset ℕ) (h : ∀ x ∈ T, M ∣ x) : M ∣ T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact dvd_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma pair_ms_inj {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (heq : (a₁ ::ₘ b₁ ::ₘ 0 : Multiset ℕ) = a₂ ::ₘ b₂ ::ₘ 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    have := congr_arg Multiset.sum heq
    simpa using this
  have hm₁ : a₁ ∈ (a₂ ::ₘ b₂ ::ₘ 0 : Multiset ℕ) := by
    rw [← heq]
    simp
  have hm₂ : a₂ ∈ (a₁ ::ₘ b₁ ::ₘ 0 : Multiset ℕ) := by
    rw [heq]
    simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm₁ hm₂
  omega

lemma pair_mod_16L (L s : ℕ) (hs : s < 16 * L) :
    ∃ (Us : Finset (Multiset ℕ)), Us.card = L ∧
      ∀ U ∈ Us, U.card = 2 ∧ (∀ a ∈ U, a ≤ 10 * L) ∧ HMod.hMod U.sum (16 * L) = s := by
  classical
  by_cases hge : 2 * L ≤ s
  · let f : ℕ → Multiset ℕ := fun i =>
      let a := (s - 10 * L) + i
      a ::ₘ (s - a) ::ₘ 0
    refine ⟨(Finset.range L).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
      have hlt₁ : (s - 10 * L) + i₁ < s - ((s - 10 * L) + i₁) := by omega
      have hlt₂ : (s - 10 * L) + i₂ < s - ((s - 10 * L) + i₂) := by omega
      have hp := pair_ms_inj hlt₁ hlt₂ heq
      omega
    · intro U hU
      rw [Finset.mem_image] at hU
      rcases hU with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      refine ⟨by simp [f], ?_, ?_⟩
      · intro x hx
        simp only [f, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        omega
      · have hsum : (f i).sum = s := by
          simp only [f, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          omega
        rw [hsum, Nat.mod_eq_of_lt hs]
  · let f : ℕ → Multiset ℕ := fun i =>
      let a := s + 6 * L + i
      a ::ₘ (10 * L - i) ::ₘ 0
    refine ⟨(Finset.range L).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
      have hlt₁ : s + 6 * L + i₁ < 10 * L - i₁ := by omega
      have hlt₂ : s + 6 * L + i₂ < 10 * L - i₂ := by omega
      have hp := pair_ms_inj hlt₁ hlt₂ heq
      omega
    · intro U hU
      rw [Finset.mem_image] at hU
      rcases hU with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      refine ⟨by simp [f], ?_, ?_⟩
      · intro x hx
        simp only [f, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        omega
      · have hsum : (f i).sum = s + 16 * L := by
          simp only [f, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

def fillerFinset (L : ℕ) : Finset ℕ :=
  ((Finset.range (10 * L + 1)).image (fun a => 6 * a + 1)) ∪
  ((Finset.range (10 * L + 1)).image (fun b => 6 * b + 3))

lemma mem_fillerFinset_iff (L f : ℕ) :
    f ∈ fillerFinset L ↔
      (∃ a ≤ 10 * L, f = 6 * a + 1) ∨ (∃ b ≤ 10 * L, f = 6 * b + 3) := by
  simp only [fillerFinset, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, by omega, rfl⟩
    · exact Or.inr ⟨b, by omega, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, by omega, rfl⟩
    · exact Or.inr ⟨b, by omega, rfl⟩

lemma filler_le (L f : ℕ) (hf : f ∈ fillerFinset L) : f ≤ 60 * L + 3 := by
  rw [mem_fillerFinset_iff] at hf
  rcases hf with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;> omega

lemma filler_mod_6 (L f : ℕ) (hf : f ∈ fillerFinset L) :
    HMod.hMod f 6 = 1 ∨ HMod.hMod f 6 = 3 := by
  rw [mem_fillerFinset_iff] at hf
  rcases hf with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
  · left
    omega
  · right
    omega

lemma filler_mod_M_ne_zero (L f : ℕ) (hf : f ∈ fillerFinset L) :
    HMod.hMod f (96 * L) ≠ 0 := by
  intro h0
  have hdvd : 96 * L ∣ f := Nat.dvd_of_mod_eq_zero h0
  have hdvd6 : 6 ∣ f := dvd_trans ⟨16 * L, by ring⟩ hdvd
  have hm6 : HMod.hMod f 6 = 0 := Nat.mod_eq_zero_of_dvd hdvd6
  have h13 := filler_mod_6 L f hf
  omega

lemma map_6a_add_inj (c : ℕ) :
    Function.Injective (fun U : Multiset ℕ => U.map (fun a => 6 * a + c)) := by
  intro U₁ U₂ h
  have h1 : (U₁.map (fun a => 6 * a + c)).map (fun y => (y - c) / 6) =
      (U₂.map (fun a => 6 * a + c)).map (fun y => (y - c) / 6) := congr_arg _ h
  simp only [Multiset.map_map, Function.comp_def] at h1
  have hsimp : (fun x => (6 * x + c - c) / 6) = id := by
    funext x
    simp only [id_eq]
    omega
  simpa [hsimp] using h1

lemma filler_reps (L r : ℕ) (hL : 1 ≤ L) (hr : r < 96 * L) :
    ∃ Ts : Finset (Multiset ℕ), Ts.card = L ∧
      ∀ T ∈ Ts, T.card ≤ 3 ∧ (∀ f ∈ T, f ∈ fillerFinset L) ∧
        HMod.hMod T.sum (96 * L) = r ∧ T.sum ≤ 180 * L + 9 := by
  classical
  let c := r / 6
  let j := HMod.hMod r 6
  have hc : c < 16 * L := by
    dsimp [c]
    exact Nat.div_lt_of_lt_mul (by omega)
  have hj : j < 6 := Nat.mod_lt r (by decide)
  have hr_eq : 6 * c + j = r := by
    dsimp [c, j]
    exact Nat.div_add_mod r 6
  let c' := if c = 0 then 16 * L - 1 else c - 1
  have hc' : c' < 16 * L := by
    dsimp [c']
    split_ifs <;> omega
  have hc'_add : HMod.hMod (c' + 1) (16 * L) = c := by
    dsimp [c']
    split_ifs with h0
    · rw [show 16 * L - 1 + 1 = 16 * L by omega, Nat.mod_self, h0]
    · rw [show c - 1 + 1 = c by omega, Nat.mod_eq_of_lt hc]
  have hbound : ∀ T : Multiset ℕ, T.card ≤ 3 → (∀ f ∈ T, f ∈ fillerFinset L) →
      T.sum ≤ 180 * L + 9 := by
    intro T hcard hmem
    have h1 := multiset_sum_le_card_mul (60 * L + 3) T (fun f hf => filler_le L f (hmem f hf))
    have h2 : T.card * (60 * L + 3) ≤ 3 * (60 * L + 3) := Nat.mul_le_mul_right _ hcard
    omega
  have hmod_mul6 : ∀ x y : ℕ, HMod.hMod x (16 * L) = y → y < 16 * L →
      HMod.hMod (6 * x) (96 * L) = 6 * y := by
    intro x y hxy _
    have h1 : 96 * L = 6 * (16 * L) := by ring
    rw [h1, Nat.mul_mod_mul_left, hxy]
  have hmod_mul6_add : ∀ x y d : ℕ, HMod.hMod x (16 * L) = y → y < 16 * L → d < 6 →
      HMod.hMod (6 * x + d) (96 * L) = 6 * y + d := by
    intro x y d hxy hy hd
    have hdiv := Nat.div_add_mod x (16 * L)
    rw [hxy] at hdiv
    have hrewrite : 6 * x + d = (6 * y + d) + (96 * L) * (x / (16 * L)) := by
      have : 6 * (16 * L * (x / (16 * L)) + y) = 6 * y + 96 * L * (x / (16 * L)) := by ring
      omega
    rw [hrewrite, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj_cases with hj0 | hj1 | hj2 | hj3 | hj4 | hj5
  · rcases pair_mod_16L L c' hc' with ⟨Us, hcard, hUs⟩
    let g : Multiset ℕ → Multiset ℕ := fun U => U.map (fun a => 6 * a + 3)
    refine ⟨Us.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (map_6a_add_inj 3), hcard]
    · intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨U, hU, rfl⟩
      rcases hUs U hU with ⟨hUc, hUle, hUmod⟩
      have hTc : (g U).card ≤ 3 := by simp [g, hUc]
      have hTm : ∀ f ∈ g U, f ∈ fillerFinset L := by
        intro f hf
        simp only [g, Multiset.mem_map] at hf
        rcases hf with ⟨a, ha, rfl⟩
        rw [mem_fillerFinset_iff]
        exact Or.inr ⟨a, hUle a ha, rfl⟩
      refine ⟨hTc, hTm, ?_, hbound _ hTc hTm⟩
      have hsum : (g U).sum = 6 * (U.sum + 1) := by
        rw [show g U = U.map (fun a => 6 * a + 3) from rfl, multiset_map_6a_add_sum, hUc]
        ring
      rw [hsum]
      have hmod1 : HMod.hMod (U.sum + 1) (16 * L) = c := by
        rw [Nat.add_mod, hUmod, Nat.mod_eq_of_lt (by omega : 1 < 16 * L), hc'_add]
      rw [hmod_mul6 _ c hmod1 hc]
      omega
  · rcases pair_mod_16L L c' hc' with ⟨Us, hcard, hUs⟩
    let g : Multiset ℕ → Multiset ℕ := fun U => 1 ::ₘ U.map (fun a => 6 * a + 3)
    have hginj : Function.Injective g := by
      intro U₁ U₂ h
      exact map_6a_add_inj 3 ((Multiset.cons_inj_right 1).mp h)
    refine ⟨Us.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hginj, hcard]
    · intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨U, hU, rfl⟩
      rcases hUs U hU with ⟨hUc, hUle, hUmod⟩
      have hTc : (g U).card ≤ 3 := by simp [g, hUc]
      have hTm : ∀ f ∈ g U, f ∈ fillerFinset L := by
        intro f hf
        simp only [g, Multiset.mem_cons, Multiset.mem_map] at hf
        rcases hf with rfl | ⟨a, ha, rfl⟩
        · rw [mem_fillerFinset_iff]
          exact Or.inl ⟨0, by omega, by omega⟩
        · rw [mem_fillerFinset_iff]
          exact Or.inr ⟨a, hUle a ha, rfl⟩
      refine ⟨hTc, hTm, ?_, hbound _ hTc hTm⟩
      have hsum : (g U).sum = 6 * (U.sum + 1) + 1 := by
        simp only [g, Multiset.sum_cons, multiset_map_6a_add_sum, hUc]
        ring
      rw [hsum]
      have hmod1 : HMod.hMod (U.sum + 1) (16 * L) = c := by
        rw [Nat.add_mod, hUmod, Nat.mod_eq_of_lt (by omega : 1 < 16 * L), hc'_add]
      rw [hmod_mul6_add _ c 1 hmod1 hc (by decide)]
      omega
  · rcases pair_mod_16L L c hc with ⟨Us, hcard, hUs⟩
    let g : Multiset ℕ → Multiset ℕ := fun U => U.map (fun a => 6 * a + 1)
    refine ⟨Us.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (map_6a_add_inj 1), hcard]
    · intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨U, hU, rfl⟩
      rcases hUs U hU with ⟨hUc, hUle, hUmod⟩
      have hTc : (g U).card ≤ 3 := by simp [g, hUc]
      have hTm : ∀ f ∈ g U, f ∈ fillerFinset L := by
        intro f hf
        simp only [g, Multiset.mem_map] at hf
        rcases hf with ⟨a, ha, rfl⟩
        rw [mem_fillerFinset_iff]
        exact Or.inl ⟨a, hUle a ha, rfl⟩
      refine ⟨hTc, hTm, ?_, hbound _ hTc hTm⟩
      have hsum : (g U).sum = 6 * U.sum + 2 := by
        rw [show g U = U.map (fun a => 6 * a + 1) from rfl, multiset_map_6a_add_sum, hUc]
      rw [hsum, hmod_mul6_add _ c 2 hUmod hc (by decide)]
      rw [show 6 * c + 2 = r by omega]
  · rcases pair_mod_16L L c hc with ⟨Us, hcard, hUs⟩
    let g : Multiset ℕ → Multiset ℕ := fun U => 1 ::ₘ U.map (fun a => 6 * a + 1)
    have hginj : Function.Injective g := by
      intro U₁ U₂ h
      exact map_6a_add_inj 1 ((Multiset.cons_inj_right 1).mp h)
    refine ⟨Us.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hginj, hcard]
    · intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨U, hU, rfl⟩
      rcases hUs U hU with ⟨hUc, hUle, hUmod⟩
      have hTc : (g U).card ≤ 3 := by simp [g, hUc]
      have hTm : ∀ f ∈ g U, f ∈ fillerFinset L := by
        intro f hf
        simp only [g, Multiset.mem_cons, Multiset.mem_map] at hf
        rcases hf with rfl | ⟨a, ha, rfl⟩
        · rw [mem_fillerFinset_iff]
          exact Or.inl ⟨0, by omega, by omega⟩
        · rw [mem_fillerFinset_iff]
          exact Or.inl ⟨a, hUle a ha, rfl⟩
      refine ⟨hTc, hTm, ?_, hbound _ hTc hTm⟩
      have hsum : (g U).sum = 6 * U.sum + 3 := by
        simp only [g, Multiset.sum_cons, multiset_map_6a_add_sum, hUc]
        ring
      rw [hsum, hmod_mul6_add _ c 3 hUmod hc (by decide)]
      omega
  · by_cases hge : 2 * L ≤ c
    · let g : ℕ → Multiset ℕ := fun i =>
        let a := (c - 10 * L) + i
        (6 * a + 1) ::ₘ (6 * (c - a) + 3) ::ₘ 0
      refine ⟨(Finset.range L).image g, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
        have hlt₁ : 6 * ((c - 10 * L) + i₁) + 1 < 6 * (c - ((c - 10 * L) + i₁)) + 3 := by omega
        have hlt₂ : 6 * ((c - 10 * L) + i₂) + 1 < 6 * (c - ((c - 10 * L) + i₂)) + 3 := by omega
        have hp := pair_ms_inj hlt₁ hlt₂ heq
        omega
      · intro T hT
        rw [Finset.mem_image] at hT
        rcases hT with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        have hTc : (g i).card ≤ 3 := by simp [g]
        have hTm : ∀ f ∈ g i, f ∈ fillerFinset L := by
          intro f hf
          simp only [g, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hf
          rw [mem_fillerFinset_iff]
          rcases hf with rfl | rfl
          · exact Or.inl ⟨(c - 10 * L) + i, by omega, rfl⟩
          · exact Or.inr ⟨c - ((c - 10 * L) + i), by omega, rfl⟩
        refine ⟨hTc, hTm, ?_, hbound _ hTc hTm⟩
        have hsum : (g i).sum = 6 * c + 4 := by
          simp only [g, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          omega
        rw [hsum, show 6 * c + 4 = r by omega, Nat.mod_eq_of_lt hr]
    · let g : ℕ → Multiset ℕ := fun i =>
        let a := c + 6 * L + i
        (6 * a + 1) ::ₘ (6 * (10 * L - i) + 3) ::ₘ 0
      refine ⟨(Finset.range L).image g, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
        have hlt₁ : 6 * (c + 6 * L + i₁) + 1 < 6 * (10 * L - i₁) + 3 := by omega
        have hlt₂ : 6 * (c + 6 * L + i₂) + 1 < 6 * (10 * L - i₂) + 3 := by omega
        have hp := pair_ms_inj hlt₁ hlt₂ heq
        omega
      · intro T hT
        rw [Finset.mem_image] at hT
        rcases hT with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        have hTc : (g i).card ≤ 3 := by simp [g]
        have hTm : ∀ f ∈ g i, f ∈ fillerFinset L := by
          intro f hf
          simp only [g, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hf
          rw [mem_fillerFinset_iff]
          rcases hf with rfl | rfl
          · exact Or.inl ⟨c + 6 * L + i, by omega, rfl⟩
          · exact Or.inr ⟨10 * L - i, by omega, rfl⟩
        refine ⟨hTc, hTm, ?_, hbound _ hTc hTm⟩
        have hsum : (g i).sum = r + 96 * L := by
          simp only [g, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · rcases pair_mod_16L L c hc with ⟨Us, hcard, hUs⟩
    let g : Multiset ℕ → Multiset ℕ := fun U => 3 ::ₘ U.map (fun a => 6 * a + 1)
    have hginj : Function.Injective g := by
      intro U₁ U₂ h
      exact map_6a_add_inj 1 ((Multiset.cons_inj_right 3).mp h)
    refine ⟨Us.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hginj, hcard]
    · intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨U, hU, rfl⟩
      rcases hUs U hU with ⟨hUc, hUle, hUmod⟩
      have hTc : (g U).card ≤ 3 := by simp [g, hUc]
      have hTm : ∀ f ∈ g U, f ∈ fillerFinset L := by
        intro f hf
        simp only [g, Multiset.mem_cons, Multiset.mem_map] at hf
        rcases hf with rfl | ⟨a, ha, rfl⟩
        · rw [mem_fillerFinset_iff]
          exact Or.inr ⟨0, by omega, by omega⟩
        · rw [mem_fillerFinset_iff]
          exact Or.inl ⟨a, hUle a ha, rfl⟩
      refine ⟨hTc, hTm, ?_, hbound _ hTc hTm⟩
      have hsum : (g U).sum = 6 * U.sum + 5 := by
        simp only [g, Multiset.sum_cons, multiset_map_6a_add_sum, hUc]
        ring
      rw [hsum, hmod_mul6_add _ c 5 hUmod hc (by decide)]
      omega

lemma multiset_mod2_eq_card_mod2 {L : ℕ} {T : Multiset ℕ}
    (hmem : ∀ f ∈ T, f ∈ fillerFinset L) :
    HMod.hMod T.sum 2 = HMod.hMod T.card 2 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have hfm : HMod.hMod f 2 = 1 := by
      have h6 := filler_mod_6 L f (hmem f (by simp))
      omega
    have ih' := ih (fun x hx => hmem x (by simp [hx]))
    omega

lemma rstar_isolation (L m : ℕ) (S : Set ℕ) (hL : 1 ≤ L)
    (hm : 5 * (60 * L + 3) < 96 * L * m)
    {W : Multiset ℕ}
    (hW : W ∈ reps 5 (((fun x => 96 * L * x) '' S) ∪ (fillerFinset L : Set ℕ))
        (96 * L * m + (96 * L - 1))) :
    ∃ U ∈ reps 2 S m, U.map (fun x => 96 * L * x) =
      W.filter (fun x => HMod.hMod x (96 * L) = 0) := by
  classical
  let M := 96 * L
  have hMpos : 0 < M := by dsimp [M]; omega
  rcases hW with ⟨hcard, hmem, hsum⟩
  let W_S := W.filter (fun x => HMod.hMod x M = 0)
  let T := W.filter (fun x => ¬ (HMod.hMod x M = 0))
  have hsplit : W_S + T = W := Multiset.filter_add_not _ W
  have hcard_split : W_S.card + T.card = W.card := by
    rw [← Multiset.card_add, hsplit]
  have hsum_split : W_S.sum + T.sum = M * m + (M - 1) := by
    rw [← Multiset.sum_add, hsplit, hsum]
  have hT_mem : ∀ f ∈ T, f ∈ fillerFinset L := by
    intro f hf
    rw [Multiset.mem_filter] at hf
    rcases hmem f hf.1 with ⟨x, _, rfl⟩ | hff
    · exfalso
      exact hf.2 (Nat.mul_mod_right M x)
    · exact hff
  have hWS_mem : ∀ y ∈ W_S, ∃ x ∈ S, M * x = y := by
    intro y hy
    rw [Multiset.mem_filter] at hy
    rcases hmem y hy.1 with ⟨x, hx, rfl⟩ | hff
    · exact ⟨x, hx, rfl⟩
    · exfalso
      exact filler_mod_M_ne_zero L y hff hy.2
  have hWS_dvd : M ∣ W_S.sum :=
    multiset_dvd_sum M W_S (fun y hy => by
      rcases hWS_mem y hy with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩)
  have hT_mod_M : HMod.hMod T.sum M = M - 1 := by
    rcases hWS_dvd with ⟨q, hq⟩
    have h1 : T.sum + M * q = (M - 1) + M * m := by omega
    have h2 := congr_arg (fun t => HMod.hMod t M) h1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h2
    have hlt : M - 1 < M := by omega
    rw [Nat.mod_eq_of_lt hlt] at h2
    exact h2
  have hT_mod_6 : HMod.hMod T.sum 6 = 5 := by
    have hd := Nat.div_add_mod T.sum M
    rw [hT_mod_M] at hd
    dsimp [M] at hd ⊢
    have h6 : 96 * L * (T.sum / (96 * L)) = 6 * (16 * L * (T.sum / (96 * L))) := by ring
    omega
  have hT_card_odd : HMod.hMod T.card 2 = 1 := by
    rw [← multiset_mod2_eq_card_mod2 hT_mem]
    omega
  have hT_card_le5 : T.card ≤ 5 := by omega
  have hT_card_ne1 : T.card ≠ 1 := by
    intro h1
    rw [Multiset.card_eq_one] at h1
    rcases h1 with ⟨f, hfT⟩
    have h6 := filler_mod_6 L f (hT_mem f (by rw [hfT]; simp))
    rw [hfT, Multiset.sum_singleton] at hT_mod_6
    omega
  have hT_le_gen : T.sum ≤ T.card * (60 * L + 3) :=
    multiset_sum_le_card_mul (60 * L + 3) T (fun f hf => filler_le L f (hT_mem f hf))
  have hT_card_ne5 : T.card ≠ 5 := by
    intro h5
    have hWSc0 : W_S.card = 0 := by omega
    rw [Multiset.card_eq_zero] at hWSc0
    rw [hWSc0, Multiset.sum_zero, zero_add] at hsum_split
    rw [h5] at hT_le_gen
    dsimp [M] at hsum_split
    omega
  have hT_card3 : T.card = 3 := by omega
  have hT_le : T.sum ≤ 3 * (60 * L + 3) := by
    rw [hT_card3] at hT_le_gen
    exact hT_le_gen
  have hT_sum_eq : T.sum = M - 1 := by
    have hd := Nat.div_add_mod T.sum M
    rw [hT_mod_M] at hd
    dsimp [M] at hd ⊢
    have hq0 : T.sum / (96 * L) = 0 := by
      by_contra hne
      have hge1 : 1 ≤ T.sum / (96 * L) := Nat.pos_of_ne_zero hne
      have hmul : 96 * L * 1 ≤ 96 * L * (T.sum / (96 * L)) := Nat.mul_le_mul_left (96 * L) hge1
      omega
    rw [hq0, mul_zero, zero_add] at hd
    exact hd.symm
  have hWS_sum_eq : W_S.sum = M * m := by omega
  let U := W_S.map (fun y => y / M)
  have hU_map : U.map (fun x => M * x) = W_S := by
    dsimp [U]
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' W_S]
    refine Multiset.map_congr rfl ?_
    intro y hy
    rcases hWS_mem y hy with ⟨x, _, rfl⟩
    simp only [Function.comp_def]
    rw [Nat.mul_div_cancel_left x hMpos]
  refine ⟨U, ⟨?_, ?_, ?_⟩, hU_map⟩
  · dsimp [U]
    rw [Multiset.card_map]
    omega
  · intro x hx
    dsimp [U] at hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases hWS_mem y hy with ⟨x', hx', rfl⟩
    rw [Nat.mul_div_cancel_left x' hMpos]
    exact hx'
  · have hsum_map := multiset_map_mul_sum M U
    rw [hU_map, hWS_sum_eq] at hsum_map
    exact Nat.eq_of_mul_eq_mul_left hMpos hsum_map.symm

theorem refute_erdos_870_from_order2
    (S : Set ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (h_log : ∀ᶠ m : ℕ in atTop, c₀ * Real.log m ≤ ((reps 2 S m).ncard : ℝ))
    (h_sparse : ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ (S ∩ Set.Iio X).ncard * 3 + N < X)
    (h_nomin : ∀ B₀ ⊆ S, basis 2 B₀ → ∃ x ∈ B₀, basis 2 (B₀ \ {x})) :
    ¬ (
      open scoped Classical in
      letI := Classical.propDecidable;
      open Filter in
      let reps' (k : ℕ) (A : Set ℕ) (n : ℕ) := {S : Multiset ℕ | S.card ≤ k ∧ (∀ a ∈ S, a ∈ A) ∧ S.sum = n};
      let basis' (k : ℕ) (A : Set ℕ) := ∀ᶠ n : ℕ in atTop, (reps' k A n).Nonempty;
      ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, basis' k A →
        (∀ᶠ n : ℕ in atTop, c * Real.log n ≤ ((reps' k A n).ncard : ℝ)) →
        ∃ B ⊆ A, basis' k B ∧ ∀ C : Set ℕ, C ⊂ B → ¬ basis' k C
    ) := by
  classical
  intro hstmt
  rcases hstmt 5 (by decide) with ⟨c, hc, hforA⟩
  rcases exists_nat_gt (2 * c / c₀) with ⟨L₀, hL₀⟩
  let L := max 1 L₀
  have hL1 : 1 ≤ L := le_max_left 1 L₀
  have hLc : 2 * c ≤ (L : ℝ) * c₀ := by
    have hLgt : 2 * c / c₀ < (L : ℝ) := lt_of_lt_of_le hL₀ (by exact_mod_cast le_max_right 1 L₀)
    have hmul := mul_lt_mul_of_pos_right hLgt hc₀
    rw [div_mul_cancel₀ _ (ne_of_gt hc₀)] at hmul
    exact le_of_lt hmul
  let M := 96 * L
  have hMpos : 0 < M := by dsimp [M]; omega
  let A : Set ℕ := ((fun x => M * x) '' S) ∪ (fillerFinset L : Set ℕ)
  rw [Filter.eventually_atTop] at h_log
  rcases h_log with ⟨m₀, hm₀⟩
  let R := 180 * L + 9
  have hA_log : ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ ((reps 5 A n).ncard : ℝ) := by
    rw [Filter.eventually_atTop]
    let N₁ := max (max (M * max 2 m₀ + R) (2 * R + 1)) (16 * M * M + 1)
    refine ⟨N₁, fun n hn => ?_⟩
    have hn_ge1 : M * max 2 m₀ + R ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_ge2 : 2 * R + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_ge3 : 16 * M * M + 1 ≤ n := le_trans (le_max_right _ _) hn
    let r := HMod.hMod n M
    have hr : r < M := Nat.mod_lt n hMpos
    rcases filler_reps L r hL1 hr with ⟨Ts, hTscard, hTs⟩
    have hfin_A : (reps 5 A n).Finite := reps_finite 5 A n
    let finA : Finset (Multiset ℕ) := hfin_A.toFinset
    have hncard_A : (reps 5 A n).ncard = finA.card := by
      rw [Set.ncard_eq_toFinset_card _ hfin_A]
    let imgT : Multiset ℕ → Finset (Multiset ℕ) := fun T =>
      ((reps_finite 2 S ((n - T.sum) / M)).toFinset).image
        (fun U => U.map (fun x => M * x) + T)
    have hsub : Ts.biUnion imgT ⊆ finA := by
      intro W hW
      rw [Finset.mem_biUnion] at hW
      rcases hW with ⟨T, hT, hWT⟩
      rw [Finset.mem_image] at hWT
      rcases hWT with ⟨U, hU, rfl⟩
      rw [Set.Finite.mem_toFinset] at hU
      rw [Set.Finite.mem_toFinset]
      rcases hU with ⟨hUc, hUm, hUs⟩
      rcases hTs T hT with ⟨hTc, hTm, hTmod, hTle⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Multiset.card_add, Multiset.card_map]
        omega
      · intro y hy
        rw [Multiset.mem_add] at hy
        rcases hy with hy1 | hy2
        · rw [Multiset.mem_map] at hy1
          rcases hy1 with ⟨x, hx, rfl⟩
          exact Or.inl ⟨x, hUm x hx, rfl⟩
        · exact Or.inr (hTm y hy2)
      · rw [Multiset.sum_add, multiset_map_mul_sum, hUs]
        have hTle_n : T.sum ≤ n := by omega
        have hdvd : M ∣ (n - T.sum) := by
          have hd1 := Nat.div_add_mod n M
          have hd2 := Nat.div_add_mod T.sum M
          rw [hTmod] at hd2
          refine ⟨n / M - T.sum / M, ?_⟩
          have hdiv_le : T.sum / M ≤ n / M := Nat.div_le_div_right hTle_n
          have : M * (n / M - T.sum / M) + M * (T.sum / M) = M * (n / M) := by
            rw [← mul_add, Nat.sub_add_cancel hdiv_le]
          dsimp [r] at hd2
          omega
        rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hTle_n]
    have hdisj : (Ts : Set (Multiset ℕ)).PairwiseDisjoint imgT := by
      intro T₁ hT₁ T₂ hT₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro W hW₁ hW₂
      rw [Finset.mem_image] at hW₁ hW₂
      rcases hW₁ with ⟨U₁, _, rfl⟩
      rcases hW₂ with ⟨U₂, _, hEq⟩
      have hf1 : (U₁.map (fun x => M * x) + T₁).filter (fun x => ¬ (HMod.hMod x M = 0)) = T₁ := by
        rw [Multiset.filter_add]
        have hz : (U₁.map (fun x => M * x)).filter (fun x => ¬ (HMod.hMod x M = 0)) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro y hy
          rw [Multiset.mem_map] at hy
          rcases hy with ⟨x, _, rfl⟩
          simp [Nat.mul_mod_right]
        have ht : T₁.filter (fun x => ¬ (HMod.hMod x M = 0)) = T₁ := by
          rw [Multiset.filter_eq_self]
          intro y hy
          exact filler_mod_M_ne_zero L y ((hTs T₁ hT₁).2.1 y hy)
        rw [hz, ht, zero_add]
      have hf2 : (U₂.map (fun x => M * x) + T₂).filter (fun x => ¬ (HMod.hMod x M = 0)) = T₂ := by
        rw [Multiset.filter_add]
        have hz : (U₂.map (fun x => M * x)).filter (fun x => ¬ (HMod.hMod x M = 0)) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro y hy
          rw [Multiset.mem_map] at hy
          rcases hy with ⟨x, _, rfl⟩
          simp [Nat.mul_mod_right]
        have ht : T₂.filter (fun x => ¬ (HMod.hMod x M = 0)) = T₂ := by
          rw [Multiset.filter_eq_self]
          intro y hy
          exact filler_mod_M_ne_zero L y ((hTs T₂ hT₂).2.1 y hy)
        rw [hz, ht, zero_add]
      have hT12 : T₁ = T₂ := by
        rw [← hf1, ← hEq, hf2]
      exact hne hT12
    have hcard_le : (∑ T ∈ Ts, (imgT T).card) ≤ finA.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hcard_img : ∀ T ∈ Ts, (imgT T).card = (reps 2 S ((n - T.sum) / M)).ncard := by
      intro T _
      rw [Set.ncard_eq_toFinset_card _ (reps_finite 2 S ((n - T.sum) / M))]
      dsimp [imgT]
      refine Finset.card_image_of_injective _ ?_
      intro U₁ U₂ heq
      have h1 : U₁.map (fun x => M * x) = U₂.map (fun x => M * x) := add_right_cancel heq
      have h2 := congr_arg (fun W : Multiset ℕ => W.map (fun y => y / M)) h1
      simp only [Multiset.map_map, Function.comp_def, Nat.mul_div_cancel_left _ hMpos] at h2
      simpa using h2
    have hsqrt_le : ∀ T ∈ Ts, (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
        Real.log (((n - T.sum) / M : ℕ) : ℝ) := by
      intro T hT
      have hTle : T.sum ≤ R := (hTs T hT).2.2.2
      have hdiv_ge : (n : ℝ) / (4 * M : ℝ) ≤ (((n - T.sum) / M : ℕ) : ℝ) := by
        have hq : n ≤ 4 * M * ((n - T.sum) / M) := by
          have hd := Nat.div_add_mod (n - T.sum) M
          have hmodlt := Nat.mod_lt (n - T.sum) hMpos
          have hqge : 2 ≤ (n - T.sum) / M := by
            have : M * 2 ≤ n - T.sum := by
              have : 2 ≤ max 2 m₀ := le_max_left 2 m₀
              have : M * 2 ≤ M * max 2 m₀ := Nat.mul_le_mul_left M this
              omega
            exact (Nat.le_div_iff_mul_le hMpos).mpr (by omega)
          have h1 : M * 1 ≤ M * ((n - T.sum) / M) := Nat.mul_le_mul_left M (by omega)
          have h4 : 4 * M * ((n - T.sum) / M) = 4 * (M * ((n - T.sum) / M)) := by ring
          omega
        have hqR : (n : ℝ) ≤ (4 * M : ℝ) * (((n - T.sum) / M : ℕ) : ℝ) := by exact_mod_cast hq
        have h4M : (0 : ℝ) < (4 * M : ℝ) := by positivity
        exact (div_le_iff₀ h4M).mpr (by linarith)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by omega
        positivity
      have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (4 * M : ℝ) := by
        have h4M : (0 : ℝ) < (4 * M : ℝ) := by positivity
        rw [le_div_iff₀ h4M]
        have h1 : (Real.sqrt (n : ℝ) * (4 * M : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
          have h4M2 : (4 * M : ℝ) ^ 2 ≤ (n : ℝ) := by
            have : 16 * M * M ≤ n := by omega
            have hcast : ((16 * M * M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at hcast
            linarith
          nlinarith
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hlog_sq : (1 / 2 : ℝ) * Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ)) := by
        rw [Real.log_sqrt (le_of_lt hn_pos)]
        ring
      rw [hlog_sq]
      exact Real.log_le_log (Real.sqrt_pos.mpr hn_pos) (le_trans hsq_le hdiv_ge)
    have hsum_real : (L : ℝ) * (c₀ * ((1 / 2 : ℝ) * Real.log (n : ℝ))) ≤
        ((reps 5 A n).ncard : ℝ) := by
      rw [hncard_A]
      have h1 : (∑ T ∈ Ts, ((reps 2 S ((n - T.sum) / M)).ncard : ℝ)) ≤ (finA.card : ℝ) := by
        have hcast : ((∑ T ∈ Ts, (imgT T).card : ℕ) : ℝ) ≤ (finA.card : ℝ) := by
          exact_mod_cast hcard_le
        rw [Nat.cast_sum] at hcast
        have heq : ∑ T ∈ Ts, ((imgT T).card : ℝ) =
            ∑ T ∈ Ts, ((reps 2 S ((n - T.sum) / M)).ncard : ℝ) := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          exact_mod_cast hcard_img T hT
        linarith
      have h2 : ∑ T ∈ Ts, (c₀ * ((1 / 2 : ℝ) * Real.log (n : ℝ))) ≤
          ∑ T ∈ Ts, ((reps 2 S ((n - T.sum) / M)).ncard : ℝ) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        have hTle : T.sum ≤ R := (hTs T hT).2.2.2
        have hge_m0 : m₀ ≤ (n - T.sum) / M := by
          refine (Nat.le_div_iff_mul_le hMpos).mpr ?_
          have : m₀ ≤ max 2 m₀ := le_max_right 2 m₀
          have : M * m₀ ≤ M * max 2 m₀ := Nat.mul_le_mul_left M this
          rw [mul_comm]
          omega
        have hlogm := hm₀ ((n - T.sum) / M) hge_m0
        have hlog_half := hsqrt_le T hT
        nlinarith
      rw [Finset.sum_const, hTscard, nsmul_eq_mul] at h2
      linarith
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by
      apply Real.log_nonneg
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hfinal : c * Real.log (n : ℝ) ≤ (L : ℝ) * (c₀ * ((1 / 2 : ℝ) * Real.log (n : ℝ))) := by
      nlinarith
    linarith
  have hA_basis : basis 5 A := by
    rw [basis, Filter.eventually_atTop]
    rw [Filter.eventually_atTop] at hA_log
    rcases hA_log with ⟨N₂, hN₂⟩
    refine ⟨max 2 N₂, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < ((reps 5 A n).ncard : ℝ) := by
      have hlogpos : 0 < Real.log (n : ℝ) := by
        apply Real.log_pos
        have : 2 ≤ n := le_trans (le_max_left 2 N₂) hn
        exact_mod_cast (by omega : 1 < n)
      have hge := hN₂ n (le_trans (le_max_right 2 N₂) hn)
      nlinarith
    have hne : (reps 5 A n).ncard ≠ 0 := by
      intro hz
      rw [hz, Nat.cast_zero] at hpos
      exact lt_irrefl 0 hpos
    exact Set.nonempty_of_ncard_ne_zero hne
  rcases hforA A hA_basis hA_log with ⟨B, hBA, hB_basis, hB_min⟩
  let B₀ : Set ℕ := {x : ℕ | x ∈ S ∧ M * x ∈ B}
  have hB₀_sub : B₀ ⊆ S := fun _ hx => hx.1
  have hB₀_basis : basis 2 B₀ := by
    rw [basis, Filter.eventually_atTop]
    rw [Filter.eventually_atTop] at hB_basis
    rcases hB_basis with ⟨N_B, hNB⟩
    refine ⟨max N_B (5 * (60 * L + 3) + 1), fun m hm => ?_⟩
    have hm1 : N_B ≤ M * m + (M - 1) := by
      have : N_B ≤ m := le_trans (le_max_left _ _) hm
      have : m ≤ M * m := Nat.le_mul_of_pos_left m hMpos
      omega
    have hm2 : 5 * (60 * L + 3) < M * m := by
      have : 5 * (60 * L + 3) + 1 ≤ m := le_trans (le_max_right _ _) hm
      have : m ≤ M * m := Nat.le_mul_of_pos_left m hMpos
      omega
    rcases hNB (M * m + (M - 1)) hm1 with ⟨W, hW⟩
    have hWA : W ∈ reps 5 A (M * m + (M - 1)) :=
      ⟨hW.1, fun a ha => hBA (hW.2.1 a ha), hW.2.2⟩
    rcases rstar_isolation L m S hL1 hm2 hWA with ⟨U, hU, hUmap⟩
    refine ⟨U, hU.1, ?_, hU.2.2⟩
    intro x hx
    refine ⟨hU.2.1 x hx, ?_⟩
    have hmem_map : M * x ∈ U.map (fun t => M * t) := Multiset.mem_map_of_mem _ hx
    rw [hUmap, Multiset.mem_filter] at hmem_map
    exact hW.2.1 (M * x) hmem_map.1
  rcases h_nomin B₀ hB₀_sub hB₀_basis with ⟨x, hxB₀, hx_basis⟩
  have hres_filler : ∀ r < M, ∃ T : Multiset ℕ, T.card ≤ 3 ∧
      (∀ f ∈ T, f ∈ B ∧ f ∈ fillerFinset L) ∧ HMod.hMod T.sum M = r := by
    intro r hr
    by_contra hno
    push Not at hno
    rw [Filter.eventually_atTop] at hB_basis
    rcases hB_basis with ⟨N_B, hNB⟩
    let N₀ := max N_B (5 * (60 * L + 3) + 1)
    rcases h_sparse N₀ with ⟨X, hNX, hX⟩
    have hcov : ∀ m ∈ Finset.Ico N₀ X,
        m ∈ S ∨ (1 ≤ m ∧ m - 1 ∈ S) ∨ (2 ≤ m ∧ m - 2 ∈ S) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hgeB : N_B ≤ M * m + r := by
        have : N_B ≤ m := le_trans (le_max_left _ _) hm.1
        have : m ≤ M * m := Nat.le_mul_of_pos_left m hMpos
        omega
      rcases hNB (M * m + r) hgeB with ⟨W, hWc, hWm, hWs⟩
      let W_S := W.filter (fun y => HMod.hMod y M = 0)
      let T := W.filter (fun y => ¬ (HMod.hMod y M = 0))
      have hsplit : W_S + T = W := Multiset.filter_add_not _ W
      have hcs : W_S.card + T.card = W.card := by rw [← Multiset.card_add, hsplit]
      have hss : W_S.sum + T.sum = M * m + r := by rw [← Multiset.sum_add, hsplit, hWs]
      have hT_mem : ∀ f ∈ T, f ∈ B ∧ f ∈ fillerFinset L := by
        intro f hf
        rw [Multiset.mem_filter] at hf
        refine ⟨hWm f hf.1, ?_⟩
        rcases hBA (hWm f hf.1) with ⟨a, _, rfl⟩ | hff
        · exfalso
          exact hf.2 (Nat.mul_mod_right M a)
        · exact hff
      have hWS_mem : ∀ y ∈ W_S, ∃ a ∈ S, M * a = y := by
        intro y hy
        rw [Multiset.mem_filter] at hy
        rcases hBA (hWm y hy.1) with ⟨a, ha, rfl⟩ | hff
        · exact ⟨a, ha, rfl⟩
        · exfalso
          exact filler_mod_M_ne_zero L y hff hy.2
      have hWS_dvd : M ∣ W_S.sum :=
        multiset_dvd_sum M W_S (fun y hy => by
          rcases hWS_mem y hy with ⟨a, _, rfl⟩
          exact ⟨a, rfl⟩)
      have hT_mod : HMod.hMod T.sum M = r := by
        rcases hWS_dvd with ⟨q, hq⟩
        have h1 : T.sum + M * q = r + M * m := by omega
        have h2 := congr_arg (fun t => HMod.hMod t M) h1
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] at h2
        exact h2
      have hT_gt3 : 3 < T.card := by
        by_contra hle3
        exact hno T (by omega) hT_mem hT_mod
      have hT_le_sum : T.sum ≤ T.card * (60 * L + 3) :=
        multiset_sum_le_card_mul (60 * L + 3) T (fun f hf => filler_le L f (hT_mem f hf).2)
      have hWS_ne0 : W_S.card ≠ 0 := by
        intro h0
        rw [Multiset.card_eq_zero] at h0
        rw [h0, Multiset.sum_zero, zero_add] at hss
        have hTle5 : T.card * (60 * L + 3) ≤ 5 * (60 * L + 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have h1 : 5 * (60 * L + 3) + 1 ≤ m := le_trans (le_max_right _ _) hm.1
        have h2 : m ≤ M * m := Nat.le_mul_of_pos_left m hMpos
        omega
      have hT4 : T.card = 4 := by omega
      have hWS1 : W_S.card = 1 := by omega
      rw [Multiset.card_eq_one] at hWS1
      rcases hWS1 with ⟨y, hy⟩
      rcases hWS_mem y (by rw [hy]; simp) with ⟨a, haS, rfl⟩
      rw [hy, Multiset.sum_singleton] at hss
      rw [hT4] at hT_le_sum
      have hTlt : T.sum < 3 * M := by dsimp [M]; omega
      have hdiv : T.sum / M ≤ 2 := by
        by_contra hge3
        have : 3 ≤ T.sum / M := by omega
        have : M * 3 ≤ M * (T.sum / M) := Nat.mul_le_mul_left M this
        have hd := Nat.div_add_mod T.sum M
        omega
      have hd := Nat.div_add_mod T.sum M
      rw [hT_mod] at hd
      have hma : m = a + T.sum / M := by
        have hmul : M * m = M * (a + T.sum / M) := by
          rw [mul_add]
          omega
        exact Nat.eq_of_mul_eq_mul_left hMpos hmul
      have hqcases : T.sum / M = 0 ∨ T.sum / M = 1 ∨ T.sum / M = 2 := by
        have h0 := Nat.zero_le (T.sum / M)
        omega
      rcases hqcases with hq0 | hq1 | hq2
      · left; rw [hma, hq0, add_zero]; exact haS
      · right; left; exact ⟨by omega, by rw [show m - 1 = a by omega]; exact haS⟩
      · right; right; exact ⟨by omega, by rw [show m - 2 = a by omega]; exact haS⟩
    have hfinS : (S ∩ Set.Iio X).Finite := (Set.finite_Iio X).subset Set.inter_subset_right
    let fs : Finset ℕ := hfinS.toFinset
    have hsub_ico : Finset.Ico N₀ X ⊆ fs ∪ (fs.image (· + 1)) ∪ (fs.image (· + 2)) := by
      intro m hm
      have hmX : m < X := (Finset.mem_Ico.mp hm).2
      rcases hcov m hm with h0 | ⟨h1, hs1⟩ | ⟨h2, hs2⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hfinS.mem_toFinset.mpr ⟨h0, hmX⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_image]
        exact ⟨m - 1, hfinS.mem_toFinset.mpr ⟨hs1, show m - 1 < X by omega⟩, by omega⟩
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_image]
        exact ⟨m - 2, hfinS.mem_toFinset.mpr ⟨hs2, show m - 2 < X by omega⟩, by omega⟩
    have hcard_ico : (Finset.Ico N₀ X).card ≤ fs.card * 3 := by
      calc (Finset.Ico N₀ X).card
          ≤ (fs ∪ (fs.image (· + 1)) ∪ (fs.image (· + 2))).card := Finset.card_le_card hsub_ico
        _ ≤ (fs ∪ (fs.image (· + 1))).card + (fs.image (· + 2)).card := Finset.card_union_le _ _
        _ ≤ (fs.card + (fs.image (· + 1)).card) + (fs.image (· + 2)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (fs.card + fs.card) + fs.card := by
            have h1 := Finset.card_image_le (s := fs) (f := (· + 1))
            have h2 := Finset.card_image_le (s := fs) (f := (· + 2))
            omega
        _ = fs.card * 3 := by ring
    rw [Nat.card_Ico] at hcard_ico
    rw [Set.ncard_eq_toFinset_card _ hfinS] at hX
    dsimp [fs] at hcard_ico
    omega
  have hBdel_basis : basis 5 (B \ {M * x}) := by
    rw [basis, Filter.eventually_atTop] at hx_basis ⊢
    rcases hx_basis with ⟨m₁, hm₁⟩
    let R_B := 3 * (60 * L + 3)
    refine ⟨M * m₁ + R_B, fun n hn => ?_⟩
    let r := HMod.hMod n M
    rcases hres_filler r (Nat.mod_lt n hMpos) with ⟨T, hTc, hTm, hTmod⟩
    have hTle : T.sum ≤ R_B := by
      have h1 := multiset_sum_le_card_mul (60 * L + 3) T (fun f hf => filler_le L f (hTm f hf).2)
      have h2 : T.card * (60 * L + 3) ≤ 3 * (60 * L + 3) := Nat.mul_le_mul_right _ hTc
      exact le_trans h1 h2
    have hTle_n : T.sum ≤ n := by omega
    have hm_ge : m₁ ≤ (n - T.sum) / M := by
      refine (Nat.le_div_iff_mul_le hMpos).mpr ?_
      rw [mul_comm]
      omega
    rcases hm₁ ((n - T.sum) / M) hm_ge with ⟨U, hUc, hUm, hUs⟩
    refine ⟨U.map (fun t => M * t) + T, ?_, ?_, ?_⟩
    · rw [Multiset.card_add, Multiset.card_map]
      omega
    · intro y hy
      rw [Multiset.mem_add] at hy
      rcases hy with hy1 | hy2
      · rw [Multiset.mem_map] at hy1
        rcases hy1 with ⟨t, ht, rfl⟩
        rcases hUm t ht with ⟨htB₀, htne⟩
        refine ⟨htB₀.2, ?_⟩
        intro heq
        exact htne (Nat.eq_of_mul_eq_mul_left hMpos heq)
      · refine ⟨(hTm y hy2).1, ?_⟩
        intro heq
        have hmod0 : HMod.hMod y M = 0 := by rw [heq]; exact Nat.mul_mod_right M x
        exact filler_mod_M_ne_zero L y (hTm y hy2).2 hmod0
    · rw [Multiset.sum_add, multiset_map_mul_sum, hUs]
      have hdvd : M ∣ (n - T.sum) := by
        have hd1 := Nat.div_add_mod n M
        have hd2 := Nat.div_add_mod T.sum M
        rw [hTmod] at hd2
        refine ⟨n / M - T.sum / M, ?_⟩
        have hdiv_le : T.sum / M ≤ n / M := Nat.div_le_div_right hTle_n
        have : M * (n / M - T.sum / M) + M * (T.sum / M) = M * (n / M) := by
          rw [← mul_add, Nat.sub_add_cancel hdiv_le]
        dsimp [r] at hd2
        omega
      rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hTle_n]
  have hssub : B \ {M * x} ⊂ B := by
    refine ⟨Set.sdiff_subset, ?_⟩
    intro hsub
    exact (hsub hxB₀.2).2 rfl
  exact hB_min (B \ {M * x}) hssub hBdel_basis

end Section1_Filler

open scoped Classical

section Section2_Prob

noncomputable def prodWeight (U : Finset ℕ) (p : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  (∏ x ∈ T, p x) * (∏ x ∈ U \ T, (1 - p x))

noncomputable def expVal (U : Finset ℕ) (p : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ T ∈ U.powerset, prodWeight U p T * f T

noncomputable def probOf (U : Finset ℕ) (p : ℕ → ℝ) (P : Finset ℕ → Prop) : ℝ :=
  ∑ T ∈ U.powerset.filter P, prodWeight U p T

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h hn => hn h))]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

lemma probOf_eq_expVal (U : Finset ℕ) (p : ℕ → ℝ) (P : Finset ℕ → Prop) :
    probOf U p P = expVal U p (fun T => if P T then 1 else 0) := by
  simp only [probOf, expVal, mul_ite, mul_one, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero]

lemma probOf_eq_zero_of_false {U : Finset ℕ} {p : ℕ → ℝ} {P : Finset ℕ → Prop}
    (h : ∀ T ⊆ U, ¬ P T) : probOf U p P = 0 := by
  unfold probOf
  have hfilt : U.powerset.filter P = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro T hT
    exact h T (Finset.mem_powerset.mp hT)
  rw [hfilt, Finset.sum_empty]

lemma prodWeight_nonneg {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) {T : Finset ℕ} (hTU : T ⊆ U) :
    0 ≤ prodWeight U p T := by
  unfold prodWeight
  refine mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg (fun x hx => (hp x (hTU hx)).1)
  · exact Finset.prod_nonneg (fun x hx => by linarith [(hp x (Finset.mem_sdiff.mp hx).1).2])

lemma prodWeight_union_disjoint {U₁ U₂ T₁ T₂ : Finset ℕ} {p : ℕ → ℝ}
    (hU : Disjoint U₁ U₂) (h₁ : T₁ ⊆ U₁) (h₂ : T₂ ⊆ U₂) :
    prodWeight (U₁ ∪ U₂) p (T₁ ∪ T₂) = prodWeight U₁ p T₁ * prodWeight U₂ p T₂ := by
  unfold prodWeight
  have hTdisj : Disjoint T₁ T₂ := Disjoint.mono h₁ h₂ hU
  have hsdiff : (U₁ ∪ U₂) \ (T₁ ∪ T₂) = (U₁ \ T₁) ∪ (U₂ \ T₂) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx1 | hx2, hnt⟩
      · left; exact ⟨hx1, fun h => hnt (Or.inl h)⟩
      · right; exact ⟨hx2, fun h => hnt (Or.inr h)⟩
    · rintro (⟨hx1, hnt1⟩ | ⟨hx2, hnt2⟩)
      · refine ⟨Or.inl hx1, ?_⟩
        rintro (ht1 | ht2)
        · exact hnt1 ht1
        · exact Finset.disjoint_left.mp hU hx1 (h₂ ht2)
      · refine ⟨Or.inr hx2, ?_⟩
        rintro (ht1 | ht2)
        · exact Finset.disjoint_left.mp hU (h₁ ht1) hx2
        · exact hnt2 ht2
  have hSdisj : Disjoint (U₁ \ T₁) (U₂ \ T₂) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hU
  rw [Finset.prod_union hTdisj, hsdiff, Finset.prod_union hSdisj]
  ring

lemma sum_prodWeight (U : Finset ℕ) (p : ℕ → ℝ) :
    ∑ T ∈ U.powerset, prodWeight U p T = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [prodWeight]
  | @insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset ℕ) s := Finset.disjoint_singleton_left.mpr ha
    have hpow : (insert a s).powerset =
        s.powerset ∪ s.powerset.image (insert a) := Finset.powerset_insert s a
    have hdisj_pow : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_powerset] at hT1
      rw [Finset.mem_image] at hT2
      rcases hT2 with ⟨T', _, rfl⟩
      exact ha (hT1 (Finset.mem_insert_self a T'))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
      have ha1 : a ∉ T₁ := fun h => ha (hT₁ h)
      have ha2 : a ∉ T₂ := fun h => ha (hT₂ h)
      have := congr_arg (fun T => Finset.erase T a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    rw [hpow, Finset.sum_union hdisj_pow, Finset.sum_image hinj]
    have hsum1 : ∑ T ∈ s.powerset, prodWeight (insert a s) p T =
        (1 - p a) * ∑ T ∈ s.powerset, prodWeight s p T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      have hTs : T ⊆ s := Finset.mem_powerset.mp hT
      have h1 : insert a s = {a} ∪ s := rfl
      have h2 : T = ∅ ∪ T := (Finset.empty_union T).symm
      rw [h1, h2, prodWeight_union_disjoint hdisj (Finset.empty_subset _) hTs]
      simp [prodWeight]
    have hsum2 : ∑ T ∈ s.powerset, prodWeight (insert a s) p (insert a T) =
        p a * ∑ T ∈ s.powerset, prodWeight s p T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      have hTs : T ⊆ s := Finset.mem_powerset.mp hT
      have h1 : insert a s = {a} ∪ s := rfl
      have h2 : insert a T = {a} ∪ T := rfl
      rw [h1, h2, prodWeight_union_disjoint hdisj (Finset.Subset.refl _) hTs]
      simp [prodWeight]
    rw [hsum1, hsum2, ih]
    ring

lemma expVal_const (U : Finset ℕ) (p : ℕ → ℝ) (c : ℝ) :
    expVal U p (fun _ => c) = c := by
  unfold expVal
  rw [← Finset.sum_mul, sum_prodWeight, one_mul]

lemma expVal_add (U : Finset ℕ) (p : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    expVal U p (fun T => f T + g T) = expVal U p f + expVal U p g := by
  simp only [expVal, mul_add, Finset.sum_add_distrib]

lemma expVal_sub (U : Finset ℕ) (p : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    expVal U p (fun T => f T - g T) = expVal U p f - expVal U p g := by
  simp only [expVal, mul_sub, Finset.sum_sub_distrib]

lemma expVal_const_mul (U : Finset ℕ) (p : ℕ → ℝ) (c : ℝ) (f : Finset ℕ → ℝ) :
    expVal U p (fun T => c * f T) = c * expVal U p f := by
  unfold expVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun T _ => by ring)

lemma expVal_sum {ι : Type*} (I : Finset ι) (U : Finset ℕ) (p : ℕ → ℝ)
    (f : ι → Finset ℕ → ℝ) :
    expVal U p (fun T => ∑ i ∈ I, f i T) = ∑ i ∈ I, expVal U p (f i) := by
  unfold expVal
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma expVal_congr {U : Finset ℕ} {p : ℕ → ℝ} {f g : Finset ℕ → ℝ}
    (h : ∀ T ⊆ U, f T = g T) :
    expVal U p f = expVal U p g := by
  unfold expVal
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [h T (Finset.mem_powerset.mp hT)]

lemma expVal_mono {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) {f g : Finset ℕ → ℝ}
    (h : ∀ T ⊆ U, f T ≤ g T) :
    expVal U p f ≤ expVal U p g := by
  unfold expVal
  refine Finset.sum_le_sum (fun T hT => ?_)
  have hTU := Finset.mem_powerset.mp hT
  exact mul_le_mul_of_nonneg_left (h T hTU) (prodWeight_nonneg hp hTU)

lemma probOf_mono {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) {P Q : Finset ℕ → Prop}
    (h : ∀ T ⊆ U, P T → Q T) :
    probOf U p P ≤ probOf U p Q := by
  unfold probOf
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, h T (Finset.mem_powerset.mp hT.1) hT.2⟩
  · intro T hT _
    exact prodWeight_nonneg hp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

lemma probOf_lt_one_exists {U : Finset ℕ} {p : ℕ → ℝ} {P : Finset ℕ → Prop}
    (hlt : probOf U p P < 1) :
    ∃ T ⊆ U, ¬ P T := by
  by_contra hall
  push Not at hall
  have hfilt : U.powerset.filter P = U.powerset := by
    rw [Finset.filter_eq_self]
    intro T hT
    exact hall T (Finset.mem_powerset.mp hT)
  have h1 : probOf U p P = 1 := by
    unfold probOf
    rw [hfilt, sum_prodWeight]
  linarith

lemma probOf_or_le {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) (P Q : Finset ℕ → Prop) :
    probOf U p (fun T => P T ∨ Q T) ≤ probOf U p P + probOf U p Q := by
  rw [probOf_eq_expVal, probOf_eq_expVal, probOf_eq_expVal, ← expVal_add]
  refine expVal_mono hp (fun T _ => ?_)
  by_cases hP : P T <;> by_cases hQ : Q T <;> simp [hP, hQ]

lemma probOf_exists_le {ι : Type*} (I : Finset ι) {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) (Q : ι → Finset ℕ → Prop) :
    probOf U p (fun T => ∃ i ∈ I, Q i T) ≤ ∑ i ∈ I, probOf U p (Q i) := by
  simp only [probOf_eq_expVal, ← expVal_sum]
  refine expVal_mono hp (fun T _ => ?_)
  by_cases h : ∃ i ∈ I, Q i T
  · simp only [h, ↓reduceIte]
    rcases h with ⟨i₀, hi₀, hQ⟩
    have hle : (if Q i₀ T then (1 : ℝ) else 0) ≤
        ∑ i ∈ I, (if Q i T then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun i => if Q i T then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) hi₀
    simpa [hQ] using hle
  · simp only [h, ↓reduceIte]
    refine Finset.sum_nonneg (fun i _ => ?_)
    split_ifs <;> norm_num

lemma probOf_markov {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) {P : Finset ℕ → Prop} {f : Finset ℕ → ℝ}
    {t : ℝ} (ht : 0 < t)
    (hf0 : ∀ T ⊆ U, 0 ≤ f T) (hfP : ∀ T ⊆ U, P T → t ≤ f T) :
    probOf U p P ≤ expVal U p f / t := by
  rw [le_div_iff₀ ht, mul_comm, probOf_eq_expVal, ← expVal_const_mul]
  refine expVal_mono hp (fun T hTU => ?_)
  by_cases hP : P T
  · simp only [hP, ↓reduceIte, mul_one]
    exact hfP T hTU hP
  · simp only [hP, ↓reduceIte, mul_zero]
    exact hf0 T hTU

lemma expVal_union_disjoint {U₁ U₂ : Finset ℕ} (hU : Disjoint U₁ U₂) (p : ℕ → ℝ)
    {f f₁ f₂ : Finset ℕ → ℝ}
    (hf : ∀ T₁ ⊆ U₁, ∀ T₂ ⊆ U₂, f (T₁ ∪ T₂) = f₁ T₁ * f₂ T₂) :
    expVal (U₁ ∪ U₂) p f = expVal U₁ p f₁ * expVal U₂ p f₂ := by
  unfold expVal
  rw [Finset.sum_mul_sum]
  have hbij : (U₁ ∪ U₂).powerset =
      (U₁.powerset ×ˢ U₂.powerset).image (fun q => q.1 ∪ q.2) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hT
      refine ⟨T ∩ U₁, T ∩ U₂, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hT hx) with h1 | h2
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, h2⟩
    · rintro ⟨T₁, T₂, ⟨h1, h2⟩, rfl⟩
      exact Finset.union_subset_union h1 h2
  have hinj : Set.InjOn (fun q : Finset ℕ × Finset ℕ => q.1 ∪ q.2)
      ((U₁.powerset ×ˢ U₂.powerset : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq₁ hq₂
    have h1 : q₁.1 = q₂.1 := by
      ext x
      have hx : x ∈ q₁.1 ∪ q₁.2 ↔ x ∈ q₂.1 ∪ q₂.2 := by rw [heq]
      simp only [Finset.mem_union] at hx
      constructor
      · intro h
        rcases hx.mp (Or.inl h) with h' | h'
        · exact h'
        · exfalso; exact Finset.disjoint_left.mp hU (hq₁.1 h) (hq₂.2 h')
      · intro h
        rcases hx.mpr (Or.inl h) with h' | h'
        · exact h'
        · exfalso; exact Finset.disjoint_left.mp hU (hq₂.1 h) (hq₁.2 h')
    have h2 : q₁.2 = q₂.2 := by
      ext x
      have hx : x ∈ q₁.1 ∪ q₁.2 ↔ x ∈ q₂.1 ∪ q₂.2 := by rw [heq]
      simp only [Finset.mem_union] at hx
      constructor
      · intro h
        rcases hx.mp (Or.inr h) with h' | h'
        · exfalso; exact Finset.disjoint_left.mp hU (hq₂.1 h') (hq₁.2 h)
        · exact h'
      · intro h
        rcases hx.mpr (Or.inr h) with h' | h'
        · exfalso; exact Finset.disjoint_left.mp hU (hq₁.1 h') (hq₂.2 h)
        · exact h'
    exact Prod.ext h1 h2
  rw [hbij, Finset.sum_image hinj, Finset.sum_product]
  refine Finset.sum_congr rfl (fun T₁ hT₁ => Finset.sum_congr rfl (fun T₂ hT₂ => ?_))
  rw [Finset.mem_powerset] at hT₁ hT₂
  rw [prodWeight_union_disjoint hU hT₁ hT₂, hf T₁ hT₁ T₂ hT₂]
  ring

lemma probOf_subset {U S : Finset ℕ} (hSU : S ⊆ U) (p : ℕ → ℝ) :
    probOf U p (fun T => S ⊆ T) = ∏ x ∈ S, p x := by
  rw [probOf_eq_expVal]
  have hUeq : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset hSU).symm
  have hdisj : Disjoint S (U \ S) := Finset.disjoint_sdiff
  rw [hUeq]
  rw [expVal_union_disjoint hdisj p
    (f₁ := fun T₁ => if T₁ = S then 1 else 0)
    (f₂ := fun _ => 1)]
  · rw [expVal_const, mul_one]
    unfold expVal
    have hS : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl S)
    rw [Finset.sum_eq_single S]
    · simp [prodWeight]
    · intro T _ hne; simp [hne]
    · intro hno; exact (hno hS).elim
  · intro T₁ hT₁ T₂ hT₂
    rw [mul_one]
    have hiff : S ⊆ T₁ ∪ T₂ ↔ T₁ = S := by
      constructor
      · intro hsub
        refine Finset.Subset.antisymm hT₁ ?_
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact h1
        · exfalso; exact (Finset.mem_sdiff.mp (hT₂ h2)).2 hx
      · rintro rfl; exact Finset.subset_union_left
    simp [hiff]

lemma expVal_card_inter {U V : Finset ℕ} (hVU : V ⊆ U) (p : ℕ → ℝ) :
    expVal U p (fun T => ((T ∩ V).card : ℝ)) = ∑ x ∈ V, p x := by
  have hcongr : expVal U p (fun T => ((T ∩ V).card : ℝ)) =
      expVal U p (fun T => ∑ x ∈ V, if ({x} : Finset ℕ) ⊆ T then (1 : ℝ) else 0) := by
    refine expVal_congr (fun T _ => ?_)
    have hcard : (T ∩ V).card = ∑ x ∈ V, if x ∈ T then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1; ext x; simp [and_comm]
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun x _ => by simp)
  rw [hcongr, expVal_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have h1 : expVal U p (fun T => if ({x} : Finset ℕ) ⊆ T then (1 : ℝ) else 0) =
      probOf U p (fun T => ({x} : Finset ℕ) ⊆ T) := by
    rw [probOf_eq_expVal]
    refine expVal_congr (fun T _ => by by_cases h : ({x} : Finset ℕ) ⊆ T <;> simp [h])
  rw [h1, probOf_subset (Finset.singleton_subset_iff.mpr (hVU hx))]
  simp

lemma expVal_disjoint_blocks {U : Finset ℕ} (p : ℕ → ℝ) (B : Finset (Finset ℕ))
    (hBU : ∀ S ∈ B, S ⊆ U)
    (hdisj : (B : Set (Finset ℕ)).PairwiseDisjoint id) :
    expVal U p (fun T => ∏ S ∈ B, if S ⊆ T then (1 / 2 : ℝ) else 1) =
      ∏ S ∈ B, (1 - (∏ x ∈ S, p x) / 2) := by
  induction B using Finset.induction_on generalizing U with
  | empty => simp [expVal_const]
  | @insert S B' hSB' ih =>
    have hSU : S ⊆ U := hBU S (Finset.mem_insert_self S B')
    have hB'U : ∀ S' ∈ B', S' ⊆ U \ S := by
      intro S' hS'
      rw [Finset.subset_sdiff]
      refine ⟨hBU S' (Finset.mem_insert_of_mem hS'), ?_⟩
      have hne : S' ≠ S := fun heq => hSB' (heq ▸ hS')
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hS'))
        (Finset.mem_coe.mpr (Finset.mem_insert_self S B')) hne
    have hdisj' : (B' : Set (Finset ℕ)).PairwiseDisjoint id :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert S B'))
    have hUeq : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset hSU).symm
    have hdSU : Disjoint S (U \ S) := Finset.disjoint_sdiff
    rw [hUeq, Finset.prod_insert hSB']
    rw [expVal_union_disjoint hdSU p
      (f₁ := fun T₁ => if T₁ = S then (1 / 2 : ℝ) else 1)
      (f₂ := fun T₂ => ∏ S' ∈ B', if S' ⊆ T₂ then (1 / 2 : ℝ) else 1)]
    · rw [ih hB'U hdisj']
      congr 1
      have h1 : expVal S p (fun T₁ => if T₁ = S then (1 / 2 : ℝ) else 1) =
          expVal S p (fun _ => 1) - (1 / 2 : ℝ) * probOf S p (fun T₁ => S ⊆ T₁) := by
        rw [probOf_eq_expVal, ← expVal_const_mul, ← expVal_sub]
        refine expVal_congr (fun T₁ hT₁ => ?_)
        have hiff : S ⊆ T₁ ↔ T₁ = S := ⟨fun h => Finset.Subset.antisymm hT₁ h, fun h => h ▸ Finset.Subset.refl S⟩
        by_cases h : T₁ = S
        · simp [h]; ring
        · simp [h, show ¬ S ⊆ T₁ from fun hs => h (hiff.mp hs)]
      rw [h1, expVal_const, probOf_subset (Finset.Subset.refl S)]
      ring
    · intro T₁ hT₁ T₂ hT₂
      rw [Finset.prod_insert hSB']
      congr 1
      · have hiff : S ⊆ T₁ ∪ T₂ ↔ T₁ = S := by
          constructor
          · intro hsub
            refine Finset.Subset.antisymm hT₁ ?_
            intro x hx
            rcases Finset.mem_union.mp (hsub hx) with h1 | h2
            · exact h1
            · exfalso; exact (Finset.mem_sdiff.mp (hT₂ h2)).2 hx
          · rintro rfl; exact Finset.subset_union_left
        simp [hiff]
      · refine Finset.prod_congr rfl (fun S' hS' => ?_)
        have hS'sub := hB'U S' hS'
        have hiff : S' ⊆ T₁ ∪ T₂ ↔ S' ⊆ T₂ := by
          constructor
          · intro hsub x hx
            rcases Finset.mem_union.mp (hsub hx) with h1 | h2
            · exfalso; exact (Finset.mem_sdiff.mp (hS'sub hx)).2 (hT₁ h1)
            · exact h2
          · exact fun h => Finset.Subset.trans h Finset.subset_union_right
        simp [hiff]

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a t)
    have hlea := hle a (Finset.mem_insert_self a t)
    have h0t : ∀ i ∈ t, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hlet : ∀ i ∈ t, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hlea (ih h0t hlet) (Finset.prod_nonneg h0t) (le_trans h0a hlea)

lemma probOf_chernoff_blocks {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1)
    (B : Finset (Finset ℕ))
    (hBU : ∀ S ∈ B, S ⊆ U)
    (hdisj : (B : Set (Finset ℕ)).PairwiseDisjoint id)
    (k : ℕ) :
    probOf U p (fun T => (B.filter (fun S => S ⊆ T)).card ≤ k) ≤
      (2 : ℝ) ^ k * Real.exp (-(∑ S ∈ B, ∏ x ∈ S, p x) / 2) := by
  let f : Finset ℕ → ℝ := fun T => ∏ S ∈ B, if S ⊆ T then (1 / 2 : ℝ) else 1
  have hf_eq : ∀ T : Finset ℕ, f T = ((1 / 2 : ℝ) ^ (B.filter (fun S => S ⊆ T)).card) := by
    intro T; dsimp [f]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hf0 : ∀ T ⊆ U, 0 ≤ f T := fun T _ => by rw [hf_eq]; positivity
  have htk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hfP : ∀ T ⊆ U, (B.filter (fun S => S ⊆ T)).card ≤ k → (1 / 2 : ℝ) ^ k ≤ f T := by
    intro T _ hle; rw [hf_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  have hmk := probOf_markov hp htk hf0 hfP
  have hexp : expVal U p f = ∏ S ∈ B, (1 - (∏ x ∈ S, p x) / 2) :=
    expVal_disjoint_blocks p B hBU hdisj
  have hprod_le : ∏ S ∈ B, (1 - (∏ x ∈ S, p x) / 2) ≤
      Real.exp (-(∑ S ∈ B, ∏ x ∈ S, p x) / 2) := by
    have hsum_eq : -(∑ S ∈ B, ∏ x ∈ S, p x) / 2 = ∑ S ∈ B, (-(∏ x ∈ S, p x) / 2) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
    rw [hsum_eq, Real.exp_sum]
    refine finset_prod_le_prod_real B (fun S hS => ?_) (fun S _ => ?_)
    · have hple : ∏ x ∈ S, p x ≤ 1 := by
        have := finset_prod_le_prod_real S
          (fun x hx => (hp x (hBU S hS hx)).1)
          (fun x hx => (hp x (hBU S hS hx)).2)
        simpa using this
      linarith
    · have := Real.add_one_le_exp (-(∏ x ∈ S, p x) / 2)
      linarith
  have hdiv_eq : expVal U p f / ((1 / 2 : ℝ) ^ k) = (2 : ℝ) ^ k * expVal U p f := by
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
  rw [hdiv_eq, hexp] at hmk
  exact le_trans hmk (mul_le_mul_of_nonneg_left hprod_le (by positivity))

lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
    _ = Real.exp ((n : ℝ) * 1) := (Real.exp_nat_mul 1 n).symm
    _ = Real.exp (n : ℝ) := by rw [mul_one]

lemma two_pow_mul_exp_neg_le {k m : ℕ} {μ : ℝ} (h : (k : ℝ) + (m : ℝ) ≤ μ / 2) :
    (2 : ℝ) ^ k * Real.exp (-μ / 2) ≤ ((2 : ℝ) ^ m)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by positivity)]
  calc (2 : ℝ) ^ k * Real.exp (-μ / 2) * (2 : ℝ) ^ m
      = (2 : ℝ) ^ (k + m) * Real.exp (-μ / 2) := by rw [pow_add]; ring
    _ ≤ Real.exp ((k + m : ℕ) : ℝ) * Real.exp (-μ / 2) :=
        mul_le_mul_of_nonneg_right (two_pow_le_exp (k + m)) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (((k : ℝ) + (m : ℝ)) + (-μ / 2)) := by
        rw [Nat.cast_add, ← Real.exp_add]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ x ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / Real.sqrt (x : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
        have hsq2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

end Section2_Prob

section Section3_Order2

def eSeq (n : ℕ) : ℕ := 1000 * 100 ^ n

def XSeq (n : ℕ) : ℕ := 2 ^ (eSeq n)

lemma eSeq_ge (n : ℕ) : 1000 ≤ eSeq n := by
  unfold eSeq
  have : 1 ≤ 100 ^ n := Nat.one_le_pow n 100 (by decide)
  omega

lemma eSeq_succ (n : ℕ) : eSeq (n + 1) = 100 * eSeq n := by
  unfold eSeq
  rw [pow_succ]
  ring

lemma XSeq_succ (n : ℕ) : XSeq (n + 1) = (XSeq n) ^ 100 := by
  unfold XSeq
  rw [eSeq_succ, mul_comm, pow_mul]

lemma XSeq_pos (n : ℕ) : 0 < XSeq n := by
  unfold XSeq; positivity

lemma XSeq_ge_10000 (n : ℕ) : 10000 ≤ XSeq n := by
  unfold XSeq
  have h1 : 10000 ≤ 2 ^ 14 := by decide
  have h2 : 14 ≤ eSeq n := le_trans (by decide) (eSeq_ge n)
  exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)

lemma XSeq_div16 (n : ℕ) : 16 * (XSeq n / 16) = XSeq n := by
  have hd : 16 ∣ XSeq n := by
    unfold XSeq
    have h4 : 4 ≤ eSeq n := le_trans (by decide) (eSeq_ge n)
    refine ⟨2 ^ (eSeq n - 4), ?_⟩
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_cancel' h4]
  exact Nat.mul_div_cancel' hd

lemma XSeq_div8 (n : ℕ) : 8 * (XSeq n / 8) = XSeq n := by
  have := XSeq_div16 n; omega

lemma XSeq_div4 (n : ℕ) : 4 * (XSeq n / 4) = XSeq n := by
  have := XSeq_div16 n; omega

lemma XSeq_div2 (n : ℕ) : 2 * (XSeq n / 2) = XSeq n := by
  have := XSeq_div16 n; omega

lemma linear_le_two_pow {k : ℕ} (hk : 1000 ≤ k) : 16 * 10000 * (100 * k) ≤ 2 ^ k := by
  have h24 : 16 * 10000 * 100 ≤ 2 ^ 24 := by decide
  have hrem : ∀ m : ℕ, 40 ≤ m → m + 24 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ r _ ih =>
      rw [pow_succ]
      omega
  have hk24 : 40 ≤ k - 24 := by omega
  have h1 : k ≤ 2 ^ (k - 24) := by
    have := hrem (k - 24) hk24
    omega
  calc 16 * 10000 * (100 * k) = (16 * 10000 * 100) * k := by ring
    _ ≤ 2 ^ 24 * 2 ^ (k - 24) := Nat.mul_le_mul h24 h1
    _ = 2 ^ (24 + (k - 24)) := (pow_add 2 24 (k - 24)).symm
    _ = 2 ^ k := by rw [Nat.add_sub_cancel' (by omega)]

lemma const_eSeq_le_XSeq (n : ℕ) : 16 * 10000 * eSeq (n + 1) ≤ XSeq n := by
  rw [eSeq_succ]
  exact linear_le_two_pow (eSeq_ge n)

lemma XSeq_pow_le_succ {n a b : ℕ} (hab : a ≤ b) : (XSeq n) ^ a ≤ (XSeq n) ^ b :=
  Nat.pow_le_pow_right (XSeq_pos n) hab

lemma XSeq_nat_pow_pos (n k : ℕ) : (0 : ℝ) < (((XSeq n) ^ k : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.pow_pos (XSeq_pos n))

lemma XSeq_nat_pow_nonneg (n k : ℕ) : (0 : ℝ) ≤ (((XSeq n) ^ k : ℕ) : ℝ) :=
  le_of_lt (XSeq_nat_pow_pos n k)

lemma XSeq_real_pow_mul_le {n a b : ℕ} {c : ℝ} (hc : c ≤ (XSeq n : ℝ) ^ a) :
    c * (XSeq n : ℝ) ^ b ≤ (XSeq n : ℝ) ^ (a + b) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg _) b)

lemma exists_five_distinct {α : Type*} (S : Finset α) (h5 : 5 ≤ S.card) :
    ∃ (u₁ u₂ u₃ u₄ u₅ : α),
      u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₄ ∈ S ∧ u₅ ∈ S ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₁ ≠ u₅ ∧
      u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₂ ≠ u₅ ∧
      u₃ ≠ u₄ ∧ u₃ ≠ u₅ ∧ u₄ ≠ u₅ := by
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨u₁, h₁⟩
  let S₁ := S.erase u₁
  have hS₁ : S₁.card = S.card - 1 := Finset.card_erase_of_mem h₁
  rcases Finset.card_pos.mp (by omega : 0 < S₁.card) with ⟨u₂, h₂⟩
  let S₂ := S₁.erase u₂
  have hS₂ : S₂.card = S₁.card - 1 := Finset.card_erase_of_mem h₂
  rcases Finset.card_pos.mp (by omega : 0 < S₂.card) with ⟨u₃, h₃⟩
  let S₃ := S₂.erase u₃
  have hS₃ : S₃.card = S₂.card - 1 := Finset.card_erase_of_mem h₃
  rcases Finset.card_pos.mp (by omega : 0 < S₃.card) with ⟨u₄, h₄⟩
  let S₄ := S₃.erase u₄
  have hS₄ : S₄.card = S₃.card - 1 := Finset.card_erase_of_mem h₄
  rcases Finset.card_pos.mp (by omega : 0 < S₄.card) with ⟨u₅, h₅⟩
  dsimp [S₄, S₃, S₂, S₁] at h₂ h₃ h₄ h₅
  simp only [Finset.mem_erase] at h₂ h₃ h₄ h₅
  exact ⟨u₁, u₂, u₃, u₄, u₅, h₁, h₂.2, h₃.2.2, h₄.2.2.2, h₅.2.2.2.2,
    h₂.1.symm, h₃.2.1.symm, h₄.2.2.1.symm, h₅.2.2.2.1.symm,
    h₃.1.symm, h₄.2.1.symm, h₅.2.2.1.symm,
    h₄.1.symm, h₅.2.1.symm, h₅.1.symm⟩

lemma exists_five_disjoint_triples {α : Type*} (S : Finset α)
    (T : α → Finset ℕ) (hdeg : ∀ u ∈ S, (S.filter (fun v => ¬ Disjoint (T u) (T v))).card ≤ 26)
    (hcard : 105 ≤ S.card) :
    ∃ (u₁ u₂ u₃ u₄ u₅ : α),
      u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₄ ∈ S ∧ u₅ ∈ S ∧
      Disjoint (T u₁) (T u₂) ∧ Disjoint (T u₁) (T u₃) ∧ Disjoint (T u₁) (T u₄) ∧ Disjoint (T u₁) (T u₅) ∧
      Disjoint (T u₂) (T u₃) ∧ Disjoint (T u₂) (T u₄) ∧ Disjoint (T u₂) (T u₅) ∧
      Disjoint (T u₃) (T u₄) ∧ Disjoint (T u₃) (T u₅) ∧
      Disjoint (T u₄) (T u₅) := by
  have hstep : ∀ A : Finset α, A ⊆ S → 1 ≤ A.card →
      ∃ u ∈ A, A.card - 26 ≤ (A.filter (fun v => Disjoint (T u) (T v))).card := by
    intro A hAS hA1
    rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨u, huA⟩
    refine ⟨u, huA, ?_⟩
    have hsum := card_filter_add_not A (fun v => Disjoint (T u) (T v))
    have hbad_le : (A.filter (fun v => ¬ Disjoint (T u) (T v))).card ≤ 26 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hAS)) (hdeg u (hAS huA))
    have hsum' : (A.filter (fun v => Disjoint (T u) (T v))).card +
        (A.filter (fun v => ¬ Disjoint (T u) (T v))).card = A.card := by
      rw [← hsum]
      congr 1
      · congr 1; ext x; simp
      · congr 1; ext x; simp
    omega
  rcases hstep S (Finset.Subset.refl S) (by omega) with ⟨u₁, hu₁, hc₁⟩
  let S₁ := S.filter (fun v => Disjoint (T u₁) (T v))
  have hS₁S : S₁ ⊆ S := Finset.filter_subset _ _
  have hcS₁ : 79 ≤ S₁.card := by dsimp [S₁]; omega
  rcases hstep S₁ hS₁S (by omega) with ⟨u₂, hu₂, hc₂⟩
  let S₂ := S₁.filter (fun v => Disjoint (T u₂) (T v))
  have hS₂S : S₂ ⊆ S := Finset.Subset.trans (Finset.filter_subset _ _) hS₁S
  have hcS₂ : 53 ≤ S₂.card := by dsimp [S₂]; omega
  rcases hstep S₂ hS₂S (by omega) with ⟨u₃, hu₃, hc₃⟩
  let S₃ := S₂.filter (fun v => Disjoint (T u₃) (T v))
  have hS₃S : S₃ ⊆ S := Finset.Subset.trans (Finset.filter_subset _ _) hS₂S
  have hcS₃ : 27 ≤ S₃.card := by dsimp [S₃]; omega
  rcases hstep S₃ hS₃S (by omega) with ⟨u₄, hu₄, hc₄⟩
  let S₄ := S₃.filter (fun v => Disjoint (T u₄) (T v))
  have hcS₄ : 1 ≤ S₄.card := by dsimp [S₄]; omega
  rcases Finset.card_pos.mp (by omega : 0 < S₄.card) with ⟨u₅, hu₅⟩
  have hm₂ := Finset.mem_filter.mp hu₂
  have hm₃ := Finset.mem_filter.mp hu₃
  have hm₃' := Finset.mem_filter.mp hm₃.1
  have hm₄ := Finset.mem_filter.mp hu₄
  have hm₄' := Finset.mem_filter.mp hm₄.1
  have hm₄'' := Finset.mem_filter.mp hm₄'.1
  have hm₅ := Finset.mem_filter.mp hu₅
  have hm₅' := Finset.mem_filter.mp hm₅.1
  have hm₅'' := Finset.mem_filter.mp hm₅'.1
  have hm₅''' := Finset.mem_filter.mp hm₅''.1
  exact ⟨u₁, u₂, u₃, u₄, u₅, hu₁, hm₂.1, hm₃'.1, hm₄''.1, hm₅'''.1,
    hm₂.2, hm₃'.2, hm₄''.2, hm₅'''.2,
    hm₃.2, hm₄'.2, hm₅''.2,
    hm₄.2, hm₅'.2,
    hm₅.2⟩

noncomputable def pStage (n x : ℕ) : ℝ :=
  Real.sqrt ((10000 * (eSeq (n + 1) : ℝ)) / (x : ℝ))

def badSet (A_prev B_cur T : Finset ℕ) : Finset ℕ :=
  T.filter (fun w => ∃ b ∈ B_cur, b / 2 ≤ w ∧ w < b ∧ b - w ∈ A_prev ∪ T)

lemma pStage_bounds {n x : ℕ} (hx : XSeq n ≤ x) :
    0 ≤ pStage n x ∧ pStage n x ≤ 1 := by
  unfold pStage
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sqrt_le_one]
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < x := lt_of_lt_of_le (XSeq_pos n) hx
    positivity
  rw [div_le_one hxpos]
  have h1 : 10000 * eSeq (n + 1) ≤ XSeq n := by
    have := const_eSeq_le_XSeq n; omega
  have h2 : 10000 * eSeq (n + 1) ≤ x := le_trans h1 hx
  exact_mod_cast h2

lemma pStage_hi_le {n x : ℕ} (hx : XSeq (n + 1) / 16 ≤ x) :
    pStage n x ≤ ((XSeq n : ℝ) ^ 49)⁻¹ := by
  unfold pStage
  have hXpos : (0 : ℝ) < (XSeq n : ℝ) := by have := XSeq_pos n; positivity
  rw [← one_div, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [one_div, inv_pow, ← one_div]
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have hdiv := XSeq_div16 (n + 1)
    have hpos := XSeq_pos (n + 1)
    have : 0 < x := by omega
    positivity
  rw [div_le_div_iff₀ hxpos (by positivity), one_mul]
  have hnat : 10000 * eSeq (n + 1) * ((XSeq n) ^ 49) ^ 2 ≤ x := by
    have h1 := const_eSeq_le_XSeq n
    have h2 : 16 * (10000 * eSeq (n + 1) * ((XSeq n) ^ 49) ^ 2) ≤ XSeq (n + 1) := by
      have h98 : ((XSeq n) ^ 49) ^ 2 = (XSeq n) ^ 98 := by rw [← pow_mul]
      calc 16 * (10000 * eSeq (n + 1) * ((XSeq n) ^ 49) ^ 2)
          = (16 * 10000 * eSeq (n + 1)) * (XSeq n) ^ 98 := by rw [h98]; ring
        _ ≤ (XSeq n) * (XSeq n) ^ 98 := Nat.mul_le_mul_right _ h1
        _ = (XSeq n) ^ 99 := by rw [← pow_succ']
        _ ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
        _ = XSeq (n + 1) := (XSeq_succ n).symm
    have hdiv := XSeq_div16 (n + 1)
    omega
  have hcast : ((10000 * eSeq (n + 1) * ((XSeq n) ^ 49) ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

lemma sum_pStage_le (n : ℕ) (U : Finset ℕ) (hU : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1))) :
    ∑ x ∈ U, pStage n x ≤ 2 * (XSeq n : ℝ) ^ 51 := by
  have hsub : U ⊆ Finset.Ico 1 (XSeq (n + 1) + 1) := by
    intro x hx
    have h1 := Finset.mem_Ico.mp (hU hx)
    have hpos := XSeq_pos n
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hle1 : ∑ x ∈ U, pStage n x ≤ ∑ x ∈ Finset.Ico 1 (XSeq (n + 1) + 1), pStage n x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Real.sqrt_nonneg _)
  have hrew : ∑ x ∈ Finset.Ico 1 (XSeq (n + 1) + 1), pStage n x =
      Real.sqrt (10000 * (eSeq (n + 1) : ℝ)) *
        ∑ x ∈ Finset.Ico 1 (XSeq (n + 1) + 1), (1 : ℝ) / Real.sqrt (x : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold pStage
    rw [Real.sqrt_div (by positivity), mul_one_div]
  have hsum := sum_inv_sqrt_le (XSeq (n + 1))
  have h2 : ∑ x ∈ U, pStage n x ≤
      2 * Real.sqrt (10000 * (eSeq (n + 1) : ℝ) * (XSeq (n + 1) : ℝ)) := by
    rw [hrew] at hle1
    calc ∑ x ∈ U, pStage n x
        ≤ Real.sqrt (10000 * (eSeq (n + 1) : ℝ)) * (2 * Real.sqrt (XSeq (n + 1) : ℝ)) :=
          le_trans hle1 (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _))
      _ = 2 * (Real.sqrt (10000 * (eSeq (n + 1) : ℝ)) * Real.sqrt (XSeq (n + 1) : ℝ)) := by ring
      _ = 2 * Real.sqrt (10000 * (eSeq (n + 1) : ℝ) * (XSeq (n + 1) : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]
  have hsq : Real.sqrt (10000 * (eSeq (n + 1) : ℝ) * (XSeq (n + 1) : ℝ)) ≤ (XSeq n : ℝ) ^ 51 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hnat : 10000 * eSeq (n + 1) * XSeq (n + 1) ≤ ((XSeq n) ^ 51) ^ 2 := by
      have h1 : 10000 * eSeq (n + 1) ≤ XSeq n := by have := const_eSeq_le_XSeq n; omega
      have h102 : ((XSeq n) ^ 51) ^ 2 = (XSeq n) ^ 102 := by rw [← pow_mul]
      calc 10000 * eSeq (n + 1) * XSeq (n + 1)
          ≤ XSeq n * (XSeq n) ^ 100 := by rw [XSeq_succ]; exact Nat.mul_le_mul_right _ h1
        _ = (XSeq n) ^ 101 := by rw [← pow_succ']
        _ ≤ (XSeq n) ^ 102 := XSeq_pow_le_succ (by decide)
        _ = ((XSeq n) ^ 51) ^ 2 := h102.symm
    have hcast : ((10000 * eSeq (n + 1) * XSeq (n + 1) : ℕ) : ℝ) ≤ (((XSeq n) ^ 51) ^ 2 : ℕ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  linarith

-- Helper 1: Range 1 Chernoff bound
lemma prob_event1 (n : ℕ) (A_prev F_cur : Finset ℕ)
    (hAp_dens : Real.sqrt ((XSeq n : ℝ) * (eSeq n : ℝ)) ≤
      ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).card : ℝ))
    (hF_lo : ∀ x ∈ F_cur, (XSeq n) ^ 89 ≤ x) :
    probOf (Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur) (pStage n)
      (fun T => ∃ m ∈ Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n),
        ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).filter (fun u => m - u ∈ T)).card < eSeq n) ≤
      1 / 10 := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  have hXpos : (0 : ℝ) < (XSeq n : ℝ) := by have := XSeq_pos n; positivity
  have hXge : (10000 : ℝ) ≤ (XSeq n : ℝ) := by exact_mod_cast XSeq_ge_10000 n
  have hstep1 := probOf_exists_le (Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n)) hp
    (fun m T => ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).filter (fun u => m - u ∈ T)).card < eSeq n)
  have hper : ∀ m ∈ Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n),
      probOf U p (fun T => ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).filter
        (fun u => m - u ∈ T)).card < eSeq n) ≤ ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    let A1 := A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)
    let B1 : Finset (Finset ℕ) := A1.image (fun u => ({m - u} : Finset ℕ))
    have hinj : Set.InjOn (fun u => ({m - u} : Finset ℕ)) (A1 : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : m - u₁ = m - u₂ := Finset.singleton_injective heq
      have hle₁ := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hu₁)).2).2
      have hle₂ := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hu₂)).2).2
      have hd2 := XSeq_div2 n
      omega
    have hBU : ∀ S ∈ B1, S ⊆ U := by
      intro S hS
      rw [Finset.mem_image] at hS
      rcases hS with ⟨u, hu, rfl⟩
      rw [Finset.singleton_subset_iff]
      have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
      have hd2 := XSeq_div2 n
      have hd4 := XSeq_div4 n
      have hlt89 : 3 * XSeq n < (XSeq n) ^ 89 := by
        have h1 : 3 < (XSeq n) ^ 88 := by
          calc 3 < XSeq n := by have := XSeq_ge_10000 n; omega
            _ = (XSeq n) ^ 1 := (pow_one _).symm
            _ ≤ (XSeq n) ^ 88 := XSeq_pow_le_succ (by decide)
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (XSeq_pos n)
        rw [← pow_succ] at h2
        exact h2
      have hlt100 : (XSeq n) ^ 89 < XSeq (n + 1) := by
        rw [XSeq_succ]
        exact Nat.pow_lt_pow_right (by have := XSeq_ge_10000 n; omega) (by decide)
      rw [Finset.mem_sdiff, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, fun hf => ?_⟩
      have := hF_lo (m - u) hf; omega
    have hdisj : (B1 : Set (Finset ℕ)).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hS₁ hS₂
      rcases hS₁ with ⟨u₁, _, rfl⟩
      rcases hS₂ with ⟨u₂, _, rfl⟩
      dsimp [Function.onFun, id_eq]
      rw [Finset.disjoint_singleton]
      intro heq
      exact hne (congr_arg (fun t => ({t} : Finset ℕ)) heq)
    have hmono : probOf U p (fun T => (A1.filter (fun u => m - u ∈ T)).card < eSeq n) ≤
        probOf U p (fun T => (B1.filter (fun S => S ⊆ T)).card ≤ eSeq n) := by
      refine probOf_mono hp (fun T _ hlt => ?_)
      have hcard_eq : (B1.filter (fun S => S ⊆ T)).card =
          (A1.filter (fun u => m - u ∈ T)).card := by
        have hfeq : B1.filter (fun S => S ⊆ T) =
            (A1.filter (fun u => m - u ∈ T)).image (fun u => ({m - u} : Finset ℕ)) := by
          ext S
          simp only [B1, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hsub⟩
            exact ⟨u, ⟨hu, Finset.singleton_subset_iff.mp hsub⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hmem⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, Finset.singleton_subset_iff.mpr hmem⟩
        rw [hfeq, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      omega
    have hch := probOf_chernoff_blocks hp B1 hBU hdisj (eSeq n)
    have hmu : 5 * (eSeq (n + 1) : ℝ) ≤ ∑ S ∈ B1, ∏ x ∈ S, p x := by
      rw [Finset.sum_image hinj]
      have hterm : ∀ u ∈ A1, 500 * Real.sqrt ((eSeq n : ℝ) / (XSeq n : ℝ)) ≤
          ∏ x ∈ ({m - u} : Finset ℕ), p x := by
        intro u hu
        rw [Finset.prod_singleton]
        unfold p pStage
        have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
        have hd2 := XSeq_div2 n
        have hle4 : m - u ≤ 4 * XSeq n := by omega
        have hpos : (0 : ℝ) < ((m - u : ℕ) : ℝ) := by
          have : 0 < m - u := by omega
          positivity
        have h1 : (10000 * (eSeq (n + 1) : ℝ)) / (4 * (XSeq n : ℝ)) ≤
            (10000 * (eSeq (n + 1) : ℝ)) / ((m - u : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hle4)
        have h2 : (10000 * (eSeq (n + 1) : ℝ)) / (4 * (XSeq n : ℝ)) =
            (500 : ℝ) ^ 2 * ((eSeq n : ℝ) / (XSeq n : ℝ)) := by
          rw [eSeq_succ]; push_cast; ring
        rw [h2] at h1
        have h3 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h3
        exact h3
      have hsq : Real.sqrt ((XSeq n : ℝ) * (eSeq n : ℝ)) *
          Real.sqrt ((eSeq n : ℝ) / (XSeq n : ℝ)) = (eSeq n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (XSeq n : ℝ) * (eSeq n : ℝ) * ((eSeq n : ℝ) / (XSeq n : ℝ)) = (eSeq n : ℝ) ^ 2 := by
          have hne : (XSeq n : ℝ) ≠ 0 := ne_of_gt hXpos
          field_simp
        rw [this, Real.sqrt_sq (by positivity)]
      calc 5 * (eSeq (n + 1) : ℝ)
          = 500 * (eSeq n : ℝ) := by rw [eSeq_succ]; push_cast; ring
        _ = Real.sqrt ((XSeq n : ℝ) * (eSeq n : ℝ)) *
            (500 * Real.sqrt ((eSeq n : ℝ) / (XSeq n : ℝ))) := by
              rw [← mul_assoc, mul_comm _ (500 : ℝ), mul_assoc, hsq]
        _ ≤ (A1.card : ℝ) * (500 * Real.sqrt ((eSeq n : ℝ) / (XSeq n : ℝ))) :=
            mul_le_mul_of_nonneg_right hAp_dens (by positivity)
        _ = ∑ _u ∈ A1, (500 * Real.sqrt ((eSeq n : ℝ) / (XSeq n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ A1, ∏ x ∈ ({m - u} : Finset ℕ), p x := Finset.sum_le_sum hterm
    have hce : (2 : ℝ) ^ (eSeq n) * Real.exp (-(∑ S ∈ B1, ∏ x ∈ S, p x) / 2) ≤
        ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ := by
      refine two_pow_mul_exp_neg_le ?_
      have hsucc : (eSeq (n + 1) : ℝ) = 100 * (eSeq n : ℝ) := by rw [eSeq_succ]; push_cast; ring
      push_cast
      linarith
    exact le_trans (le_trans hmono hch) hce
  have hX1pos : (0 : ℝ) < (XSeq (n + 1) : ℝ) := by have := XSeq_pos (n + 1); positivity
  calc probOf U p (fun T => ∃ m ∈ Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n),
          ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).filter (fun u => m - u ∈ T)).card < eSeq n)
      ≤ ∑ m ∈ Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n),
          probOf U p (fun T => ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).filter
            (fun u => m - u ∈ T)).card < eSeq n) := hstep1
    _ ≤ ∑ _m ∈ Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n), ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ :=
        Finset.sum_le_sum hper
    _ = ((Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n)).card : ℝ) *
          ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (XSeq n : ℝ)) * ((XSeq (n + 1) : ℝ) ^ 2)⁻¹ := by
        have hc : ((Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n)).card : ℝ) ≤ 3 * (XSeq n : ℝ) := by
          rw [Nat.card_Ico]; exact_mod_cast (by omega : 3 * XSeq n - 3 * (XSeq n / 2) ≤ 3 * XSeq n)
        have hpow : (2 : ℝ) ^ (2 * eSeq (n + 1)) = (XSeq (n + 1) : ℝ) ^ 2 := by
          unfold XSeq; rw [mul_comm, pow_mul]; push_cast; rfl
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 1 / 10 := by
        rw [← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hle1 : (XSeq n : ℝ) ≤ (XSeq (n + 1) : ℝ) := by
          rw [XSeq_succ]; push_cast
          calc (XSeq n : ℝ) = (XSeq n : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (XSeq n : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
        have h1 : (30 : ℝ) ≤ (XSeq (n + 1) : ℝ) := by linarith
        nlinarith

-- Helper 2: Range 2 Chernoff bound
lemma prob_event2 (n : ℕ) (B_cur F_cur : Finset ℕ)
    (hF_card : F_cur.card ≤ (XSeq n) ^ 5)
    (hF_lo : ∀ x ∈ F_cur, (XSeq n) ^ 89 ≤ x) :
    probOf (Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur) (pStage n)
      (fun T => ∃ m ∈ Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur,
        ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T)).card < eSeq n + 105) ≤
      1 / 10 := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  have hX1pos : (0 : ℝ) < (XSeq (n + 1) : ℝ) := by have := XSeq_pos (n + 1); positivity
  have hstep2 := probOf_exists_le (Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur) hp
    (fun m T => ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T)).card < eSeq n + 105)
  have hper : ∀ m ∈ Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur,
      probOf U p (fun T => ((Finset.Ico (m / 3 + 1) (m / 2)).filter
        (fun u => u ∈ T ∧ m - u ∈ T)).card < eSeq n + 105) ≤ ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ := by
    intro m hm
    have hmI := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hm).1
    have hd2 := XSeq_div2 (n + 1)
    let G := (Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ U ∧ m - u ∈ U)
    let B2 : Finset (Finset ℕ) := G.image (fun u => ({u, m - u} : Finset ℕ))
    have hu_lt : ∀ u ∈ G, u < m - u := by
      intro u hu; have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1; omega
    have hinj : Set.InjOn (fun u => ({u, m - u} : Finset ℕ)) (G : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hlt₁ := hu_lt u₁ (Finset.mem_coe.mp hu₁)
      have hlt₂ := hu_lt u₂ (Finset.mem_coe.mp hu₂)
      have hm₁ : u₁ ∈ ({u₂, m - u₂} : Finset ℕ) := by rw [← heq]; simp
      have hm₂ : u₂ ∈ ({u₁, m - u₁} : Finset ℕ) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      omega
    have hBU : ∀ S ∈ B2, S ⊆ U := by
      intro S hS; rw [Finset.mem_image] at hS; rcases hS with ⟨u, hu, rfl⟩
      have hgu := (Finset.mem_filter.mp hu).2
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hgu.1; exact hgu.2
    have hdisj : (B2 : Set (Finset ℕ)).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hS₁ hS₂
      rcases hS₁ with ⟨u₁, hu₁, rfl⟩; rcases hS₂ with ⟨u₂, hu₂, rfl⟩
      have hlt₁ := hu_lt u₁ hu₁; have hlt₂ := hu_lt u₂ hu₂
      have hu12 : u₁ ≠ u₂ := fun h => hne (by rw [h])
      dsimp [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> omega
    have hmono : probOf U p (fun T => ((Finset.Ico (m / 3 + 1) (m / 2)).filter
          (fun u => u ∈ T ∧ m - u ∈ T)).card < eSeq n + 105) ≤
        probOf U p (fun T => (B2.filter (fun S => S ⊆ T)).card ≤ eSeq n + 105) := by
      refine probOf_mono hp (fun T hTU hlt => ?_)
      have hcard_eq : (B2.filter (fun S => S ⊆ T)).card =
          ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T)).card := by
        have hfeq : B2.filter (fun S => S ⊆ T) =
            ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T)).image
              (fun u => ({u, m - u} : Finset ℕ)) := by
          ext S; simp only [B2, G, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, ⟨huI, _, _⟩, rfl⟩, hsub⟩
            exact ⟨u, ⟨huI, hsub (by simp), hsub (by simp)⟩, rfl⟩
          · rintro ⟨u, ⟨huI, huT, hvT⟩, rfl⟩
            refine ⟨⟨u, ⟨huI, hTU huT, hTU hvT⟩, rfl⟩, ?_⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        have hsubG : ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T) : Set ℕ) ⊆
            (G : Set ℕ) := by
          intro u hu; rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, hTU hu.2.1, hTU hu.2.2⟩
        rw [hfeq, Finset.card_image_of_injOn (hinj.mono hsubG)]
      omega
    have hch := probOf_chernoff_blocks hp B2 hBU hdisj (eSeq n + 105)
    have hGcard : m / 8 ≤ G.card := by
      have hIco_ge : m / 6 - 3 ≤ (Finset.Ico (m / 3 + 1) (m / 2)).card := by rw [Nat.card_Ico]; omega
      have hbad_sub : (Finset.Ico (m / 3 + 1) (m / 2)) \ G ⊆
          F_cur ∪ F_cur.image (fun y => m - y) := by
        intro u hu; rw [Finset.mem_sdiff] at hu
        have huI := Finset.mem_Ico.mp hu.1
        have h1 : u ∈ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have h2 : m - u ∈ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hnot : ¬ (u ∈ U ∧ m - u ∈ U) := fun h => hu.2 (Finset.mem_filter.mpr ⟨hu.1, h⟩)
        by_cases huF : u ∈ F_cur
        · exact Finset.mem_union_left _ huF
        · refine Finset.mem_union_right _ ?_
          rw [Finset.mem_image]
          have hvF : m - u ∈ F_cur := by
            by_contra hnv
            exact hnot ⟨Finset.mem_sdiff.mpr ⟨h1, huF⟩, Finset.mem_sdiff.mpr ⟨h2, hnv⟩⟩
          exact ⟨m - u, hvF, by omega⟩
      by_cases hm89 : m < (XSeq n) ^ 89
      · have hGeq : G = Finset.Ico (m / 3 + 1) (m / 2) := by
          rw [Finset.filter_eq_self]
          intro u hu; have huI := Finset.mem_Ico.mp hu
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, fun hf => ?_⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, fun hf => ?_⟩⟩
          · have := hF_lo u hf; omega
          · have := hF_lo (m - u) hf; omega
        rw [hGeq, Nat.card_Ico]
        have : 30000 ≤ m := by have := XSeq_ge_10000 n; omega
        omega
      · have hbad_card : ((Finset.Ico (m / 3 + 1) (m / 2)) \ G).card ≤ 2 * (XSeq n) ^ 5 := by
          calc ((Finset.Ico (m / 3 + 1) (m / 2)) \ G).card
              ≤ (F_cur ∪ F_cur.image (fun y => m - y)).card := Finset.card_le_card hbad_sub
            _ ≤ F_cur.card + (F_cur.image (fun y => m - y)).card := Finset.card_union_le _ _
            _ ≤ F_cur.card + F_cur.card := Nat.add_le_add_left Finset.card_image_le _
            _ ≤ 2 * (XSeq n) ^ 5 := by omega
        have hsub_card : (Finset.Ico (m / 3 + 1) (m / 2)).card ≤
            G.card + ((Finset.Ico (m / 3 + 1) (m / 2)) \ G).card := by
          have := Finset.card_sdiff_add_card_inter (Finset.Ico (m / 3 + 1) (m / 2)) G
          have hle : (Finset.Ico (m / 3 + 1) (m / 2) ∩ G).card ≤ G.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        have hpow : 100 * (XSeq n) ^ 5 + 100 ≤ (XSeq n) ^ 89 := by
          have h1 : 101 ≤ (XSeq n) ^ 84 := by
            calc 101 ≤ XSeq n := by have := XSeq_ge_10000 n; omega
              _ = (XSeq n) ^ 1 := (pow_one _).symm
              _ ≤ (XSeq n) ^ 84 := XSeq_pow_le_succ (by decide)
          have h2 := Nat.mul_le_mul_right ((XSeq n) ^ 5) h1
          rw [← pow_add, show 84 + 5 = 89 by decide] at h2
          have h4 : 100 ≤ (XSeq n) ^ 5 := by
            calc 100 ≤ XSeq n := by have := XSeq_ge_10000 n; omega
              _ = (XSeq n) ^ 1 := (pow_one _).symm
              _ ≤ (XSeq n) ^ 5 := XSeq_pow_le_succ (by decide)
          omega
        omega
    have hmu : 1000 * (eSeq (n + 1) : ℝ) ≤ ∑ S ∈ B2, ∏ x ∈ S, p x := by
      rw [Finset.sum_image hinj]
      have hterm : ∀ u ∈ G, 10000 * (eSeq (n + 1) : ℝ) / (m : ℝ) ≤
          ∏ x ∈ ({u, m - u} : Finset ℕ), p x := by
        intro u hu
        have hlt := hu_lt u hu
        rw [Finset.prod_pair (ne_of_lt hlt)]
        unfold p pStage
        have hupos : (0 : ℝ) < (u : ℝ) := by
          have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
          have : 0 < u := by omega
          positivity
        have hvpos : (0 : ℝ) < ((m - u : ℕ) : ℝ) := by
          have : 0 < m - u := by omega
          positivity
        have h1 : Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) ≤
            Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (u : ℝ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hupos (by exact_mod_cast (by omega : u ≤ m)))
        have h2 : Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) ≤
            Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / ((m - u : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hvpos (by exact_mod_cast (by omega : m - u ≤ m)))
        have hsq : Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) *
            Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) =
            10000 * (eSeq (n + 1) : ℝ) / (m : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc 10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)
            = Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) *
              Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) := hsq.symm
          _ ≤ Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / (u : ℝ)) *
              Real.sqrt (10000 * (eSeq (n + 1) : ℝ) / ((m - u : ℕ) : ℝ)) :=
              mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hGreal : (m : ℝ) / 10 ≤ (G.card : ℝ) := by
        have : m ≤ 10 * G.card := by have := XSeq_ge_10000 n; omega
        have hcast : (m : ℝ) ≤ 10 * (G.card : ℝ) := by exact_mod_cast this
        linarith
      have hmpos : (0 : ℝ) < (m : ℝ) := by
        have hm0 : 0 < m := by have := XSeq_pos n; omega
        exact Nat.cast_pos.mpr hm0
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
      calc 1000 * (eSeq (n + 1) : ℝ)
          = ((m : ℝ) / 10) * (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) := by field_simp; ring
        _ ≤ (G.card : ℝ) * (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hGreal (by positivity)
        _ = ∑ _u ∈ G, (10000 * (eSeq (n + 1) : ℝ) / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ G, ∏ x ∈ ({u, m - u} : Finset ℕ), p x := Finset.sum_le_sum hterm
    have hce : (2 : ℝ) ^ (eSeq n + 105) * Real.exp (-(∑ S ∈ B2, ∏ x ∈ S, p x) / 2) ≤
        ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ := by
      refine two_pow_mul_exp_neg_le ?_
      have hsucc : (eSeq (n + 1) : ℝ) = 100 * (eSeq n : ℝ) := by rw [eSeq_succ]; push_cast; ring
      have he1000 : (1000 : ℝ) ≤ (eSeq n : ℝ) := by exact_mod_cast eSeq_ge n
      push_cast
      linarith
    exact le_trans (le_trans hmono hch) hce
  calc probOf U p (fun T => ∃ m ∈ Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur,
          ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T)).card < eSeq n + 105)
      ≤ ∑ m ∈ Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur,
          probOf U p (fun T => ((Finset.Ico (m / 3 + 1) (m / 2)).filter
            (fun u => u ∈ T ∧ m - u ∈ T)).card < eSeq n + 105) := hstep2
    _ ≤ ∑ _m ∈ Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur,
          ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ := Finset.sum_le_sum hper
    _ = (((Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur).card) : ℝ) *
          ((2 : ℝ) ^ (2 * eSeq (n + 1)))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (XSeq (n + 1) : ℝ)) * ((XSeq (n + 1) : ℝ) ^ 2)⁻¹ := by
        have hc : (((Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur).card) : ℝ) ≤
            2 * (XSeq (n + 1) : ℝ) := by
          have h1 := Finset.card_le_card (Finset.sdiff_subset
            (s := Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2))) (t := B_cur))
          rw [Nat.card_Ico] at h1
          have hd2 := XSeq_div2 (n + 1)
          exact_mod_cast (by omega :
            (Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur).card ≤ 2 * XSeq (n + 1))
        have hpow : (2 : ℝ) ^ (2 * eSeq (n + 1)) = (XSeq (n + 1) : ℝ) ^ 2 := by
          unfold XSeq; rw [mul_comm, pow_mul]; push_cast; rfl
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 1 / 10 := by
        rw [← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hX1ge : (10000 : ℝ) ≤ (XSeq (n + 1) : ℝ) := by exact_mod_cast XSeq_ge_10000 (n + 1)
        nlinarith

-- Helper 3a: Per-m bound for Event 3 (badSet kills >= 105 pairs of m)
def wOf (m : ℕ) (t : ℕ × ℕ × Bool) : ℕ :=
  t.2.1 - (if t.2.2 then t.1 else m - t.1)

def reqOf (m : ℕ) (U : Finset ℕ) (t : ℕ × ℕ × Bool) : Finset ℕ :=
  if wOf m t ∈ U then {t.1, m - t.1, wOf m t} else {t.1, m - t.1}

lemma prob_event3_single (n m : ℕ) (A_prev B_cur F_cur : Finset ℕ)
    (hAp_sub : A_prev ⊆ Finset.Ico 1 (XSeq n))
    (hB_card : B_cur.card ≤ (XSeq n) ^ 2)
    (hBhalf : ∀ b ∈ B_cur, b / 2 ∈ F_cur)
    (hm : m ∈ Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur) :
    probOf (Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur) (pStage n)
      (fun T => 105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
        (fun u => u ∈ T ∧ m - u ∈ T ∧
          (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card) ≤
      ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  have hXpos : (0 : ℝ) < (XSeq n : ℝ) := by have := XSeq_pos n; positivity
  have hXge : (10000 : ℝ) ≤ (XSeq n : ℝ) := by exact_mod_cast XSeq_ge_10000 n
  have hmI := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hm).1
  have hmB : m ∉ B_cur := (Finset.mem_sdiff.mp hm).2
  have hd16 := XSeq_div16 (n + 1)
  have hd4 := XSeq_div4 (n + 1)
  have hd2 := XSeq_div2 (n + 1)
  have hX1ge : 10000 ≤ XSeq (n + 1) := XSeq_ge_10000 (n + 1)
  let Cand : Finset (ℕ × ℕ × Bool) :=
    ((Finset.Ico (m / 3 + 1) (m / 2)) ×ˢ (B_cur ×ˢ ({true, false} : Finset Bool))).filter
      (fun t =>
        let u := t.1; let b := t.2.1; let side := t.2.2
        let x := if side then u else m - u
        u ∈ U ∧ m - u ∈ U ∧ b / 2 ≤ x ∧ x < b ∧ b - x ∈ A_prev ∪ U)
  let CaseI_idx := (Finset.Ico 1 (XSeq (n + 1))) ×ˢ
    (({true, false} : Finset Bool) ×ˢ (B_cur ×ˢ (B_cur ×ˢ (B_cur ×ˢ (B_cur ×ˢ B_cur)))))
  let setOfI : ℕ × Bool × ℕ × ℕ × ℕ × ℕ × ℕ → Finset ℕ := fun q =>
    let w := q.1; let side := q.2.1
    let b₁ := q.2.2.1; let b₂ := q.2.2.2.1; let b₃ := q.2.2.2.2.1
    let b₄ := q.2.2.2.2.2.1; let b₅ := q.2.2.2.2.2.2
    let mk : ℕ → Finset ℕ := fun b =>
      if side then {b - w, m - (b - w)} else {m - (b - w), b - w}
    mk b₁ ∪ mk b₂ ∪ mk b₃ ∪ mk b₄ ∪ mk b₅
  let EventI : Finset ℕ → Prop := fun T =>
    ∃ q ∈ CaseI_idx, (setOfI q).card = 10 ∧
      (∀ x ∈ setOfI q, x ∈ U ∧ XSeq (n + 1) / 16 ≤ x) ∧ setOfI q ⊆ T
  let CaseII_idx := Cand ×ˢ (Cand ×ˢ (Cand ×ˢ (Cand ×ˢ Cand)))
  let goodII : (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) → Prop :=
    fun q =>
      Disjoint (reqOf m U q.1) (reqOf m U q.2.1) ∧ Disjoint (reqOf m U q.1) (reqOf m U q.2.2.1) ∧
      Disjoint (reqOf m U q.1) (reqOf m U q.2.2.2.1) ∧ Disjoint (reqOf m U q.1) (reqOf m U q.2.2.2.2) ∧
      Disjoint (reqOf m U q.2.1) (reqOf m U q.2.2.1) ∧ Disjoint (reqOf m U q.2.1) (reqOf m U q.2.2.2.1) ∧
      Disjoint (reqOf m U q.2.1) (reqOf m U q.2.2.2.2) ∧ Disjoint (reqOf m U q.2.2.1) (reqOf m U q.2.2.2.1) ∧
      Disjoint (reqOf m U q.2.2.1) (reqOf m U q.2.2.2.2) ∧ Disjoint (reqOf m U q.2.2.2.1) (reqOf m U q.2.2.2.2)
  let setOfII : (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) → Finset ℕ :=
    fun q => reqOf m U q.1 ∪ reqOf m U q.2.1 ∪ reqOf m U q.2.2.1 ∪ reqOf m U q.2.2.2.1 ∪ reqOf m U q.2.2.2.2
  let EventII : Finset ℕ → Prop := fun T =>
    ∃ q ∈ CaseII_idx.filter goodII, setOfII q ⊆ T
  -- Deterministic implication: >= 105 killed pairs → EventI T ∨ EventII T
  have himp : ∀ T ⊆ U, 105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
        (fun u => u ∈ T ∧ m - u ∈ T ∧
          (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card →
      EventI T ∨ EventII T := by
    intro T hTU hge105
    let Bad := (Finset.Ico (m / 3 + 1) (m / 2)).filter
      (fun u => u ∈ T ∧ m - u ∈ T ∧
        (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))
    have hwit : ∀ u ∈ Bad, ∃ b ∈ B_cur, ∃ side : Bool,
        let x := if side then u else m - u
        b / 2 ≤ x ∧ x < b ∧ b - x ∈ A_prev ∪ T := by
      intro u hu
      have hmem := (Finset.mem_filter.mp hu).2
      rcases hmem.2.2 with hbu | hbv
      · rcases (Finset.mem_filter.mp hbu).2 with ⟨b, hb, h1, h2, h3⟩
        exact ⟨b, hb, true, h1, h2, h3⟩
      · rcases (Finset.mem_filter.mp hbv).2 with ⟨b, hb, h1, h2, h3⟩
        exact ⟨b, hb, false, h1, h2, h3⟩
    let bw : ℕ → ℕ := fun u => if h : u ∈ Bad then (hwit u h).choose else 0
    let sw : ℕ → Bool := fun u => if h : u ∈ Bad then (hwit u h).choose_spec.2.choose else true
    let xw : ℕ → ℕ := fun u => if sw u then u else m - u
    let ww : ℕ → ℕ := fun u => bw u - xw u
    have hws : ∀ u ∈ Bad, bw u ∈ B_cur ∧ bw u / 2 ≤ xw u ∧ xw u < bw u ∧
        ww u ∈ A_prev ∪ T := by
      intro u hu
      have h1 := (hwit u hu).choose_spec
      have h2 := h1.2.choose_spec
      simp only [bw, sw, xw, ww, hu, ↓reduceDIte]
      exact ⟨h1.1, h2⟩
    have hwu_in_cand : ∀ u ∈ Bad, (u, bw u, sw u) ∈ Cand := by
      intro u hu
      have hmf := Finset.mem_filter.mp hu
      have hspec := hws u hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hmf.1, Finset.mem_product.mpr ⟨hspec.1, by cases sw u <;> simp⟩⟩, ?_⟩
      refine ⟨hTU hmf.2.1, hTU hmf.2.2.1, hspec.2.1, hspec.2.2.1, ?_⟩
      rcases Finset.mem_union.mp hspec.2.2.2 with ha | ht
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (hTU ht)
    have hreq_sub_T : ∀ u ∈ Bad, reqOf m U (u, bw u, sw u) ⊆ T := by
      intro u hu
      have hmf := Finset.mem_filter.mp hu
      have hspec := hws u hu
      have hw_eq : wOf m (u, bw u, sw u) = ww u := rfl
      unfold reqOf
      rw [hw_eq]
      by_cases hwU : ww u ∈ U
      · simp only [hwU, ↓reduceIte]
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hmf.2.1
        · exact hmf.2.2.1
        · rcases Finset.mem_union.mp hspec.2.2.2 with ha | ht
          · exfalso
            have ha' := Finset.mem_Ico.mp (hAp_sub ha)
            have hu' := Finset.mem_Ico.mp (hU_sub hwU)
            omega
          · exact ht
      · simp only [hwU, ↓reduceIte]
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hmf.2.1
        · exact hmf.2.2.1
    by_cases hheavy : ∃ w, 9 ≤ (Bad.filter (fun u => ww u = w)).card
    · left
      rcases hheavy with ⟨w, hw9⟩
      let Sw := Bad.filter (fun u => ww u = w)
      have hsplit : (Sw.filter (fun u => sw u = true)).card +
          (Sw.filter (fun u => sw u = false)).card = Sw.card := by
        have hs0 := card_filter_add_not Sw (fun u => sw u = true)
        rw [← hs0]
        congr 1
        · congr 1; ext u; simp
        · congr 1; ext u; simp
      have hSw9 : 9 ≤ Sw.card := hw9
      have h5 : ∃ side : Bool, 5 ≤ (Sw.filter (fun u => sw u = side)).card := by
        by_cases hT : 5 ≤ (Sw.filter (fun u => sw u = true)).card
        · exact ⟨true, hT⟩
        · exact ⟨false, by omega⟩
      rcases h5 with ⟨side, hside5⟩
      let S5 := Sw.filter (fun u => sw u = side)
      rcases exists_five_distinct S5 hside5 with
        ⟨u₁, u₂, u₃, u₄, u₅, hu₁, hu₂, hu₃, hu₄, hu₅,
         h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
      have hS5_prop : ∀ u ∈ S5, u ∈ Bad ∧ ww u = w ∧ sw u = side := by
        intro u hu
        have h1 := Finset.mem_filter.mp hu
        have h2 := Finset.mem_filter.mp h1.1
        exact ⟨h2.1, h2.2, h1.2⟩
      have hw_ico : w ∈ Finset.Ico 1 (XSeq (n + 1)) := by
        have hp1 := hS5_prop u₁ hu₁
        have hs1 := hws u₁ hp1.1
        rw [hp1.2.1] at hs1
        rcases Finset.mem_union.mp hs1.2.2.2 with ha | ht
        · have h1 := Finset.mem_Ico.mp (hAp_sub ha)
          have hlt : XSeq n ≤ XSeq (n + 1) := by
            rw [XSeq_succ]; calc XSeq n = (XSeq n) ^ 1 := (pow_one _).symm
              _ ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
          exact Finset.mem_Ico.mpr ⟨h1.1, lt_of_lt_of_le h1.2 hlt⟩
        · have h1 := Finset.mem_Ico.mp (hU_sub (hTU ht))
          have hpos := XSeq_pos n
          exact Finset.mem_Ico.mpr ⟨by omega, h1.2⟩
      let q : ℕ × Bool × ℕ × ℕ × ℕ × ℕ × ℕ := (w, side, bw u₁, bw u₂, bw u₃, bw u₄, bw u₅)
      have hmk_eq : ∀ u ∈ S5,
          (if side then ({bw u - w, m - (bw u - w)} : Finset ℕ)
           else {m - (bw u - w), bw u - w}) = {u, m - u} := by
        intro u hu
        have hpu := hS5_prop u hu
        have hsu := hws u hpu.1
        have huI := Finset.mem_Ico.mp (Finset.mem_filter.mp hpu.1).1
        cases side with
        | true =>
          simp only [↓reduceIte]
          have hxw : xw u = u := by simp [xw, hpu.2.2]
          have hbw : bw u - w = u := by
            have : ww u = bw u - u := by simp [ww, hxw]
            have hlt : u < bw u := by have h := hsu.2.2.1; rwa [hxw] at h
            omega
          rw [hbw]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hxw : xw u = m - u := by simp [xw, hpu.2.2]
          have hbw : bw u - w = m - u := by
            have : ww u = bw u - (m - u) := by simp [ww, hxw]
            have hlt : m - u < bw u := by have h := hsu.2.2.1; rwa [hxw] at h
            omega
          rw [hbw, show m - (m - u) = u by omega]
      have hq_mem : q ∈ CaseI_idx := by
        refine Finset.mem_product.mpr ⟨hw_ico, Finset.mem_product.mpr ⟨by dsimp [q]; cases side <;> simp, ?_⟩⟩
        exact Finset.mem_product.mpr ⟨(hws u₁ (hS5_prop u₁ hu₁).1).1,
          Finset.mem_product.mpr ⟨(hws u₂ (hS5_prop u₂ hu₂).1).1,
          Finset.mem_product.mpr ⟨(hws u₃ (hS5_prop u₃ hu₃).1).1,
          Finset.mem_product.mpr ⟨(hws u₄ (hS5_prop u₄ hu₄).1).1,
          (hws u₅ (hS5_prop u₅ hu₅).1).1⟩⟩⟩⟩
      have hset_eq : setOfI q =
          ({u₁, m - u₁} : Finset ℕ) ∪ {u₂, m - u₂} ∪ {u₃, m - u₃} ∪ {u₄, m - u₄} ∪ {u₅, m - u₅} := by
        dsimp [setOfI, q]
        rw [hmk_eq u₁ hu₁, hmk_eq u₂ hu₂, hmk_eq u₃ hu₃, hmk_eq u₄ hu₄, hmk_eq u₅ hu₅]
      have hpair_prop : ∀ u ∈ S5, u < m - u ∧ u ∈ T ∧ m - u ∈ T ∧
          XSeq (n + 1) / 16 ≤ u ∧ XSeq (n + 1) / 16 ≤ m - u := by
        intro u hu
        have hmf := Finset.mem_filter.mp (hS5_prop u hu).1
        have huI := Finset.mem_Ico.mp hmf.1
        exact ⟨by omega, hmf.2.1, hmf.2.2.1, by omega, by omega⟩
      have hpair_disj : ∀ a ∈ S5, ∀ b ∈ S5, a ≠ b →
          Disjoint ({a, m - a} : Finset ℕ) ({b, m - b} : Finset ℕ) := by
        intro a ha b hb hab
        have hpa := (hpair_prop a ha).1; have hpb := (hpair_prop b hb).1
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
        rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> omega
      have hcard10 : (setOfI q).card = 10 := by
        rw [hset_eq]
        have hc_pair : ∀ u ∈ S5, ({u, m - u} : Finset ℕ).card = 2 :=
          fun u hu => Finset.card_pair (ne_of_lt (hpair_prop u hu).1)
        have hd12 : Disjoint ({u₁, m - u₁} : Finset ℕ) {u₂, m - u₂} := hpair_disj u₁ hu₁ u₂ hu₂ h12
        have hd123 : Disjoint ({u₁, m - u₁} ∪ {u₂, m - u₂} : Finset ℕ) {u₃, m - u₃} :=
          Finset.disjoint_union_left.mpr ⟨hpair_disj u₁ hu₁ u₃ hu₃ h13, hpair_disj u₂ hu₂ u₃ hu₃ h23⟩
        have hd1234 : Disjoint ({u₁, m - u₁} ∪ {u₂, m - u₂} ∪ {u₃, m - u₃} : Finset ℕ) {u₄, m - u₄} :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨hpair_disj u₁ hu₁ u₄ hu₄ h14, hpair_disj u₂ hu₂ u₄ hu₄ h24⟩, hpair_disj u₃ hu₃ u₄ hu₄ h34⟩
        have hd12345 : Disjoint ({u₁, m - u₁} ∪ {u₂, m - u₂} ∪ {u₃, m - u₃} ∪ {u₄, m - u₄} : Finset ℕ) {u₅, m - u₅} :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨hpair_disj u₁ hu₁ u₅ hu₅ h15, hpair_disj u₂ hu₂ u₅ hu₅ h25⟩,
            hpair_disj u₃ hu₃ u₅ hu₅ h35⟩, hpair_disj u₄ hu₄ u₅ hu₅ h45⟩
        rw [Finset.card_union_of_disjoint hd12345, Finset.card_union_of_disjoint hd1234,
          Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
          hc_pair u₁ hu₁, hc_pair u₂ hu₂, hc_pair u₃ hu₃, hc_pair u₄ hu₄, hc_pair u₅ hu₅]
      refine ⟨q, hq_mem, hcard10, ?_, ?_⟩
      · intro x hx
        rw [hset_eq] at hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ((((hx | hx) | (hx | hx)) | (hx | hx)) | (hx | hx)) | (hx | hx)
        · rw [hx]; exact ⟨hTU (hpair_prop u₁ hu₁).2.1, (hpair_prop u₁ hu₁).2.2.2.1⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₁ hu₁).2.2.1, (hpair_prop u₁ hu₁).2.2.2.2⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₂ hu₂).2.1, (hpair_prop u₂ hu₂).2.2.2.1⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₂ hu₂).2.2.1, (hpair_prop u₂ hu₂).2.2.2.2⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₃ hu₃).2.1, (hpair_prop u₃ hu₃).2.2.2.1⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₃ hu₃).2.2.1, (hpair_prop u₃ hu₃).2.2.2.2⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₄ hu₄).2.1, (hpair_prop u₄ hu₄).2.2.2.1⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₄ hu₄).2.2.1, (hpair_prop u₄ hu₄).2.2.2.2⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₅ hu₅).2.1, (hpair_prop u₅ hu₅).2.2.2.1⟩
        · rw [hx]; exact ⟨hTU (hpair_prop u₅ hu₅).2.2.1, (hpair_prop u₅ hu₅).2.2.2.2⟩
      · intro x hx
        rw [hset_eq] at hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ((((hx | hx) | (hx | hx)) | (hx | hx)) | (hx | hx)) | (hx | hx)
        · rw [hx]; exact (hpair_prop u₁ hu₁).2.1
        · rw [hx]; exact (hpair_prop u₁ hu₁).2.2.1
        · rw [hx]; exact (hpair_prop u₂ hu₂).2.1
        · rw [hx]; exact (hpair_prop u₂ hu₂).2.2.1
        · rw [hx]; exact (hpair_prop u₃ hu₃).2.1
        · rw [hx]; exact (hpair_prop u₃ hu₃).2.2.1
        · rw [hx]; exact (hpair_prop u₄ hu₄).2.1
        · rw [hx]; exact (hpair_prop u₄ hu₄).2.2.1
        · rw [hx]; exact (hpair_prop u₅ hu₅).2.1
        · rw [hx]; exact (hpair_prop u₅ hu₅).2.2.1
    · right
      push Not at hheavy
      let trip : ℕ → Finset ℕ := fun u => {u, m - u, ww u}
      have hdeg : ∀ u ∈ Bad, (Bad.filter (fun v => ¬ Disjoint (trip u) (trip v))).card ≤ 26 := by
        intro u hu
        have hsub_deg : Bad.filter (fun v => ¬ Disjoint (trip u) (trip v)) ⊆
            ({u, if ww u < m / 2 then ww u else m - ww u} : Finset ℕ) ∪
            (Bad.filter (fun v => ww v = u)) ∪
            (Bad.filter (fun v => ww v = m - u)) ∪
            (Bad.filter (fun v => ww v = ww u)) := by
          intro v hv
          have hmf := Finset.mem_filter.mp hv
          rw [Finset.not_disjoint_iff] at hmf
          rcases hmf.2 with ⟨z, hzu, hzv⟩
          have huI := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
          have hvI := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
          simp only [trip, Finset.mem_insert, Finset.mem_singleton] at hzu hzv
          rcases hzu with rfl | rfl | rfl
          · rcases hzv with rfl | h2 | h3
            · simp
            · exfalso; omega
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hmf.1, h3.symm⟩)))
          · rcases hzv with h1 | h2 | h3
            · exfalso; omega
            · have : v = u := by omega
              subst this; simp
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hmf.1, h3.symm⟩))
          · rcases hzv with h1 | h2 | h3
            · have hlt : ww u < m / 2 := by omega
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (by simp only [Finset.mem_insert, Finset.mem_singleton, hlt, ↓reduceIte]; exact Or.inr h1.symm)))
            · have hge : ¬ ww u < m / 2 := by omega
              have hv_eq : v = m - ww u := by omega
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (by simp only [Finset.mem_insert, Finset.mem_singleton, hge, ↓reduceIte]; exact Or.inr hv_eq)))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmf.1, h3.symm⟩)
        have hc2 : ({u, if ww u < m / 2 then ww u else m - ww u} : Finset ℕ).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        have h8a : (Bad.filter (fun v => ww v = u)).card ≤ 8 := by have := hheavy u; omega
        have h8b : (Bad.filter (fun v => ww v = m - u)).card ≤ 8 := by have := hheavy (m - u); omega
        have h8c : (Bad.filter (fun v => ww v = ww u)).card ≤ 8 := by have := hheavy (ww u); omega
        calc (Bad.filter (fun v => ¬ Disjoint (trip u) (trip v))).card
            ≤ (({u, if ww u < m / 2 then ww u else m - ww u} : Finset ℕ) ∪
              (Bad.filter (fun v => ww v = u)) ∪
              (Bad.filter (fun v => ww v = m - u)) ∪
              (Bad.filter (fun v => ww v = ww u))).card := Finset.card_le_card hsub_deg
          _ ≤ (({u, if ww u < m / 2 then ww u else m - ww u} : Finset ℕ) ∪
              (Bad.filter (fun v => ww v = u)) ∪
              (Bad.filter (fun v => ww v = m - u))).card +
              (Bad.filter (fun v => ww v = ww u)).card := Finset.card_union_le _ _
          _ ≤ (({u, if ww u < m / 2 then ww u else m - ww u} : Finset ℕ) ∪
              (Bad.filter (fun v => ww v = u))).card +
              (Bad.filter (fun v => ww v = m - u)).card +
              (Bad.filter (fun v => ww v = ww u)).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ ({u, if ww u < m / 2 then ww u else m - ww u} : Finset ℕ).card +
              (Bad.filter (fun v => ww v = u)).card +
              (Bad.filter (fun v => ww v = m - u)).card +
              (Bad.filter (fun v => ww v = ww u)).card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
          _ ≤ 26 := by omega
      rcases exists_five_disjoint_triples Bad trip hdeg hge105 with
        ⟨u₁, u₂, u₃, u₄, u₅, hu₁, hu₂, hu₃, hu₄, hu₅,
         d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩
      have hreq_sub_trip : ∀ u : ℕ, reqOf m U (u, bw u, sw u) ⊆ trip u := by
        intro u
        unfold reqOf
        change (if ww u ∈ U then ({u, m - u, ww u} : Finset ℕ) else {u, m - u}) ⊆ trip u
        by_cases h : ww u ∈ U
        · simp [h, trip]
        · simp only [h, ↓reduceIte, trip]
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto
      let q := ((u₁, bw u₁, sw u₁), (u₂, bw u₂, sw u₂), (u₃, bw u₃, sw u₃),
        (u₄, bw u₄, sw u₄), (u₅, bw u₅, sw u₅))
      refine ⟨q, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨hwu_in_cand u₁ hu₁,
          Finset.mem_product.mpr ⟨hwu_in_cand u₂ hu₂,
          Finset.mem_product.mpr ⟨hwu_in_cand u₃ hu₃,
          Finset.mem_product.mpr ⟨hwu_in_cand u₄ hu₄, hwu_in_cand u₅ hu₅⟩⟩⟩⟩
      · exact ⟨Disjoint.mono (hreq_sub_trip u₁) (hreq_sub_trip u₂) d12,
          Disjoint.mono (hreq_sub_trip u₁) (hreq_sub_trip u₃) d13,
          Disjoint.mono (hreq_sub_trip u₁) (hreq_sub_trip u₄) d14,
          Disjoint.mono (hreq_sub_trip u₁) (hreq_sub_trip u₅) d15,
          Disjoint.mono (hreq_sub_trip u₂) (hreq_sub_trip u₃) d23,
          Disjoint.mono (hreq_sub_trip u₂) (hreq_sub_trip u₄) d24,
          Disjoint.mono (hreq_sub_trip u₂) (hreq_sub_trip u₅) d25,
          Disjoint.mono (hreq_sub_trip u₃) (hreq_sub_trip u₄) d34,
          Disjoint.mono (hreq_sub_trip u₃) (hreq_sub_trip u₅) d35,
          Disjoint.mono (hreq_sub_trip u₄) (hreq_sub_trip u₅) d45⟩
      · dsimp [setOfII, q]
        exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
          (hreq_sub_T u₁ hu₁) (hreq_sub_T u₂ hu₂)) (hreq_sub_T u₃ hu₃)) (hreq_sub_T u₄ hu₄)) (hreq_sub_T u₅ hu₅)
  -- Bound probOf U p EventI
  have hPI : probOf U p EventI ≤ ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ / 2 := by
    have hu1 := probOf_exists_le CaseI_idx hp
      (fun q T => (setOfI q).card = 10 ∧
        (∀ x ∈ setOfI q, x ∈ U ∧ XSeq (n + 1) / 16 ≤ x) ∧ setOfI q ⊆ T)
    have htermI : ∀ q ∈ CaseI_idx,
        probOf U p (fun T => (setOfI q).card = 10 ∧
          (∀ x ∈ setOfI q, x ∈ U ∧ XSeq (n + 1) / 16 ≤ x) ∧ setOfI q ⊆ T) ≤
        (((XSeq n : ℝ) ^ 49)⁻¹) ^ 10 := by
      intro q _
      by_cases hg : (setOfI q).card = 10 ∧ ∀ x ∈ setOfI q, x ∈ U ∧ XSeq (n + 1) / 16 ≤ x
      · have hsubU : setOfI q ⊆ U := fun x hx => (hg.2 x hx).1
        have hle : probOf U p (fun T => (setOfI q).card = 10 ∧
            (∀ x ∈ setOfI q, x ∈ U ∧ XSeq (n + 1) / 16 ≤ x) ∧ setOfI q ⊆ T) ≤
            probOf U p (fun T => setOfI q ⊆ T) :=
          probOf_mono hp (fun _ _ h => h.2.2)
        rw [probOf_subset hsubU] at hle
        have hprod : ∏ x ∈ setOfI q, p x ≤ (((XSeq n : ℝ) ^ 49)⁻¹) ^ 10 := by
          calc ∏ x ∈ setOfI q, p x
              ≤ ∏ _x ∈ setOfI q, ((XSeq n : ℝ) ^ 49)⁻¹ :=
                finset_prod_le_prod_real _ (fun x hx => (hp x (hsubU hx)).1)
                  (fun x hx => pStage_hi_le (hg.2 x hx).2)
            _ = (((XSeq n : ℝ) ^ 49)⁻¹) ^ (setOfI q).card := Finset.prod_const _
            _ = (((XSeq n : ℝ) ^ 49)⁻¹) ^ 10 := by rw [hg.1]
        exact le_trans hle hprod
      · have hz := probOf_eq_zero_of_false (U := U) (p := p)
          (P := fun T => (setOfI q).card = 10 ∧
            (∀ x ∈ setOfI q, x ∈ U ∧ XSeq (n + 1) / 16 ≤ x) ∧ setOfI q ⊆ T)
          (fun _ _ h => hg ⟨h.1, h.2.1⟩)
        rw [hz]; positivity
    have hcardI : (CaseI_idx.card : ℝ) ≤ 2 * (((XSeq n) ^ 110 : ℕ) : ℝ) := by
      have hc : CaseI_idx.card ≤ 2 * XSeq (n + 1) * B_cur.card ^ 5 := by
        simp only [CaseI_idx, Finset.card_product, Nat.card_Ico]
        have hbool : ({true, false} : Finset Bool).card = 2 := by decide
        rw [hbool]
        have h1 : XSeq (n + 1) - 1 ≤ XSeq (n + 1) := Nat.sub_le _ _
        have h2 := Nat.mul_le_mul_right (2 * (B_cur.card * (B_cur.card * (B_cur.card * (B_cur.card * B_cur.card))))) h1
        have h3 : XSeq (n + 1) * (2 * (B_cur.card * (B_cur.card * (B_cur.card * (B_cur.card * B_cur.card))))) =
            2 * XSeq (n + 1) * B_cur.card ^ 5 := by ring
        omega
      have hc2 : 2 * XSeq (n + 1) * B_cur.card ^ 5 ≤ 2 * (XSeq n) ^ 110 := by
        have hb5 : B_cur.card ^ 5 ≤ (XSeq n) ^ 10 := by
          calc B_cur.card ^ 5 ≤ ((XSeq n) ^ 2) ^ 5 := Nat.pow_le_pow_left hB_card 5
            _ = (XSeq n) ^ 10 := by rw [← pow_mul]
        rw [XSeq_succ]
        calc 2 * (XSeq n) ^ 100 * B_cur.card ^ 5
            ≤ 2 * (XSeq n) ^ 100 * (XSeq n) ^ 10 := Nat.mul_le_mul_left _ hb5
          _ = 2 * ((XSeq n) ^ 100 * (XSeq n) ^ 10) := by ring
          _ = 2 * (XSeq n) ^ 110 := by rw [← pow_add]
      have hcast : (CaseI_idx.card : ℝ) ≤ ((2 * (XSeq n) ^ 110 : ℕ) : ℝ) := by
        exact_mod_cast le_trans hc hc2
      rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    calc probOf U p EventI
        ≤ ∑ q ∈ CaseI_idx, (((XSeq n : ℝ) ^ 49)⁻¹) ^ 10 :=
          le_trans hu1 (Finset.sum_le_sum htermI)
      _ = (CaseI_idx.card : ℝ) * (((XSeq n : ℝ) ^ 49)⁻¹) ^ 10 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (((XSeq n) ^ 110 : ℕ) : ℝ)) * ((((XSeq n) ^ 490 : ℕ) : ℝ))⁻¹ := by
          have hpow490 : (((XSeq n : ℝ) ^ 49)⁻¹) ^ 10 = ((((XSeq n) ^ 490 : ℕ) : ℝ))⁻¹ := by
            rw [inv_pow, ← pow_mul, show 49 * 10 = 490 by decide, ← Nat.cast_pow]
          rw [hpow490]
          exact mul_le_mul_of_nonneg_right hcardI (inv_nonneg.mpr (XSeq_nat_pow_nonneg n 490))
      _ ≤ ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ / 2 := by
          have hp490 := XSeq_nat_pow_pos n 490
          have hp101 : (0 : ℝ) < (((XSeq n) ^ 101 : ℕ) : ℝ) * 2 := mul_pos (XSeq_nat_pow_pos n 101) (by norm_num)
          rw [← one_div, mul_one_div, ← one_div, div_div, div_le_div_iff₀ hp490 hp101, one_mul]
          have hnat : 4 * (XSeq n) ^ 211 ≤ (XSeq n) ^ 490 := by
            have h4 : 4 ≤ (XSeq n) ^ 279 := by
              calc 4 ≤ XSeq n := by have := XSeq_ge_10000 n; omega
                _ = (XSeq n) ^ 1 := (pow_one _).symm
                _ ≤ (XSeq n) ^ 279 := XSeq_pow_le_succ (by decide)
            have := Nat.mul_le_mul_right ((XSeq n) ^ 211) h4
            rw [← pow_add, show 279 + 211 = 490 by decide] at this
            exact this
          have hnat_eq : 2 * (XSeq n) ^ 110 * ((XSeq n) ^ 101 * 2) = 4 * (XSeq n) ^ 211 := by
            calc 2 * (XSeq n) ^ 110 * ((XSeq n) ^ 101 * 2)
                = 4 * ((XSeq n) ^ 110 * (XSeq n) ^ 101) := by ring
              _ = 4 * (XSeq n) ^ 211 := by rw [← pow_add]
          have hcast : ((2 * (XSeq n) ^ 110 * ((XSeq n) ^ 101 * 2) : ℕ) : ℝ) ≤
              (((XSeq n) ^ 490 : ℕ) : ℝ) := by exact_mod_cast (hnat_eq ▸ hnat)
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  -- Bound probOf U p EventII
  have hPII : probOf U p EventII ≤ ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ / 2 := by
    have hu2 := probOf_exists_le (CaseII_idx.filter goodII) hp (fun q T => setOfII q ⊆ T)
    have hreq_subU : ∀ t ∈ Cand, reqOf m U t ⊆ U := by
      intro t ht
      have hmf := (Finset.mem_filter.mp ht).2
      unfold reqOf
      by_cases hwU : wOf m t ∈ U
      · simp only [hwU, ↓reduceIte]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exact hmf.1; exact hmf.2.1; exact hwU
      · simp only [hwU, ↓reduceIte]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hmf.1; exact hmf.2.1
    have htermII : ∀ q ∈ CaseII_idx.filter goodII,
        probOf U p (fun T => setOfII q ⊆ T) =
          (∏ x ∈ reqOf m U q.1, p x) * (∏ x ∈ reqOf m U q.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.1, p x) * (∏ x ∈ reqOf m U q.2.2.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.2.2, p x) := by
      intro q hq
      have hmf := Finset.mem_filter.mp hq
      have hmem := hmf.1; have hg := hmf.2
      simp only [CaseII_idx, Finset.mem_product] at hmem
      have hsub : setOfII q ⊆ U :=
        Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
          (hreq_subU _ hmem.1) (hreq_subU _ hmem.2.1)) (hreq_subU _ hmem.2.2.1))
          (hreq_subU _ hmem.2.2.2.1)) (hreq_subU _ hmem.2.2.2.2)
      rw [probOf_subset hsub]
      dsimp [setOfII]
      have hd12 : Disjoint (reqOf m U q.1) (reqOf m U q.2.1) := hg.1
      have hd123 : Disjoint (reqOf m U q.1 ∪ reqOf m U q.2.1) (reqOf m U q.2.2.1) :=
        Finset.disjoint_union_left.mpr ⟨hg.2.1, hg.2.2.2.2.1⟩
      have hd1234 : Disjoint (reqOf m U q.1 ∪ reqOf m U q.2.1 ∪ reqOf m U q.2.2.1) (reqOf m U q.2.2.2.1) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hg.2.2.1, hg.2.2.2.2.2.1⟩,
          hg.2.2.2.2.2.2.2.1⟩
      have hd12345 : Disjoint (reqOf m U q.1 ∪ reqOf m U q.2.1 ∪ reqOf m U q.2.2.1 ∪ reqOf m U q.2.2.2.1)
          (reqOf m U q.2.2.2.2) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hg.2.2.2.1, hg.2.2.2.2.2.2.1⟩, hg.2.2.2.2.2.2.2.2.1⟩, hg.2.2.2.2.2.2.2.2.2⟩
      rw [Finset.prod_union hd12345, Finset.prod_union hd1234, Finset.prod_union hd123,
        Finset.prod_union hd12]
    let S1 := ∑ t ∈ Cand, ∏ x ∈ reqOf m U t, p x
    have hS1_nonneg : 0 ≤ S1 :=
      Finset.sum_nonneg (fun t ht => Finset.prod_nonneg (fun x hx => (hp x (hreq_subU t ht hx)).1))
    have hS1_le : S1 ≤ 6 * ((XSeq n : ℝ) ^ 45)⁻¹ := by
      let phi : ℕ × ℕ × Bool → ℕ × Bool × ℕ := fun t => (t.2.1, t.2.2, wOf m t)
      have hphi_inj : Set.InjOn phi (Cand : Set (ℕ × ℕ × Bool)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have hm₁ := Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)
        have hm₂ := Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)
        have huI₁ := Finset.mem_Ico.mp (Finset.mem_product.mp hm₁.1).1
        have huI₂ := Finset.mem_Ico.mp (Finset.mem_product.mp hm₂.1).1
        have hb : t₁.2.1 = t₂.2.1 := congr_arg (fun z : ℕ × Bool × ℕ => z.1) heq
        have hs : t₁.2.2 = t₂.2.2 := congr_arg (fun z : ℕ × Bool × ℕ => z.2.1) heq
        have hw : wOf m t₁ = wOf m t₂ := congr_arg (fun z : ℕ × Bool × ℕ => z.2.2) heq
        have hlt₁ := hm₁.2.2.2.2.1
        have hlt₂ := hm₂.2.2.2.2.1
        have hu : t₁.1 = t₂.1 := by
          unfold wOf at hw
          rw [hb, hs] at hw
          cases hss : t₂.2.2 with
          | true =>
            simp only [hss, ↓reduceIte] at hw hlt₂
            simp only [hs, hss, ↓reduceIte] at hlt₁
            omega
          | false =>
            simp only [hss, Bool.false_eq_true, ↓reduceIte] at hw hlt₂
            simp only [hs, hss, Bool.false_eq_true, ↓reduceIte] at hlt₁
            omega
        exact Prod.ext hu (Prod.ext hb hs)
      let Target := B_cur ×ˢ (({true, false} : Finset Bool) ×ˢ (A_prev ∪ U))
      let wt : ℕ × Bool × ℕ → ℝ := fun z =>
        (((XSeq n : ℝ) ^ 49)⁻¹) ^ 2 * (if z.2.2 ∈ U then p z.2.2 else 1)
      have hS1_img : S1 ≤ ∑ z ∈ Cand.image phi, wt z := by
        rw [Finset.sum_image hphi_inj]
        refine Finset.sum_le_sum (fun t ht => ?_)
        have hmf := Finset.mem_filter.mp ht
        have huI := Finset.mem_Ico.mp (Finset.mem_product.mp hmf.1).1
        have hbB := (Finset.mem_product.mp (Finset.mem_product.mp hmf.1).2).1
        have hu_lt : t.1 < m - t.1 := by omega
        have hpu := pStage_hi_le (by omega : XSeq (n + 1) / 16 ≤ t.1)
        have hpv := pStage_hi_le (by omega : XSeq (n + 1) / 16 ≤ m - t.1)
        have hpv0 : 0 ≤ p (m - t.1) := (hp (m - t.1) hmf.2.2.1).1
        unfold reqOf
        dsimp [phi, wt]
        by_cases hwU : wOf m t ∈ U
        · simp only [hwU, ↓reduceIte]
          have hne_u : wOf m t ≠ t.1 := by
            intro heq
            cases hss : t.2.2 with
            | true =>
              have hx : t.2.1 - t.1 = t.1 := by simpa [wOf, hss] using heq
              have hhalf : t.1 = t.2.1 / 2 := by omega
              have hF := hBhalf t.2.1 hbB
              rw [← hhalf] at hF
              exact (Finset.mem_sdiff.mp hmf.2.1).2 hF
            | false =>
              have hx : t.2.1 - (m - t.1) = t.1 := by simpa [wOf, hss] using heq
              have hlt : m - t.1 < t.2.1 := by simpa [hss] using hmf.2.2.2.2.1
              have hbm : t.2.1 = m := by omega
              exact hmB (hbm ▸ hbB)
          have hne_v : wOf m t ≠ m - t.1 := by
            intro heq
            cases hss : t.2.2 with
            | true =>
              have hx : t.2.1 - t.1 = m - t.1 := by simpa [wOf, hss] using heq
              have hlt : t.1 < t.2.1 := by simpa [hss] using hmf.2.2.2.2.1
              have hbm : t.2.1 = m := by omega
              exact hmB (hbm ▸ hbB)
            | false =>
              have hx : t.2.1 - (m - t.1) = m - t.1 := by simpa [wOf, hss] using heq
              have hhalf : m - t.1 = t.2.1 / 2 := by omega
              have hF := hBhalf t.2.1 hbB
              rw [← hhalf] at hF
              exact (Finset.mem_sdiff.mp hmf.2.2.1).2 hF
          have hprod3 : ∏ x ∈ ({t.1, m - t.1, wOf m t} : Finset ℕ), p x =
              p t.1 * p (m - t.1) * p (wOf m t) := by
            rw [Finset.prod_insert (by simp [ne_of_lt hu_lt, Ne.symm hne_u]),
              Finset.prod_pair (Ne.symm hne_v)]
            ring
          rw [hprod3]
          have hpw0 : 0 ≤ p (wOf m t) := (hp (wOf m t) hwU).1
          have hmul : p t.1 * p (m - t.1) ≤ (((XSeq n : ℝ) ^ 49)⁻¹) ^ 2 := by
            rw [sq]; exact mul_le_mul hpu hpv hpv0 (by positivity)
          exact mul_le_mul_of_nonneg_right hmul hpw0
        · simp only [hwU, ↓reduceIte]
          rw [Finset.prod_pair (ne_of_lt hu_lt), mul_one, sq]
          exact mul_le_mul hpu hpv hpv0 (by positivity)
      have hsubT : Cand.image phi ⊆ Target := by
        intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨t, ht, rfl⟩
        have hmf := Finset.mem_filter.mp ht
        have hmp := Finset.mem_product.mp hmf.1
        have hmp2 := Finset.mem_product.mp hmp.2
        exact Finset.mem_product.mpr ⟨hmp2.1, Finset.mem_product.mpr ⟨hmp2.2, hmf.2.2.2.2.2⟩⟩
      have hwt_sum : ∑ z ∈ Target, wt z ≤ 6 * ((XSeq n : ℝ) ^ 45)⁻¹ := by
        dsimp [Target, wt]
        simp_rw [Finset.sum_product]
        have hbool : ({true, false} : Finset Bool).card = 2 := by decide
        have hinner : ∑ w ∈ A_prev ∪ U, (((XSeq n : ℝ) ^ 49)⁻¹) ^ 2 * (if w ∈ U then p w else 1) ≤
            3 * ((XSeq n : ℝ) ^ 47)⁻¹ := by
          rw [← Finset.mul_sum]
          have hdisj_AU : Disjoint A_prev U := by
            rw [Finset.disjoint_left]
            intro x hxA hxU
            have h1 := Finset.mem_Ico.mp (hAp_sub hxA)
            have h2 := Finset.mem_Ico.mp (hU_sub hxU)
            omega
          rw [Finset.sum_union hdisj_AU]
          have hA_sum : ∑ w ∈ A_prev, (if w ∈ U then p w else 1) ≤ (XSeq n : ℝ) := by
            have h1 : ∀ w ∈ A_prev, (if w ∈ U then p w else (1 : ℝ)) = 1 := fun w hw => by
              simp [Finset.disjoint_left.mp hdisj_AU hw]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hc : A_prev.card ≤ XSeq n := by
              calc A_prev.card ≤ (Finset.Ico 1 (XSeq n)).card := Finset.card_le_card hAp_sub
                _ = XSeq n - 1 := Nat.card_Ico 1 (XSeq n)
                _ ≤ XSeq n := Nat.sub_le _ _
            exact_mod_cast hc
          have hU_sum : ∑ w ∈ U, (if w ∈ U then p w else 1) ≤ 2 * (XSeq n : ℝ) ^ 51 := by
            have h1 : ∀ w ∈ U, (if w ∈ U then p w else (1 : ℝ)) = p w := fun w hw => by simp [hw]
            rw [Finset.sum_congr rfl h1]
            exact sum_pStage_le n U hU_sub
          have htot : (∑ w ∈ A_prev, (if w ∈ U then p w else 1)) +
              (∑ w ∈ U, (if w ∈ U then p w else 1)) ≤ 3 * (XSeq n : ℝ) ^ 51 := by
            have hle51 : (XSeq n : ℝ) ≤ (XSeq n : ℝ) ^ 51 := by
              calc (XSeq n : ℝ) = (XSeq n : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (XSeq n : ℝ) ^ 51 := pow_le_pow_right₀ (by linarith) (by decide)
            linarith
          calc (((XSeq n : ℝ) ^ 49)⁻¹) ^ 2 *
                ((∑ w ∈ A_prev, if w ∈ U then p w else 1) + ∑ w ∈ U, if w ∈ U then p w else 1)
              ≤ (((XSeq n : ℝ) ^ 49)⁻¹) ^ 2 * (3 * (XSeq n : ℝ) ^ 51) :=
                mul_le_mul_of_nonneg_left htot (by positivity)
            _ = 3 * ((XSeq n : ℝ) ^ 47)⁻¹ := by
                have h98 : ((XSeq n : ℝ) ^ 49) ^ 2 = (XSeq n : ℝ) ^ 98 := by rw [← pow_mul]
                have hadd : (XSeq n : ℝ) ^ 98 = (XSeq n : ℝ) ^ 51 * (XSeq n : ℝ) ^ 47 := by rw [← pow_add]
                rw [inv_pow, h98, hadd]
                have h51 : (XSeq n : ℝ) ^ 51 ≠ 0 := by positivity
                have h47 : (XSeq n : ℝ) ^ 47 ≠ 0 := by positivity
                field_simp
        have hconst_b : ∀ _b ∈ B_cur, ∑ _s ∈ ({true, false} : Finset Bool),
            ∑ w ∈ A_prev ∪ U, (((XSeq n : ℝ) ^ 49)⁻¹) ^ 2 * (if w ∈ U then p w else 1) ≤
            6 * ((XSeq n : ℝ) ^ 47)⁻¹ := by
          intro _ _
          rw [Finset.sum_const, hbool, nsmul_eq_mul]
          push_cast; linarith
        calc ∑ _b ∈ B_cur, ∑ _s ∈ ({true, false} : Finset Bool),
              ∑ w ∈ A_prev ∪ U, (((XSeq n : ℝ) ^ 49)⁻¹) ^ 2 * (if w ∈ U then p w else 1)
            ≤ ∑ _b ∈ B_cur, (6 * ((XSeq n : ℝ) ^ 47)⁻¹) := Finset.sum_le_sum hconst_b
          _ = (B_cur.card : ℝ) * (6 * ((XSeq n : ℝ) ^ 47)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((XSeq n : ℝ) ^ 2) * (6 * ((XSeq n : ℝ) ^ 47)⁻¹) := by
              have hBc : (B_cur.card : ℝ) ≤ (XSeq n : ℝ) ^ 2 := by exact_mod_cast hB_card
              exact mul_le_mul_of_nonneg_right hBc (by positivity)
          _ = 6 * ((XSeq n : ℝ) ^ 45)⁻¹ := by
              have hadd : (XSeq n : ℝ) ^ 47 = (XSeq n : ℝ) ^ 2 * (XSeq n : ℝ) ^ 45 := by rw [← pow_add]
              rw [hadd]
              have h2 : (XSeq n : ℝ) ^ 2 ≠ 0 := by positivity
              have h45 : (XSeq n : ℝ) ^ 45 ≠ 0 := by positivity
              field_simp
      exact le_trans (le_trans hS1_img (Finset.sum_le_sum_of_subset_of_nonneg hsubT
        (fun z _ _ => by dsimp [wt]; split_ifs with hzU; exact mul_nonneg (by positivity) (hp z.2.2 hzU).1; positivity))) hwt_sum
    have hsum_pow5 : ∑ q ∈ CaseII_idx.filter goodII,
        (∏ x ∈ reqOf m U q.1, p x) * (∏ x ∈ reqOf m U q.2.1, p x) *
        (∏ x ∈ reqOf m U q.2.2.1, p x) * (∏ x ∈ reqOf m U q.2.2.2.1, p x) *
        (∏ x ∈ reqOf m U q.2.2.2.2, p x) ≤ S1 ^ 5 := by
      have h1 : ∑ q ∈ CaseII_idx.filter goodII,
          (∏ x ∈ reqOf m U q.1, p x) * (∏ x ∈ reqOf m U q.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.1, p x) * (∏ x ∈ reqOf m U q.2.2.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.2.2, p x) ≤
        ∑ q ∈ CaseII_idx,
          (∏ x ∈ reqOf m U q.1, p x) * (∏ x ∈ reqOf m U q.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.1, p x) * (∏ x ∈ reqOf m U q.2.2.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.2.2, p x) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q hq _ => ?_)
        simp only [CaseII_idx, Finset.mem_product] at hq
        have h0 : ∀ t ∈ Cand, 0 ≤ ∏ x ∈ reqOf m U t, p x :=
          fun t ht => Finset.prod_nonneg (fun x hx => (hp x (hreq_subU t ht hx)).1)
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (h0 _ hq.1) (h0 _ hq.2.1)) (h0 _ hq.2.2.1)) (h0 _ hq.2.2.2.1)) (h0 _ hq.2.2.2.2)
      have h2 : ∑ q ∈ CaseII_idx,
          (∏ x ∈ reqOf m U q.1, p x) * (∏ x ∈ reqOf m U q.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.1, p x) * (∏ x ∈ reqOf m U q.2.2.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.2.2, p x) = S1 ^ 5 := by
        dsimp [CaseII_idx, S1]
        simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    calc probOf U p EventII
        ≤ ∑ q ∈ CaseII_idx.filter goodII, probOf U p (fun T => setOfII q ⊆ T) := hu2
      _ = ∑ q ∈ CaseII_idx.filter goodII,
          (∏ x ∈ reqOf m U q.1, p x) * (∏ x ∈ reqOf m U q.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.1, p x) * (∏ x ∈ reqOf m U q.2.2.2.1, p x) *
          (∏ x ∈ reqOf m U q.2.2.2.2, p x) := Finset.sum_congr rfl htermII
      _ ≤ S1 ^ 5 := hsum_pow5
      _ ≤ (6 * ((XSeq n : ℝ) ^ 45)⁻¹) ^ 5 := pow_le_pow_left₀ hS1_nonneg hS1_le 5
      _ ≤ ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ / 2 := by
          have hpow225 : (6 * ((XSeq n : ℝ) ^ 45)⁻¹) ^ 5 =
              (6 : ℝ) ^ 5 * ((((XSeq n) ^ 225 : ℕ) : ℝ))⁻¹ := by
            rw [mul_pow, inv_pow, ← pow_mul, show 45 * 5 = 225 by decide, ← Nat.cast_pow]
          rw [hpow225]
          have hp225 := XSeq_nat_pow_pos n 225
          have hp101 : (0 : ℝ) < (((XSeq n) ^ 101 : ℕ) : ℝ) * 2 := mul_pos (XSeq_nat_pow_pos n 101) (by norm_num)
          rw [← one_div, mul_one_div, ← one_div, div_div, div_le_div_iff₀ hp225 hp101, one_mul]
          have hnat : 15552 * (XSeq n) ^ 101 ≤ (XSeq n) ^ 225 := by
            have h1 : 15552 ≤ (XSeq n) ^ 2 := by
              have hge := XSeq_ge_10000 n
              calc 15552 ≤ 10000 * 10000 := by decide
                _ ≤ XSeq n * XSeq n := Nat.mul_le_mul hge hge
                _ = (XSeq n) ^ 2 := by ring
            have h2 : 15552 ≤ (XSeq n) ^ 124 := le_trans h1 (XSeq_pow_le_succ (by decide))
            have h3 := Nat.mul_le_mul_right ((XSeq n) ^ 101) h2
            rw [← pow_add, show 124 + 101 = 225 by decide] at h3
            exact h3
          have hcast : ((15552 * (XSeq n) ^ 101 : ℕ) : ℝ) ≤ (((XSeq n) ^ 225 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
          linarith [show (6 : ℝ) ^ 5 * ((((XSeq n) ^ 101 : ℕ) : ℝ) * 2) =
            15552 * (((XSeq n) ^ 101 : ℕ) : ℝ) by ring]
  calc probOf U p (fun T => 105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
        (fun u => u ∈ T ∧ m - u ∈ T ∧
          (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card)
      ≤ probOf U p (fun T => EventI T ∨ EventII T) := probOf_mono hp himp
    _ ≤ probOf U p EventI + probOf U p EventII := probOf_or_le hp EventI EventII
    _ ≤ ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ := by linarith

-- Helper 3: Union over m for Event 3
lemma prob_event3 (n : ℕ) (A_prev B_cur F_cur : Finset ℕ)
    (hAp_sub : A_prev ⊆ Finset.Ico 1 (XSeq n))
    (hB_card : B_cur.card ≤ (XSeq n) ^ 2)
    (hBhalf : ∀ b ∈ B_cur, b / 2 ∈ F_cur) :
    probOf (Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur) (pStage n)
      (fun T => ∃ m ∈ Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur,
        105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
          (fun u => u ∈ T ∧ m - u ∈ T ∧
            (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card) ≤
      1 / 10 := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  have hXpos : (0 : ℝ) < (XSeq n : ℝ) := by have := XSeq_pos n; positivity
  have hXge : (10000 : ℝ) ≤ (XSeq n : ℝ) := by exact_mod_cast XSeq_ge_10000 n
  have hstep3 := probOf_exists_le (Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur) hp
    (fun m T => 105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
      (fun u => u ∈ T ∧ m - u ∈ T ∧
        (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card)
  calc probOf U p (fun T => ∃ m ∈ Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur,
          105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
            (fun u => u ∈ T ∧ m - u ∈ T ∧
              (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card)
      ≤ ∑ m ∈ Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur,
          probOf U p (fun T => 105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
            (fun u => u ∈ T ∧ m - u ∈ T ∧
              (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card) := hstep3
    _ ≤ ∑ _m ∈ Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur,
          ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun m hm => prob_event3_single n m A_prev B_cur F_cur hAp_sub hB_card hBhalf hm)
    _ = (((Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur).card) : ℝ) *
          ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (((XSeq n) ^ 100 : ℕ) : ℝ)) * ((((XSeq n) ^ 101 : ℕ) : ℝ))⁻¹ := by
        have hc : (((Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur).card) : ℝ) ≤
            2 * (((XSeq n) ^ 100 : ℕ) : ℝ) := by
          have h1 := Finset.card_le_card (Finset.sdiff_subset
            (s := Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2))) (t := B_cur))
          rw [Nat.card_Ico] at h1
          have hd2 := XSeq_div2 (n + 1)
          have h2 : (Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur).card ≤
              2 * (XSeq n) ^ 100 := by rw [← XSeq_succ]; omega
          have hcast : (((Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur).card) : ℝ) ≤
              ((2 * (XSeq n) ^ 100 : ℕ) : ℝ) := by exact_mod_cast h2
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
        exact mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (XSeq_nat_pow_nonneg n 101))
    _ ≤ 1 / 10 := by
        rw [← one_div, mul_one_div, div_le_div_iff₀ (XSeq_nat_pow_pos n 101) (by norm_num), one_mul]
        have hnat : 20 * (XSeq n) ^ 100 ≤ (XSeq n) ^ 101 := by
          calc 20 * (XSeq n) ^ 100 ≤ XSeq n * (XSeq n) ^ 100 :=
                Nat.mul_le_mul_right _ (by have := XSeq_ge_10000 n; omega)
            _ = (XSeq n) ^ 101 := (pow_succ' (XSeq n) 100).symm
        have hcast : ((20 * (XSeq n) ^ 100 : ℕ) : ℝ) ≤ (((XSeq n) ^ 101 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
        linarith

-- Helper 4: Density Chernoff bound
lemma prob_event4 (n : ℕ) (F_cur : Finset ℕ) (hF_card : F_cur.card ≤ (XSeq n) ^ 5) :
    probOf (Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur) (pStage n)
      (fun T => (T ∩ (Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2) \ F_cur)).card ≤
        2 * (Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) + 1) + (XSeq n) ^ 10) ≤
      1 / 10 := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  let Vdens := Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2) \ F_cur
  let kDens := 2 * (Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) + 1) + (XSeq n) ^ 10
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  have hXpos : (0 : ℝ) < (XSeq n : ℝ) := by have := XSeq_pos n; positivity
  have hXge : (10000 : ℝ) ≤ (XSeq n : ℝ) := by exact_mod_cast XSeq_ge_10000 n
  have hX1pos : (0 : ℝ) < (XSeq (n + 1) : ℝ) := by have := XSeq_pos (n + 1); positivity
  let B4 : Finset (Finset ℕ) := Vdens.image (fun x => ({x} : Finset ℕ))
  have hVsub : Vdens ⊆ U := by
    intro x hx
    have h1 := Finset.mem_sdiff.mp hx
    have h2 := Finset.mem_Icc.mp h1.1
    have hd4 := XSeq_div4 (n + 1)
    have hd2 := XSeq_div2 (n + 1)
    have hlt : 4 * XSeq n ≤ XSeq (n + 1) := by
      rw [XSeq_succ]
      have : 4 ≤ (XSeq n) ^ 99 := by
        calc 4 ≤ XSeq n := by have := XSeq_ge_10000 n; omega
          _ = (XSeq n) ^ 1 := (pow_one _).symm
          _ ≤ (XSeq n) ^ 99 := XSeq_pow_le_succ (by decide)
      calc 4 * XSeq n ≤ (XSeq n) ^ 99 * XSeq n := Nat.mul_le_mul_right _ this
        _ = (XSeq n) ^ 100 := by rw [← pow_succ]
    have hpos1 := XSeq_pos (n + 1)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h1.2⟩
  have hinj4 : Set.InjOn (fun x => ({x} : Finset ℕ)) (Vdens : Set ℕ) :=
    fun _ _ _ _ h => Finset.singleton_injective h
  have hBU4 : ∀ S ∈ B4, S ⊆ U := by
    intro S hS; rw [Finset.mem_image] at hS; rcases hS with ⟨x, hx, rfl⟩
    exact Finset.singleton_subset_iff.mpr (hVsub hx)
  have hdisj4 : (B4 : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hS₁ hS₂
    rcases hS₁ with ⟨x₁, _, rfl⟩; rcases hS₂ with ⟨x₂, _, rfl⟩
    dsimp [Function.onFun, id_eq]
    rw [Finset.disjoint_singleton]
    intro h; exact hne (by rw [h])
  have hmono4 : probOf U p (fun T => (T ∩ Vdens).card ≤ kDens) ≤
      probOf U p (fun T => (B4.filter (fun S => S ⊆ T)).card ≤ kDens) := by
    refine probOf_mono hp (fun T _ hle => ?_)
    have hcard_eq : (B4.filter (fun S => S ⊆ T)).card = (T ∩ Vdens).card := by
      have hfeq : B4.filter (fun S => S ⊆ T) = (T ∩ Vdens).image (fun x => ({x} : Finset ℕ)) := by
        ext S; simp only [B4, Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hsub⟩; exact ⟨x, ⟨Finset.singleton_subset_iff.mp hsub, hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxT, hxV⟩, rfl⟩; exact ⟨⟨x, hxV, rfl⟩, Finset.singleton_subset_iff.mpr hxT⟩
      rw [hfeq, Finset.card_image_of_injOn (hinj4.mono (Finset.coe_subset.mpr Finset.inter_subset_right))]
    omega
  have hch4 := probOf_chernoff_blocks hp B4 hBU4 hdisj4 kDens
  have hVcard : XSeq (n + 1) / 8 ≤ Vdens.card := by
    have h1 : (Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2)).card ≤
        Vdens.card + F_cur.card := by
      have hsd := Finset.card_sdiff_add_card_inter (Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2)) F_cur
      have hle := Finset.card_le_card (Finset.inter_subset_right
        (s₁ := Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2)) (s₂ := F_cur))
      dsimp [Vdens]
      omega
    rw [Nat.card_Icc] at h1
    have hd8 := XSeq_div8 (n + 1)
    have hd4 := XSeq_div4 (n + 1)
    have hd2 := XSeq_div2 (n + 1)
    have hFsmall : 8 * (XSeq n) ^ 5 ≤ XSeq (n + 1) := by
      rw [XSeq_succ]
      have : 8 ≤ (XSeq n) ^ 95 := by
        calc 8 ≤ XSeq n := by have := XSeq_ge_10000 n; omega
          _ = (XSeq n) ^ 1 := (pow_one _).symm
          _ ≤ (XSeq n) ^ 95 := XSeq_pow_le_succ (by decide)
      calc 8 * (XSeq n) ^ 5 ≤ (XSeq n) ^ 95 * (XSeq n) ^ 5 := Nat.mul_le_mul_right _ this
        _ = (XSeq n) ^ 100 := by rw [← pow_add]
    omega
  have hmu4 : 12 * Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) ≤
      ∑ S ∈ B4, ∏ x ∈ S, p x := by
    rw [Finset.sum_image hinj4]
    have hterm : ∀ x ∈ Vdens,
        100 * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ)) ≤
        ∏ y ∈ ({x} : Finset ℕ), p y := by
      intro x hx
      rw [Finset.prod_singleton]
      unfold p pStage
      have hxle : x ≤ XSeq (n + 1) := by
        have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
        have hd2 := XSeq_div2 (n + 1); omega
      have hxpos : (0 : ℝ) < (x : ℝ) := by
        have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
        have hd4 := XSeq_div4 (n + 1); have := XSeq_ge_10000 (n + 1)
        have : 0 < x := by omega
        positivity
      have h1 : (10000 * (eSeq (n + 1) : ℝ)) / (XSeq (n + 1) : ℝ) ≤
          (10000 * (eSeq (n + 1) : ℝ)) / (x : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hxpos (by exact_mod_cast hxle)
      have h2 := Real.sqrt_le_sqrt h1
      rw [show (10000 * (eSeq (n + 1) : ℝ)) / (XSeq (n + 1) : ℝ) =
          (100 : ℝ) ^ 2 * ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h2
      exact h2
    have hVreal : (XSeq (n + 1) : ℝ) / 8 ≤ (Vdens.card : ℝ) := by
      have hd8 := XSeq_div8 (n + 1)
      have : XSeq (n + 1) ≤ 8 * Vdens.card := by omega
      have hcast : (XSeq (n + 1) : ℝ) ≤ 8 * (Vdens.card : ℝ) := by exact_mod_cast this
      linarith
    have hsqeq : (XSeq (n + 1) : ℝ) * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ)) =
        Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) := by
      calc (XSeq (n + 1) : ℝ) * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ))
          = Real.sqrt ((XSeq (n + 1) : ℝ) ^ 2) *
            Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ)) := by
              rw [Real.sqrt_sq (le_of_lt hX1pos)]
        _ = Real.sqrt ((XSeq (n + 1) : ℝ) ^ 2 * ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) := by
            congr 1; have hne : (XSeq (n + 1) : ℝ) ≠ 0 := ne_of_gt hX1pos; field_simp
    calc 12 * Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ))
        ≤ ((XSeq (n + 1) : ℝ) / 8) * (100 * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ))) := by
          have : ((XSeq (n + 1) : ℝ) / 8) * (100 * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ))) =
              (100 / 8 : ℝ) * ((XSeq (n + 1) : ℝ) * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ))) := by ring
          rw [this, hsqeq]
          have := Real.sqrt_nonneg ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ))
          linarith
      _ ≤ (Vdens.card : ℝ) * (100 * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_right hVreal (by positivity)
      _ = ∑ _x ∈ Vdens, (100 * Real.sqrt ((eSeq (n + 1) : ℝ) / (XSeq (n + 1) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Vdens, ∏ y ∈ ({x} : Finset ℕ), p y := Finset.sum_le_sum hterm
  have hk_le : (kDens : ℝ) + (10 : ℝ) ≤ (∑ S ∈ B4, ∏ x ∈ S, p x) / 2 := by
    have hsq_nat : (Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) : ℝ) ≤
        Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hnat := Nat.sqrt_le (XSeq (n + 1) * eSeq (n + 1))
      have hcast : ((Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) * Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) : ℕ) : ℝ) ≤
          ((XSeq (n + 1) * eSeq (n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    have h10_le : ((XSeq n : ℝ) ^ 10) + 12 ≤ Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have ha : (XSeq n : ℝ) ^ 10 + 12 ≤ (XSeq n : ℝ) ^ 11 := by
        rw [pow_succ]
        have : (1 : ℝ) ≤ (XSeq n : ℝ) ^ 10 := one_le_pow₀ (by linarith)
        nlinarith
      have hb : ((XSeq n : ℝ) ^ 10 + 12) ^ 2 ≤ (XSeq n : ℝ) ^ 22 := by
        calc ((XSeq n : ℝ) ^ 10 + 12) ^ 2 ≤ ((XSeq n : ℝ) ^ 11) ^ 2 :=
              pow_le_pow_left₀ (by positivity) ha 2
          _ = (XSeq n : ℝ) ^ 22 := by rw [← pow_mul]
      have hc : (XSeq n : ℝ) ^ 22 ≤ (XSeq (n + 1) : ℝ) := by
        rw [XSeq_succ]; push_cast
        exact pow_le_pow_right₀ (by linarith) (by decide)
      have he1 : (1 : ℝ) ≤ (eSeq (n + 1) : ℝ) := by exact_mod_cast le_trans (by decide) (eSeq_ge (n + 1))
      have hle_mul : (XSeq (n + 1) : ℝ) ≤ (XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ) := by
        have := mul_le_mul_of_nonneg_left he1 (le_of_lt hX1pos)
        linarith
      linarith
    dsimp [kDens]
    push_cast
    linarith
  calc probOf U p (fun T => (T ∩ Vdens).card ≤ kDens)
      ≤ (2 : ℝ) ^ kDens * Real.exp (-(∑ S ∈ B4, ∏ x ∈ S, p x) / 2) := le_trans hmono4 hch4
    _ ≤ ((2 : ℝ) ^ 10)⁻¹ := two_pow_mul_exp_neg_le hk_le
    _ ≤ 1 / 10 := by norm_num

-- Helper 5: Markov bound on |badSet|
lemma prob_event5 (n : ℕ) (A_prev B_cur F_cur : Finset ℕ)
    (hAp_sub : A_prev ⊆ Finset.Ico 1 (XSeq n))
    (hB_sub : B_cur ⊆ Finset.Ico (5 * (XSeq (n + 1) / 8)) (7 * (XSeq (n + 1) / 8)))
    (hB_card : B_cur.card ≤ (XSeq n) ^ 2)
    (hBhalf : ∀ b ∈ B_cur, b / 2 ∈ F_cur) :
    probOf (Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur) (pStage n)
      (fun T => (XSeq n) ^ 10 ≤ (badSet A_prev B_cur T).card) ≤ 1 / 10 := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  have hXpos : (0 : ℝ) < (XSeq n : ℝ) := by have := XSeq_pos n; positivity
  have hXge : (10000 : ℝ) ≤ (XSeq n : ℝ) := by exact_mod_cast XSeq_ge_10000 n
  have htpos : (0 : ℝ) < ((XSeq n) ^ 10 : ℝ) := by positivity
  have hmk := probOf_markov hp htpos
    (f := fun T => ((badSet A_prev B_cur T).card : ℝ))
    (fun _ _ => by positivity)
    (fun _ _ h => by exact_mod_cast h)
  have hexp_bad : expVal U p (fun T => ((badSet A_prev B_cur T).card : ℝ)) ≤
      3 * (XSeq n : ℝ) ^ 4 := by
    let Pairs5 := (B_cur ×ˢ (A_prev ∪ U)).filter
      (fun q => q.2 < q.1 ∧ q.1 / 2 ≤ q.1 - q.2 ∧ q.1 - q.2 ∈ U)
    have hcard_le : ∀ T ⊆ U, ((badSet A_prev B_cur T).card : ℝ) ≤
        ∑ q ∈ Pairs5, if (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T
          then (1 : ℝ) else 0 := by
      intro T hTU
      have hsub : badSet A_prev B_cur T ⊆
          (Pairs5.filter (fun q =>
            (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T)).image
            (fun q => q.1 - q.2) := by
        intro w hw
        have hmf := Finset.mem_filter.mp hw
        rcases hmf.2 with ⟨b, hb, hge, hlt, hmem⟩
        rw [Finset.mem_image]
        refine ⟨(b, b - w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hb, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, by omega⟩
        · rcases Finset.mem_union.mp hmem with ha | ht
          · exact Finset.mem_union_left _ ha
          · exact Finset.mem_union_right _ (hTU ht)
        · have hpos : 0 < w := lt_of_lt_of_le (XSeq_pos n) (Finset.mem_Ico.mp (hU_sub (hTU hmf.1))).1
          omega
        · rw [show b - (b - w) = w by omega]; exact hge
        · rw [show b - (b - w) = w by omega]; exact hTU hmf.1
        · rw [show b - (b - w) = w by omega]
          by_cases hbwU : b - w ∈ U
          · simp only [hbwU, ↓reduceIte]
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hmf.1
            · rcases Finset.mem_union.mp hmem with ha | ht
              · exfalso
                have h1 := Finset.mem_Ico.mp (hAp_sub ha)
                have h2 := Finset.mem_Ico.mp (hU_sub hbwU)
                omega
              · exact ht
          · simp only [hbwU, ↓reduceIte]
            exact Finset.singleton_subset_iff.mpr hmf.1
      have hcle : (badSet A_prev B_cur T).card ≤
          (Pairs5.filter (fun q =>
            (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hceq : ((Pairs5.filter (fun q =>
            (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T)).card : ℝ) =
          ∑ q ∈ Pairs5, if (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T
            then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun _ _ => by split_ifs <;> simp)
      rw [← hceq]
      exact_mod_cast hcle
    have hexp1 : expVal U p (fun T => ((badSet A_prev B_cur T).card : ℝ)) ≤
        ∑ q ∈ Pairs5, ∏ x ∈ (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}), p x := by
      calc expVal U p (fun T => ((badSet A_prev B_cur T).card : ℝ))
          ≤ expVal U p (fun T => ∑ q ∈ Pairs5,
              if (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T
              then (1 : ℝ) else 0) := expVal_mono hp hcard_le
        _ = ∑ q ∈ Pairs5, expVal U p (fun T =>
              if (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T
              then (1 : ℝ) else 0) := expVal_sum Pairs5 U p _
        _ = ∑ q ∈ Pairs5, ∏ x ∈ (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}), p x := by
            refine Finset.sum_congr rfl (fun q hq => ?_)
            have hmf := (Finset.mem_filter.mp hq).2
            have hsubU : (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ U := by
              by_cases hqU : q.2 ∈ U
              · simp only [hqU, ↓reduceIte]
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl; exact hmf.2.2; exact hqU
              · simp only [hqU, ↓reduceIte]
                exact Finset.singleton_subset_iff.mpr hmf.2.2
            have heqP : expVal U p (fun T =>
                if (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T then (1 : ℝ) else 0) =
                probOf U p (fun T => (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}) ⊆ T) := by
              rw [probOf_eq_expVal]
              refine expVal_congr (fun T _ => by split_ifs <;> rfl)
            rw [heqP, probOf_subset hsubU]
    have hterm5 : ∀ q ∈ Pairs5,
        (∏ x ∈ (if q.2 ∈ U then ({q.1 - q.2, q.2} : Finset ℕ) else {q.1 - q.2}), p x) ≤
        ((XSeq n : ℝ) ^ 49)⁻¹ * (if q.2 ∈ U then p q.2 else 1) := by
      intro q hq
      have hmf := Finset.mem_filter.mp hq
      have hbB := (Finset.mem_product.mp hmf.1).1
      have hbI := Finset.mem_Ico.mp (hB_sub hbB)
      have hd8 := XSeq_div8 (n + 1)
      have hd16 := XSeq_div16 (n + 1)
      have hp_w := pStage_hi_le (by omega : XSeq (n + 1) / 16 ≤ q.1 - q.2)
      by_cases hqU : q.2 ∈ U
      · simp only [hqU, ↓reduceIte]
        have hne : q.1 - q.2 ≠ q.2 := by
          intro heq
          have hhalf : q.2 = q.1 / 2 := by omega
          have hF := hBhalf q.1 hbB
          rw [← hhalf] at hF
          exact (Finset.mem_sdiff.mp hqU).2 hF
        rw [Finset.prod_pair hne]
        exact mul_le_mul_of_nonneg_right hp_w (hp q.2 hqU).1
      · simp only [hqU, ↓reduceIte, Finset.prod_singleton, mul_one]
        exact hp_w
    have hsum5 : ∑ q ∈ B_cur ×ˢ (A_prev ∪ U), ((XSeq n : ℝ) ^ 49)⁻¹ * (if q.2 ∈ U then p q.2 else 1) ≤
        3 * (XSeq n : ℝ) ^ 4 := by
      rw [Finset.sum_product]
      have hdisj_AU : Disjoint A_prev U := by
        rw [Finset.disjoint_left]
        intro x hxA hxU
        have h1 := Finset.mem_Ico.mp (hAp_sub hxA)
        have h2 := Finset.mem_Ico.mp (hU_sub hxU)
        omega
      have hinner : ∑ w ∈ A_prev ∪ U, ((XSeq n : ℝ) ^ 49)⁻¹ * (if w ∈ U then p w else 1) ≤
          3 * (XSeq n : ℝ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_union hdisj_AU]
        have hA_sum : ∑ w ∈ A_prev, (if w ∈ U then p w else (1 : ℝ)) ≤ (XSeq n : ℝ) := by
          have h1 : ∀ w ∈ A_prev, (if w ∈ U then p w else (1 : ℝ)) = 1 := fun w hw => by
            simp [Finset.disjoint_left.mp hdisj_AU hw]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc : A_prev.card ≤ XSeq n := by
            calc A_prev.card ≤ (Finset.Ico 1 (XSeq n)).card := Finset.card_le_card hAp_sub
              _ = XSeq n - 1 := Nat.card_Ico 1 (XSeq n)
              _ ≤ XSeq n := Nat.sub_le _ _
          exact_mod_cast hc
        have hU_sum : ∑ w ∈ U, (if w ∈ U then p w else (1 : ℝ)) ≤ 2 * (XSeq n : ℝ) ^ 51 := by
          have h1 : ∀ w ∈ U, (if w ∈ U then p w else (1 : ℝ)) = p w := fun w hw => by simp [hw]
          rw [Finset.sum_congr rfl h1]
          exact sum_pStage_le n U hU_sub
        have htot : (∑ w ∈ A_prev, if w ∈ U then p w else (1 : ℝ)) +
            (∑ w ∈ U, if w ∈ U then p w else (1 : ℝ)) ≤ 3 * (XSeq n : ℝ) ^ 51 := by
          have hle51 : (XSeq n : ℝ) ≤ (XSeq n : ℝ) ^ 51 := by
            calc (XSeq n : ℝ) = (XSeq n : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (XSeq n : ℝ) ^ 51 := pow_le_pow_right₀ (by linarith) (by decide)
          linarith
        calc ((XSeq n : ℝ) ^ 49)⁻¹ *
              ((∑ w ∈ A_prev, if w ∈ U then p w else 1) + ∑ w ∈ U, if w ∈ U then p w else 1)
            ≤ ((XSeq n : ℝ) ^ 49)⁻¹ * (3 * (XSeq n : ℝ) ^ 51) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
          _ = 3 * (XSeq n : ℝ) ^ 2 := by
              have h51 : (XSeq n : ℝ) ^ 51 = (XSeq n : ℝ) ^ 49 * (XSeq n : ℝ) ^ 2 := by rw [← pow_add]
              rw [h51]
              have h49 : (XSeq n : ℝ) ^ 49 ≠ 0 := by positivity
              field_simp
      calc ∑ _b ∈ B_cur, ∑ w ∈ A_prev ∪ U, ((XSeq n : ℝ) ^ 49)⁻¹ * (if w ∈ U then p w else 1)
          ≤ ∑ _b ∈ B_cur, (3 * (XSeq n : ℝ) ^ 2) := Finset.sum_le_sum (fun _ _ => hinner)
        _ = (B_cur.card : ℝ) * (3 * (XSeq n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((XSeq n : ℝ) ^ 2) * (3 * (XSeq n : ℝ) ^ 2) := by
            have hBc : (B_cur.card : ℝ) ≤ (XSeq n : ℝ) ^ 2 := by exact_mod_cast hB_card
            exact mul_le_mul_of_nonneg_right hBc (by positivity)
        _ = 3 * (XSeq n : ℝ) ^ 4 := by ring
    exact le_trans hexp1 (le_trans (Finset.sum_le_sum hterm5)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _ => by split_ifs with hqU; exact mul_nonneg (by positivity) (hp q.2 hqU).1; positivity))
        hsum5))
  calc probOf U p (fun T => (XSeq n) ^ 10 ≤ (badSet A_prev B_cur T).card)
      ≤ (3 * (XSeq n : ℝ) ^ 4) / ((XSeq n : ℝ) ^ 10) :=
        le_trans hmk (div_le_div_of_nonneg_right hexp_bad (by positivity))
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        have h1 : (30 : ℝ) ≤ (XSeq n : ℝ) ^ 6 := by
          calc (30 : ℝ) ≤ (XSeq n : ℝ) := by linarith
            _ = (XSeq n : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (XSeq n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by decide)
        have h2 := XSeq_real_pow_mul_le (b := 4) h1
        rw [show 6 + 4 = 10 by decide] at h2
        linarith

-- Helper 6: Sparsity Markov bound on |T|
lemma prob_event6 (n : ℕ) (F_cur : Finset ℕ) :
    probOf (Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur) (pStage n)
      (fun T => (XSeq n) ^ 60 < T.card) ≤ 1 / 10 := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  have hXpos : (0 : ℝ) < (XSeq n : ℝ) := by have := XSeq_pos n; positivity
  have hXge : (10000 : ℝ) ≤ (XSeq n : ℝ) := by exact_mod_cast XSeq_ge_10000 n
  have htpos : (0 : ℝ) < (((XSeq n) ^ 60 : ℕ) : ℝ) := XSeq_nat_pow_pos n 60
  have hmk := probOf_markov hp htpos
    (f := fun T => ((T ∩ U).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
    (fun T hTU h => by
      rw [Finset.inter_eq_left.mpr hTU]
      exact_mod_cast le_of_lt h)
  rw [expVal_card_inter (Finset.Subset.refl U)] at hmk
  have hsum6 := sum_pStage_le n U hU_sub
  calc probOf U p (fun T => (XSeq n) ^ 60 < T.card)
      ≤ (2 * (XSeq n : ℝ) ^ 51) / (((XSeq n) ^ 60 : ℕ) : ℝ) :=
        le_trans hmk (div_le_div_of_nonneg_right hsum6 (le_of_lt htpos))
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ htpos (by norm_num), one_mul]
        have hnat : 20 * (XSeq n) ^ 51 ≤ (XSeq n) ^ 60 := by
          have h1 : 20 ≤ (XSeq n) ^ 9 := by
            calc 20 ≤ XSeq n := by have := XSeq_ge_10000 n; omega
              _ = (XSeq n) ^ 1 := (pow_one _).symm
              _ ≤ (XSeq n) ^ 9 := Nat.pow_le_pow_right (XSeq_pos n) (by decide)
          calc 20 * (XSeq n) ^ 51 ≤ (XSeq n) ^ 9 * (XSeq n) ^ 51 := Nat.mul_le_mul_right _ h1
            _ = (XSeq n) ^ (9 + 51) := (pow_add _ _ _).symm
            _ = (XSeq n) ^ 60 := by norm_num
        have hreal : ((20 * (XSeq n) ^ 51 : ℕ) : ℝ) ≤ (((XSeq n) ^ 60 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hcast : ((20 * (XSeq n) ^ 51 : ℕ) : ℝ) = 20 * (XSeq n : ℝ) ^ 51 := by
          rw [Nat.cast_mul, Nat.cast_pow]; norm_num
        linarith

-- Unified probabilistic existence theorem for Stage n!
theorem stage_prob_exists (n : ℕ)
    (A_prev B_cur F_cur : Finset ℕ)
    (hAp_sub : A_prev ⊆ Finset.Ico 1 (XSeq n))
    (hAp_dens : Real.sqrt ((XSeq n : ℝ) * (eSeq n : ℝ)) ≤
      ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).card : ℝ))
    (hB_sub : B_cur ⊆ Finset.Ico (5 * (XSeq (n + 1) / 8)) (7 * (XSeq (n + 1) / 8)))
    (hB_card : B_cur.card ≤ (XSeq n) ^ 2)
    (hF_card : F_cur.card ≤ (XSeq n) ^ 5)
    (hF_lo : ∀ x ∈ F_cur, (XSeq n) ^ 89 ≤ x)
    (hBhalf : ∀ b ∈ B_cur, b / 2 ∈ F_cur) :
    ∃ T ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur,
      (∀ m ∈ Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n),
        eSeq n ≤ ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).filter
          (fun u => m - u ∈ T)).card) ∧
      (∀ m ∈ Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur,
        eSeq n ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
          (fun u => u ∈ T ∧ m - u ∈ T ∧ u ∉ badSet A_prev B_cur T ∧
            m - u ∉ badSet A_prev B_cur T)).card) ∧
      Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) ≤
        (((T \ badSet A_prev B_cur T) ∩
          Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2)).card : ℝ) ∧
      T.card ≤ (XSeq n) ^ 60 := by
  let U := Finset.Ico (XSeq n) (XSeq (n + 1)) \ F_cur
  let p := pStage n
  have hU_sub : U ⊆ Finset.Ico (XSeq n) (XSeq (n + 1)) := Finset.sdiff_subset
  have hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1 := fun x hx => pStage_bounds (Finset.mem_Ico.mp (hU_sub hx)).1
  let E1 : Finset ℕ → Prop := fun T =>
    ∃ m ∈ Finset.Ico (3 * (XSeq n / 2)) (3 * XSeq n),
      ((A_prev ∩ Finset.Icc (XSeq n / 4) (XSeq n / 2)).filter (fun u => m - u ∈ T)).card < eSeq n
  let E2 : Finset ℕ → Prop := fun T =>
    ∃ m ∈ Finset.Ico (3 * XSeq n) (3 * (XSeq (n + 1) / 2)) \ B_cur,
      ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T)).card < eSeq n + 105
  let E3 : Finset ℕ → Prop := fun T =>
    ∃ m ∈ Finset.Ico (XSeq (n + 1) / 4) (3 * (XSeq (n + 1) / 2)) \ B_cur,
      105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
        (fun u => u ∈ T ∧ m - u ∈ T ∧
          (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card
  let Vdens := Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2) \ F_cur
  let kDens := 2 * (Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) + 1) + (XSeq n) ^ 10
  let E4 : Finset ℕ → Prop := fun T => (T ∩ Vdens).card ≤ kDens
  let E5 : Finset ℕ → Prop := fun T => (XSeq n) ^ 10 ≤ (badSet A_prev B_cur T).card
  let E6 : Finset ℕ → Prop := fun T => (XSeq n) ^ 60 < T.card
  have hP1 : probOf U p E1 ≤ 1 / 10 := prob_event1 n A_prev F_cur hAp_dens hF_lo
  have hP2 : probOf U p E2 ≤ 1 / 10 := prob_event2 n B_cur F_cur hF_card hF_lo
  have hP3 : probOf U p E3 ≤ 1 / 10 := prob_event3 n A_prev B_cur F_cur hAp_sub hB_card hBhalf
  have hP4 : probOf U p E4 ≤ 1 / 10 := prob_event4 n F_cur hF_card
  have hP5 : probOf U p E5 ≤ 1 / 10 := prob_event5 n A_prev B_cur F_cur hAp_sub hB_sub hB_card hBhalf
  have hP6 : probOf U p E6 ≤ 1 / 10 := prob_event6 n F_cur
  have hPall : probOf U p (fun T => E1 T ∨ E2 T ∨ E3 T ∨ E4 T ∨ E5 T ∨ E6 T) < 1 := by
    have h1 := probOf_or_le hp E1 (fun T => E2 T ∨ E3 T ∨ E4 T ∨ E5 T ∨ E6 T)
    have h2 := probOf_or_le hp E2 (fun T => E3 T ∨ E4 T ∨ E5 T ∨ E6 T)
    have h3 := probOf_or_le hp E3 (fun T => E4 T ∨ E5 T ∨ E6 T)
    have h4 := probOf_or_le hp E4 (fun T => E5 T ∨ E6 T)
    have h5 := probOf_or_le hp E5 E6
    linarith
  rcases probOf_lt_one_exists hPall with ⟨T, hTU, hnot⟩
  have hnot1 : ¬ E1 T := fun h => hnot (Or.inl h)
  have hnot2 : ¬ E2 T := fun h => hnot (Or.inr (Or.inl h))
  have hnot3 : ¬ E3 T := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
  have hnot4 : ¬ E4 T := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hnot5 : ¬ E5 T := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hnot6 : ¬ E6 T := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  refine ⟨T, hTU, ?_, ?_, ?_, ?_⟩
  · intro m hm; by_contra hlt; exact hnot1 ⟨m, hm, by omega⟩
  · intro m hm
    have hge105 : eSeq n + 105 ≤ ((Finset.Ico (m / 3 + 1) (m / 2)).filter
        (fun u => u ∈ T ∧ m - u ∈ T)).card := by
      by_contra hlt; exact hnot2 ⟨m, hm, by omega⟩
    have hmI := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hm).1
    have hmB := (Finset.mem_sdiff.mp hm).2
    have hbad_lt : ((Finset.Ico (m / 3 + 1) (m / 2)).filter
        (fun u => u ∈ T ∧ m - u ∈ T ∧
          (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card < 105 := by
      by_cases hhi : XSeq (n + 1) / 4 ≤ m
      · by_contra hge
        exact hnot3 ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hhi, hmI.2⟩, hmB⟩, by omega⟩
      · have hemp : (Finset.Ico (m / 3 + 1) (m / 2)).filter
            (fun u => u ∈ T ∧ m - u ∈ T ∧
              (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u hu ⟨_, _, hbad⟩
          have huI := Finset.mem_Ico.mp hu
          have hd4 := XSeq_div4 (n + 1)
          have hd8 := XSeq_div8 (n + 1)
          have hbad_ge : ∀ w ∈ badSet A_prev B_cur T, XSeq (n + 1) / 4 ≤ w := by
            intro w hw
            rcases (Finset.mem_filter.mp hw).2 with ⟨b, hb, hge, _, _⟩
            have hbI := Finset.mem_Ico.mp (hB_sub hb)
            omega
          rcases hbad with h1 | h2
          · have := hbad_ge u h1; omega
          · have := hbad_ge (m - u) h2; omega
        rw [hemp]; simp
    have hsplit : ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T)).card =
        ((Finset.Ico (m / 3 + 1) (m / 2)).filter
          (fun u => u ∈ T ∧ m - u ∈ T ∧ u ∉ badSet A_prev B_cur T ∧ m - u ∉ badSet A_prev B_cur T)).card +
        ((Finset.Ico (m / 3 + 1) (m / 2)).filter
          (fun u => u ∈ T ∧ m - u ∈ T ∧ (u ∈ badSet A_prev B_cur T ∨ m - u ∈ badSet A_prev B_cur T))).card := by
      have h1 := card_filter_add_not
        ((Finset.Ico (m / 3 + 1) (m / 2)).filter (fun u => u ∈ T ∧ m - u ∈ T))
        (fun u => u ∉ badSet A_prev B_cur T ∧ m - u ∉ badSet A_prev B_cur T)
      simp only [Finset.filter_filter] at h1
      rw [← h1]
      congr 2
      · ext u; simp only [Finset.mem_filter]; tauto
      · ext u; simp only [Finset.mem_filter]; tauto
    omega
  · have hgt : kDens < (T ∩ Vdens).card := by dsimp [E4] at hnot4; omega
    have hbad : (badSet A_prev B_cur T).card < (XSeq n) ^ 10 := by dsimp [E5] at hnot5; omega
    have hsub_d : (T ∩ Vdens) \ badSet A_prev B_cur T ⊆
        (T \ badSet A_prev B_cur T) ∩ Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2) := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_inter] at hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1.1, hx.2⟩, (Finset.mem_sdiff.mp hx.1.2).1⟩
    have hcle : (T ∩ Vdens).card - (badSet A_prev B_cur T).card ≤
        ((T \ badSet A_prev B_cur T) ∩ Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (T ∩ Vdens) (badSet A_prev B_cur T)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := T ∩ Vdens) (s₂ := badSet A_prev B_cur T))
      have h3 := Finset.card_le_card hsub_d
      omega
    have hnat_ge : Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) + 1 ≤
        ((T \ badSet A_prev B_cur T) ∩ Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2)).card := by
      dsimp [kDens] at hgt; omega
    have hsq_lt : Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) ≤
        ((Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hlt := Nat.lt_succ_sqrt (XSeq (n + 1) * eSeq (n + 1))
      have hcast : ((XSeq (n + 1) * eSeq (n + 1) : ℕ) : ℝ) ≤
          (((Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) + 1) *
            (Nat.sqrt (XSeq (n + 1) * eSeq (n + 1)) + 1) : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hlt
      push_cast at hcast ⊢
      linarith
    exact le_trans hsq_lt (by exact_mod_cast hnat_ge)
  · dsimp [E6] at hnot6; omega

end Section3_Order2

section Section3B_DeterministicStages

def TFin (n : ℕ) : Finset ℕ :=
  Finset.Ico (3 * (XSeq n / 2)) (3 * (XSeq (n + 1) / 2))

def bitAt (mask i : ℕ) : Bool :=
  HMod.hMod (mask / 2 ^ i) 2 == 1

lemma bitAt_lt_two_pow {s k : ℕ} (hs : s < 2 ^ k) : bitAt s k = false := by
  unfold bitAt
  rw [Nat.div_eq_of_lt hs]
  rfl

lemma bitAt_add_two_pow_self {s k : ℕ} (hs : s < 2 ^ k) : bitAt (s + 2 ^ k) k = true := by
  unfold bitAt
  have hpos : 0 < 2 ^ k := by positivity
  rw [Nat.add_div_right s hpos, Nat.div_eq_of_lt hs]
  rfl

lemma bitAt_add_two_pow_of_lt {s k j : ℕ} (hjk : j < k) :
    bitAt (s + 2 ^ k) j = bitAt s j := by
  unfold bitAt
  have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
    calc 2 ^ k = 2 ^ (j + (1 + (k - j - 1))) := by congr 1; omega
      _ = 2 ^ j * (2 ^ 1 * 2 ^ (k - j - 1)) := by rw [pow_add, pow_add]
      _ = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by rw [pow_one]
  have hpos : 0 < 2 ^ j := by positivity
  rw [hpow, Nat.add_mul_div_left s (2 * 2 ^ (k - j - 1)) hpos,
    Nat.add_mul_mod_self_left]

lemma bitAt_sum_pow_two {k : ℕ} (P : Fin k → Prop) :
    (∑ i : Fin k, if P i then 2 ^ i.val else 0) < 2 ^ k ∧
    ∀ i : Fin k, bitAt (∑ j : Fin k, if P j then 2 ^ j.val else 0) i.val = decide (P i) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun i => Fin.elim0 i⟩
  | succ k ih =>
    rcases ih (fun i => P i.castSucc) with ⟨hlt, hbit⟩
    rw [Fin.sum_univ_castSucc]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    set s := ∑ x : Fin k, if P x.castSucc then 2 ^ x.val else 0
    by_cases hlast : P (Fin.last k)
    · simp only [hlast, ↓reduceIte]
      refine ⟨by rw [pow_succ]; omega, ?_⟩
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.val_last, hlast, decide_true]
        exact bitAt_add_two_pow_self hlt
      · intro j
        simp only [Fin.val_castSucc]
        rw [bitAt_add_two_pow_of_lt j.isLt]
        exact hbit j
    · simp only [hlast, ↓reduceIte, add_zero]
      refine ⟨by rw [pow_succ]; omega, ?_⟩
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.val_last, hlast, decide_false]
        exact bitAt_lt_two_pow hlt
      · intro j
        simp only [Fin.val_castSucc]
        exact hbit j

noncomputable def bitMask {k : ℕ} (P : Fin k → Prop) : ℕ :=
  ∑ i : Fin k, if P i then 2 ^ i.val else 0

lemma bitAt_bitMask {k : ℕ} (P : Fin k → Prop) :
    bitMask P < 2 ^ k ∧ ∀ i : Fin k, bitAt (bitMask P) i.val = decide (P i) :=
  bitAt_sum_pow_two P

lemma extract_inj_fn {S : Finset ℕ} {k : ℕ} (hk : k ≤ S.card) :
    ∃ f : Fin k → ℕ, Function.Injective f ∧ ∀ i, f i ∈ S := by
  let e := S.equivFin.symm
  refine ⟨fun i => (e (Fin.castLE hk i)).val, ?_, fun i => (e (Fin.castLE hk i)).2⟩
  intro i j h
  exact Fin.castLE_injective hk (e.injective (Subtype.ext h))

def hitElem {k : ℕ} (m : ℕ) (u : Fin k → ℕ) (mask : ℕ) (i : Fin k) : ℕ :=
  if bitAt mask i.val then u i else m - u i

def hitSet (n m : ℕ) (u : Fin (eSeq n) → ℕ) (mask : ℕ) : Finset ℕ :=
  Finset.univ.image (hitElem m u mask)

lemma hitElem_inj {k m mask : ℕ} {u : Fin k → ℕ}
    (hu_inj : Function.Injective u) (hu_lt : ∀ i, u i < m / 2) :
    Function.Injective (hitElem m u mask) := by
  intro i j heq
  unfold hitElem at heq
  have hi := hu_lt i
  have hj := hu_lt j
  cases hbi : bitAt mask i.val <;> cases hbj : bitAt mask j.val <;>
    simp only [hbi, hbj, ↓reduceIte, Bool.false_eq_true] at heq
  · exact hu_inj (by omega)
  · omega
  · omega
  · exact hu_inj heq

lemma hitSet_card {n m mask : ℕ} {u : Fin (eSeq n) → ℕ}
    (hu_inj : Function.Injective u) (hu_lt : ∀ i, u i < m / 2) :
    (hitSet n m u mask).card = eSeq n := by
  unfold hitSet
  rw [Finset.card_image_of_injective _ (hitElem_inj hu_inj hu_lt), Finset.card_univ, Fintype.card_fin]

def canaryVal (n m mask : ℕ) : ℕ :=
  5 * (XSeq (n + 2) / 8) + (m * XSeq n + mask) * (XSeq (n + 1)) ^ 90

lemma XSeq_mono {a b : ℕ} (hab : a ≤ b) : XSeq a ≤ XSeq b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hstep : XSeq k ≤ XSeq (k + 1) := by
      rw [XSeq_succ]
      calc XSeq k = (XSeq k) ^ 1 := (pow_one _).symm
        _ ≤ (XSeq k) ^ 100 := XSeq_pow_le_succ (by decide)
    exact le_trans ih hstep

lemma XSeq_lt_succ (n : ℕ) : XSeq n < XSeq (n + 1) := by
  rw [XSeq_succ]
  have hge := XSeq_ge_10000 n
  have h2 : (XSeq n) ^ 2 ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
  nlinarith

lemma XSeq_gt_self (n : ℕ) : n < XSeq n := by
  induction n with
  | zero => exact XSeq_pos 0
  | succ k ih =>
    have hlt := XSeq_lt_succ k
    omega

lemma canaryVal_mem_Ico {n m mask : ℕ} (hm : m ∈ TFin n) (hmask : mask < XSeq n) :
    canaryVal n m mask ∈ Finset.Ico (5 * (XSeq (n + 2) / 8)) (7 * (XSeq (n + 2) / 8)) := by
  unfold canaryVal
  rw [Finset.mem_Ico]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hm_lt : m < 3 * (XSeq (n + 1) / 2) := (Finset.mem_Ico.mp hm).2
  have hd2 := XSeq_div2 (n + 1)
  have hd8 := XSeq_div8 (n + 2)
  have hXn_le : XSeq n ≤ XSeq (n + 1) := le_of_lt (XSeq_lt_succ n)
  have h1 : m * XSeq n + mask ≤ 3 * (XSeq (n + 1)) ^ 2 := by
    have ha : m * XSeq n ≤ (2 * XSeq (n + 1)) * XSeq (n + 1) :=
      Nat.mul_le_mul (by omega) hXn_le
    have hb : mask ≤ (XSeq (n + 1)) ^ 2 := by
      calc mask ≤ XSeq (n + 1) := le_trans (le_of_lt hmask) hXn_le
        _ = (XSeq (n + 1)) ^ 1 := (pow_one _).symm
        _ ≤ (XSeq (n + 1)) ^ 2 := XSeq_pow_le_succ (by decide)
    have hmul : (2 * XSeq (n + 1)) * XSeq (n + 1) = 2 * (XSeq (n + 1)) ^ 2 := by ring
    omega
  have h2 : (m * XSeq n + mask) * (XSeq (n + 1)) ^ 90 ≤ 3 * (XSeq (n + 1)) ^ 92 := by
    calc (m * XSeq n + mask) * (XSeq (n + 1)) ^ 90
        ≤ (3 * (XSeq (n + 1)) ^ 2) * (XSeq (n + 1)) ^ 90 := Nat.mul_le_mul_right _ h1
      _ = 3 * ((XSeq (n + 1)) ^ 2 * (XSeq (n + 1)) ^ 90) := by ring
      _ = 3 * (XSeq (n + 1)) ^ 92 := by rw [← pow_add]
  have h3 : 12 * (XSeq (n + 1)) ^ 92 < XSeq (n + 2) := by
    rw [XSeq_succ (n + 1)]
    have hge := XSeq_ge_10000 (n + 1)
    have hpow : (XSeq (n + 1)) ^ 93 ≤ (XSeq (n + 1)) ^ 100 := XSeq_pow_le_succ (by decide)
    calc 12 * (XSeq (n + 1)) ^ 92
        < XSeq (n + 1) * (XSeq (n + 1)) ^ 92 :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (XSeq_pos (n + 1)))
      _ = (XSeq (n + 1)) ^ 93 := (pow_succ' _ _).symm
      _ ≤ (XSeq (n + 1)) ^ 100 := hpow
  omega

lemma canaryVal_inj {n m₁ m₂ mask₁ mask₂ : ℕ}
    (hm₁ : mask₁ < XSeq n) (hm₂ : mask₂ < XSeq n)
    (heq : canaryVal n m₁ mask₁ = canaryVal n m₂ mask₂) :
    m₁ = m₂ ∧ mask₁ = mask₂ := by
  unfold canaryVal at heq
  have h1 : (m₁ * XSeq n + mask₁) * (XSeq (n + 1)) ^ 90 =
      (m₂ * XSeq n + mask₂) * (XSeq (n + 1)) ^ 90 := by omega
  have hpos : 0 < (XSeq (n + 1)) ^ 90 := Nat.pow_pos (XSeq_pos (n + 1))
  have h2 : m₁ * XSeq n + mask₁ = m₂ * XSeq n + mask₂ :=
    Nat.eq_of_mul_eq_mul_right hpos h1
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (m₁ + 1) * XSeq n ≤ m₂ * XSeq n := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (m₂ + 1) * XSeq n ≤ m₁ * XSeq n := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at this
      omega
  refine ⟨hm_eq, ?_⟩
  rw [hm_eq] at h2
  omega

lemma canaryVal_spacing {n m₁ m₂ mask₁ mask₂ : ℕ}
    (hlt : canaryVal n m₁ mask₁ < canaryVal n m₂ mask₂) :
    canaryVal n m₁ mask₁ + (XSeq (n + 1)) ^ 90 ≤ canaryVal n m₂ mask₂ := by
  unfold canaryVal at hlt ⊢
  have hmul : (m₁ * XSeq n + mask₁) * (XSeq (n + 1)) ^ 90 <
      (m₂ * XSeq n + mask₂) * (XSeq (n + 1)) ^ 90 := by omega
  have hlt' : m₁ * XSeq n + mask₁ < m₂ * XSeq n + mask₂ :=
    lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  have hle : (m₁ * XSeq n + mask₁ + 1) * (XSeq (n + 1)) ^ 90 ≤
      (m₂ * XSeq n + mask₂) * (XSeq (n + 1)) ^ 90 := Nat.mul_le_mul_right _ hlt'
  rw [Nat.add_mul, one_mul] at hle
  omega

structure StageData (n : ℕ) where
  A_le : Finset ℕ
  B : Finset ℕ
  uList : ℕ → Fin (eSeq n) → ℕ
  H_map : ℕ → Finset ℕ
  A_sub : A_le ⊆ Finset.Ico 1 (XSeq (n + 1))
  A_dens : Real.sqrt ((XSeq (n + 1) : ℝ) * (eSeq (n + 1) : ℝ)) ≤
    ((A_le ∩ Finset.Icc (XSeq (n + 1) / 4) (XSeq (n + 1) / 2)).card : ℝ)
  A_card : A_le.card ≤ 3 * (XSeq n) ^ 60
  B_sub : B ⊆ Finset.Ico (5 * (XSeq (n + 1) / 8)) (7 * (XSeq (n + 1) / 8))
  B_disj : ∀ b ∈ B, b ∉ A_le
  u_inj : ∀ m ∈ TFin n \ B, Function.Injective (uList m)
  u_bounds : ∀ m ∈ TFin n \ B, ∀ i : Fin (eSeq n),
    XSeq n / 4 ≤ uList m i ∧ uList m i < m / 2 ∧ m - uList m i < XSeq (n + 1)
  u_mem : ∀ m ∈ TFin n \ B, ∀ i : Fin (eSeq n),
    uList m i ∈ A_le ∧ m - uList m i ∈ A_le
  H_sub : ∀ b ∈ B, H_map b ⊆ A_le
  H_bounds : ∀ b ∈ B, ∀ h ∈ H_map b, XSeq (n - 1) / 4 ≤ h ∧ h < XSeq n
  H_partner : ∀ b ∈ B, ∀ h ∈ H_map b, b - h ∈ A_le
  H_card : ∀ b ∈ B, eSeq (n - 1) ≤ (H_map b).card
  H_isol : ∀ b ∈ B, ∀ a ∈ A_le, ∀ c ∈ A_le, a + c = b → a ∈ H_map b ∨ c ∈ H_map b

def StageStepRel {n : ℕ} (sd : StageData n) (sd' : StageData (n + 1)) : Prop :=
  sd.A_le ⊆ sd'.A_le ∧
  (∀ x ∈ sd'.A_le, x < XSeq (n + 1) → x ∈ sd.A_le) ∧
  (∀ m ∈ TFin n \ sd.B, ∀ mask < XSeq n,
    canaryVal n m mask ∈ sd'.B ∧
    sd'.H_map (canaryVal n m mask) = hitSet n m (sd.uList m) mask)

lemma stage_zero : ∃ sd : StageData 0, sd.B = ∅ := by
  let A_prev := Finset.Ico 1 (XSeq 0)
  have hAp_sub : A_prev ⊆ Finset.Ico 1 (XSeq 0) := Finset.Subset.refl _
  have hAp_dens : Real.sqrt ((XSeq 0 : ℝ) * (eSeq 0 : ℝ)) ≤
      ((A_prev ∩ Finset.Icc (XSeq 0 / 4) (XSeq 0 / 2)).card : ℝ) := by
    have hinter : A_prev ∩ Finset.Icc (XSeq 0 / 4) (XSeq 0 / 2) =
        Finset.Icc (XSeq 0 / 4) (XSeq 0 / 2) := by
      rw [Finset.inter_eq_right]
      intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Ico]
      have hd4 := XSeq_div4 0
      have hd2 := XSeq_div2 0
      have hge := XSeq_ge_10000 0
      omega
    rw [hinter, Nat.card_Icc]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hnat : XSeq 0 * eSeq 0 ≤ (XSeq 0 / 2 + 1 - XSeq 0 / 4) * (XSeq 0 / 2 + 1 - XSeq 0 / 4) := by
      have hd4 := XSeq_div4 0
      have hd2 := XSeq_div2 0
      have h1 : 16 * eSeq 0 ≤ XSeq 0 := by
        have h := const_eSeq_le_XSeq 0
        rw [eSeq_succ] at h
        omega
      have hq : XSeq 0 / 4 ≤ XSeq 0 / 2 + 1 - XSeq 0 / 4 := by omega
      have hsq : XSeq 0 * eSeq 0 ≤ (XSeq 0 / 4) * (XSeq 0 / 4) := by nlinarith
      exact le_trans hsq (Nat.mul_le_mul hq hq)
    have hcast : ((XSeq 0 * eSeq 0 : ℕ) : ℝ) ≤
        (((XSeq 0 / 2 + 1 - XSeq 0 / 4) * (XSeq 0 / 2 + 1 - XSeq 0 / 4) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  rcases stage_prob_exists 0 A_prev ∅ ∅ hAp_sub hAp_dens (Finset.empty_subset _) (by simp)
      (by simp) (by simp) (by simp) with ⟨T, hTU, hR1, hR2, hDens, hTcard⟩
  have hT_sub : T ⊆ Finset.Ico (XSeq 0) (XSeq 1) := by
    simpa only [Finset.sdiff_empty] using hTU
  have hbad_empty : badSet A_prev ∅ T = ∅ := by
    unfold badSet
    simp
  let A_le := A_prev ∪ T
  have h_exists_u : ∀ m : ℕ, ∃ f : Fin (eSeq 0) → ℕ,
      m ∈ TFin 0 →
        Function.Injective f ∧
        (∀ i, XSeq 0 / 4 ≤ f i ∧ f i < m / 2 ∧ m - f i < XSeq 1) ∧
        (∀ i, f i ∈ A_le ∧ m - f i ∈ A_le) := by
    intro m
    by_cases hm : m ∈ TFin 0
    · have hmI := Finset.mem_Ico.mp hm
      by_cases hlt : m < 3 * XSeq 0
      · have hc := hR1 m (Finset.mem_Ico.mpr ⟨hmI.1, hlt⟩)
        rcases extract_inj_fn hc with ⟨f, hfinj, hfmem⟩
        refine ⟨f, fun _ => ⟨hfinj, ?_, ?_⟩⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp hfi.1).2
          have hvI := Finset.mem_Ico.mp (hT_sub hfi.2)
          have hd2 := XSeq_div2 0
          have hd4 := XSeq_div4 0
          have hge := XSeq_ge_10000 0
          exact ⟨huI.1, by omega, hvI.2⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          exact ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hfi.1).1,
            Finset.mem_union_right _ hfi.2⟩
      · have hc := hR2 m (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hmI.2⟩, by simp⟩)
        rcases extract_inj_fn hc with ⟨f, hfinj, hfmem⟩
        refine ⟨f, fun _ => ⟨hfinj, ?_, ?_⟩⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          have huI := Finset.mem_Ico.mp hfi.1
          have hvI := Finset.mem_Ico.mp (hT_sub hfi.2.2.1)
          have hd4 := XSeq_div4 0
          exact ⟨by omega, huI.2, hvI.2⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          exact ⟨Finset.mem_union_right _ hfi.2.1, Finset.mem_union_right _ hfi.2.2.1⟩
    · exact ⟨fun _ => 0, fun h => (hm h).elim⟩
  let uList : ℕ → Fin (eSeq 0) → ℕ := fun m => Classical.choose (h_exists_u m)
  refine ⟨{
    A_le := A_le
    B := ∅
    uList := uList
    H_map := fun _ => ∅
    A_sub := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · have hxI := Finset.mem_Ico.mp h1
        exact Finset.mem_Ico.mpr ⟨hxI.1, lt_trans hxI.2 (XSeq_lt_succ 0)⟩
      · have hxI := Finset.mem_Ico.mp (hT_sub h2)
        have hpos := XSeq_pos 0
        exact Finset.mem_Ico.mpr ⟨by omega, hxI.2⟩
    A_dens := by
      rw [hbad_empty, Finset.sdiff_empty] at hDens
      refine le_trans hDens ?_
      exact Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter_right (Finset.subset_union_right : T ⊆ A_le)))
    A_card := by
      have h1 : A_le.card ≤ A_prev.card + T.card := Finset.card_union_le _ _
      have h2 : A_prev.card ≤ XSeq 0 := by rw [Nat.card_Ico]; omega
      have h3 : XSeq 0 ≤ (XSeq 0) ^ 60 := by
        calc XSeq 0 = (XSeq 0) ^ 1 := (pow_one _).symm
          _ ≤ (XSeq 0) ^ 60 := XSeq_pow_le_succ (by decide)
      omega
    B_sub := Finset.empty_subset _
    B_disj := by simp
    u_inj := fun m hm =>
      (Classical.choose_spec (h_exists_u m) (Finset.mem_sdiff.mp hm).1).1
    u_bounds := fun m hm =>
      (Classical.choose_spec (h_exists_u m) (Finset.mem_sdiff.mp hm).1).2.1
    u_mem := fun m hm =>
      (Classical.choose_spec (h_exists_u m) (Finset.mem_sdiff.mp hm).1).2.2
    H_sub := by simp
    H_bounds := by simp
    H_partner := by simp
    H_card := by simp
    H_isol := by simp
  }, rfl⟩

lemma stage_step (n : ℕ) (sd : StageData n) :
    ∃ sd' : StageData (n + 1), StageStepRel sd sd' := by
  let nonCanary : Finset ℕ := TFin n \ sd.B
  let idxSet : Finset (ℕ × ℕ) := nonCanary ×ˢ Finset.range (XSeq n)
  let B_next : Finset ℕ := idxSet.image (fun p => canaryVal n p.1 p.2)
  let H_pair : ℕ × ℕ → Finset ℕ := fun p => hitSet n p.1 (sd.uList p.1) p.2
  let H_next : ℕ → Finset ℕ := fun b =>
    (idxSet.filter (fun p => canaryVal n p.1 p.2 = b)).biUnion H_pair
  let P_next : Finset ℕ :=
    idxSet.biUnion (fun p => (H_pair p).image (fun h => canaryVal n p.1 p.2 - h))
  let F_diff : Finset ℕ :=
    ((B_next ×ˢ P_next).filter (fun q => q.2 + (XSeq (n + 1)) ^ 89 ≤ q.1)).image
      (fun q => q.1 - q.2)
  let F_next : Finset ℕ := B_next ∪ B_next.image (fun b => b / 2) ∪ F_diff
  have hH_next_eq : ∀ p ∈ idxSet, H_next (canaryVal n p.1 p.2) = H_pair p := by
    intro p hp
    have hfilt : idxSet.filter (fun q => canaryVal n q.1 q.2 = canaryVal n p.1 p.2) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, heq⟩
        have hm1 : q.2 < XSeq n := Finset.mem_range.mp (Finset.mem_product.mp hq).2
        have hm2 : p.2 < XSeq n := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        rcases canaryVal_inj hm1 hm2 heq with ⟨h1, h2⟩
        exact Prod.ext h1 h2
      · rintro rfl
        exact ⟨hp, rfl⟩
    dsimp [H_next]
    rw [hfilt, Finset.singleton_biUnion]
  have hH_pair_bounds : ∀ p ∈ idxSet, ∀ h ∈ H_pair p,
      XSeq n / 4 ≤ h ∧ h < XSeq (n + 1) ∧ h ∈ sd.A_le := by
    intro p hp h hh
    have hm : p.1 ∈ TFin n \ sd.B := (Finset.mem_product.mp hp).1
    rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
    have hb := sd.u_bounds p.1 hm i
    have hmem := sd.u_mem p.1 hm i
    unfold hitElem
    cases bitAt p.2 i.val <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact ⟨by omega, hb.2.2, hmem.2⟩
    · exact ⟨hb.1, by omega, hmem.1⟩
  have hB_sub : B_next ⊆ Finset.Ico (5 * (XSeq (n + 2) / 8)) (7 * (XSeq (n + 2) / 8)) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
    have hp1 := Finset.mem_product.mp hp
    exact canaryVal_mem_Ico (Finset.mem_sdiff.mp hp1.1).1 (Finset.mem_range.mp hp1.2)
  have hidx_card : idxSet.card ≤ 2 * XSeq (n + 1) * XSeq n := by
    dsimp [idxSet]
    rw [Finset.card_product, Finset.card_range]
    have hnc : nonCanary.card ≤ 2 * XSeq (n + 1) := by
      have h1 : nonCanary.card ≤ (TFin n).card := Finset.card_le_card Finset.sdiff_subset
      have h2 : (TFin n).card ≤ 3 * (XSeq (n + 1) / 2) := by
        dsimp [TFin]; rw [Nat.card_Ico]; omega
      have hd2 := XSeq_div2 (n + 1)
      omega
    exact Nat.mul_le_mul_right _ hnc
  have hB_card : B_next.card ≤ (XSeq (n + 1)) ^ 2 := by
    have h1 : B_next.card ≤ idxSet.card := Finset.card_image_le
    have h2 : 2 * XSeq n ≤ XSeq (n + 1) := by
      rw [XSeq_succ]
      have hge := XSeq_ge_10000 n
      have hpow : (XSeq n) ^ 2 ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
      nlinarith
    calc B_next.card ≤ 2 * XSeq (n + 1) * XSeq n := le_trans h1 hidx_card
      _ = XSeq (n + 1) * (2 * XSeq n) := by ring
      _ ≤ XSeq (n + 1) * XSeq (n + 1) := Nat.mul_le_mul_left _ h2
      _ = (XSeq (n + 1)) ^ 2 := by ring
  have hP_card : P_next.card ≤ (XSeq (n + 1)) ^ 2 := by
    have h1 : P_next.card ≤ ∑ p ∈ idxSet, ((H_pair p).image (fun h => canaryVal n p.1 p.2 - h)).card :=
      Finset.card_biUnion_le
    have h2 : ∀ p ∈ idxSet, ((H_pair p).image (fun h => canaryVal n p.1 p.2 - h)).card ≤ eSeq n := by
      intro p _
      calc ((H_pair p).image _).card ≤ (H_pair p).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin (eSeq n))).card := Finset.card_image_le
        _ = eSeq n := Fintype.card_fin _
    have h3 : P_next.card ≤ idxSet.card * eSeq n := by
      calc P_next.card ≤ ∑ _p ∈ idxSet, eSeq n := le_trans h1 (Finset.sum_le_sum h2)
        _ = idxSet.card * eSeq n := by rw [Finset.sum_const, smul_eq_mul]
    have h4 : 2 * XSeq n * eSeq n ≤ XSeq (n + 1) := by
      have he : eSeq n ≤ XSeq n := by have := const_eSeq_le_XSeq n; rw [eSeq_succ] at this; omega
      have hge := XSeq_ge_10000 n
      have hpow : (XSeq n) ^ 3 ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
      rw [XSeq_succ]
      calc 2 * XSeq n * eSeq n ≤ 2 * XSeq n * XSeq n := Nat.mul_le_mul_left _ he
        _ ≤ XSeq n * (XSeq n * XSeq n) := by nlinarith
        _ = (XSeq n) ^ 3 := by ring
        _ ≤ (XSeq n) ^ 100 := hpow
    calc P_next.card ≤ (2 * XSeq (n + 1) * XSeq n) * eSeq n :=
          le_trans h3 (Nat.mul_le_mul_right _ hidx_card)
      _ = XSeq (n + 1) * (2 * XSeq n * eSeq n) := by ring
      _ ≤ XSeq (n + 1) * XSeq (n + 1) := Nat.mul_le_mul_left _ h4
      _ = (XSeq (n + 1)) ^ 2 := by ring
  have hF_card : F_next.card ≤ (XSeq (n + 1)) ^ 5 := by
    have h1 : F_next.card ≤ (B_next ∪ B_next.image (fun b => b / 2)).card + F_diff.card :=
      Finset.card_union_le _ _
    have h2 : (B_next ∪ B_next.image (fun b => b / 2)).card ≤
        B_next.card + (B_next.image (fun b => b / 2)).card := Finset.card_union_le _ _
    have h3 : (B_next.image (fun b => b / 2)).card ≤ B_next.card := Finset.card_image_le
    have h4 : F_diff.card ≤ (XSeq (n + 1)) ^ 4 := by
      calc F_diff.card ≤ ((B_next ×ˢ P_next).filter _).card := Finset.card_image_le
        _ ≤ (B_next ×ˢ P_next).card := Finset.card_filter_le _ _
        _ = B_next.card * P_next.card := Finset.card_product _ _
        _ ≤ (XSeq (n + 1)) ^ 2 * (XSeq (n + 1)) ^ 2 := Nat.mul_le_mul hB_card hP_card
        _ = (XSeq (n + 1)) ^ 4 := by ring
    have h24 : (XSeq (n + 1)) ^ 2 ≤ (XSeq (n + 1)) ^ 4 := XSeq_pow_le_succ (by decide)
    have hge := XSeq_ge_10000 (n + 1)
    have h45 : 3 * (XSeq (n + 1)) ^ 4 ≤ (XSeq (n + 1)) ^ 5 := by
      calc 3 * (XSeq (n + 1)) ^ 4 ≤ XSeq (n + 1) * (XSeq (n + 1)) ^ 4 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (XSeq (n + 1)) ^ 5 := (pow_succ' _ _).symm
    omega
  have hF_lo : ∀ x ∈ F_next, (XSeq (n + 1)) ^ 89 ≤ x := by
    intro x hx
    have h90_le : 16 * (XSeq (n + 1)) ^ 89 ≤ XSeq (n + 2) := by
      rw [XSeq_succ (n + 1)]
      have hge := XSeq_ge_10000 (n + 1)
      have hpow : (XSeq (n + 1)) ^ 90 ≤ (XSeq (n + 1)) ^ 100 := XSeq_pow_le_succ (by decide)
      calc 16 * (XSeq (n + 1)) ^ 89 ≤ XSeq (n + 1) * (XSeq (n + 1)) ^ 89 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (XSeq (n + 1)) ^ 90 := (pow_succ' _ _).symm
        _ ≤ (XSeq (n + 1)) ^ 100 := hpow
    have hd8 := XSeq_div8 (n + 2)
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have hbI := Finset.mem_Ico.mp (hB_sub h1)
        omega
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
        have hbI := Finset.mem_Ico.mp (hB_sub hb)
        omega
    · rcases Finset.mem_image.mp h3 with ⟨q, hq, rfl⟩
      have hqf := (Finset.mem_filter.mp hq).2
      omega
  have hBhalf : ∀ b ∈ B_next, b / 2 ∈ F_next := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
  rcases stage_prob_exists (n + 1) sd.A_le B_next F_next sd.A_sub sd.A_dens
      hB_sub hB_card hF_card hF_lo hBhalf with ⟨T, hTU, hR1, hR2, hDens, hTcard⟩
  let T_clean := T \ badSet sd.A_le B_next T
  let A_next := sd.A_le ∪ (T_clean ∪ P_next)
  have hX1_lt_90 : XSeq (n + 1) < (XSeq (n + 1)) ^ 90 := by
    have hge := XSeq_ge_10000 (n + 1)
    have h2 : (XSeq (n + 1)) ^ 2 ≤ (XSeq (n + 1)) ^ 90 := XSeq_pow_le_succ (by decide)
    nlinarith
  have h89_le_90 : (XSeq (n + 1)) ^ 89 ≤ (XSeq (n + 1)) ^ 90 := XSeq_pow_le_succ (by decide)
  have h16_X1_le_X2 : 16 * XSeq (n + 1) ≤ XSeq (n + 2) := by
    rw [XSeq_succ (n + 1)]
    have hge := XSeq_ge_10000 (n + 1)
    have h2 : (XSeq (n + 1)) ^ 2 ≤ (XSeq (n + 1)) ^ 100 := XSeq_pow_le_succ (by decide)
    nlinarith
  have hP_range : ∀ p ∈ P_next, XSeq (n + 1) ≤ p ∧ p < XSeq (n + 2) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
    rcases Finset.mem_image.mp hpq with ⟨h, hh, rfl⟩
    have hbI := Finset.mem_Ico.mp (hB_sub (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    have hh_lt := (hH_pair_bounds q hq h hh).2.1
    have hd8 := XSeq_div8 (n + 2)
    omega
  have hT_range : ∀ t ∈ T, XSeq (n + 1) ≤ t ∧ t < XSeq (n + 2) := fun t ht =>
    Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hTU ht)).1
  have hT_not_F : ∀ t ∈ T, t ∉ F_next := fun t ht =>
    (Finset.mem_sdiff.mp (hTU ht)).2
  have hB_spacing : ∀ b₁ ∈ B_next, ∀ b₂ ∈ B_next, b₁ < b₂ →
      b₁ + (XSeq (n + 1)) ^ 90 ≤ b₂ := by
    intro b₁ hb₁ b₂ hb₂ hlt
    rcases Finset.mem_image.mp hb₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨p₂, _, rfl⟩
    exact canaryVal_spacing hlt
  have h_exists_u : ∀ m : ℕ, ∃ f : Fin (eSeq (n + 1)) → ℕ,
      m ∈ TFin (n + 1) \ B_next →
        Function.Injective f ∧
        (∀ i, XSeq (n + 1) / 4 ≤ f i ∧ f i < m / 2 ∧ m - f i < XSeq (n + 2)) ∧
        (∀ i, f i ∈ A_next ∧ m - f i ∈ A_next) := by
    intro m
    by_cases hm : m ∈ TFin (n + 1) \ B_next
    · have hmI := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hm).1
      have hmB := (Finset.mem_sdiff.mp hm).2
      by_cases hlt : m < 3 * XSeq (n + 1)
      · have hc := hR1 m (Finset.mem_Ico.mpr ⟨hmI.1, hlt⟩)
        rcases extract_inj_fn hc with ⟨f, hfinj, hfmem⟩
        refine ⟨f, fun _ => ⟨hfinj, ?_, ?_⟩⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp hfi.1).2
          have hvI := hT_range (m - f i) hfi.2
          have hd2 := XSeq_div2 (n + 1)
          have hd4 := XSeq_div4 (n + 1)
          have hge := XSeq_ge_10000 (n + 1)
          exact ⟨huI.1, by omega, hvI.2⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          have hnot_bad : m - f i ∉ badSet sd.A_le B_next T := by
            intro hbad
            rcases (Finset.mem_filter.mp hbad).2 with ⟨b, hb, hge_b, _, _⟩
            have hbI := Finset.mem_Ico.mp (hB_sub hb)
            have hd8 := XSeq_div8 (n + 2)
            omega
          exact ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hfi.1).1,
            Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hfi.2, hnot_bad⟩))⟩
      · have hc := hR2 m (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hmI.2⟩, hmB⟩)
        rcases extract_inj_fn hc with ⟨f, hfinj, hfmem⟩
        refine ⟨f, fun _ => ⟨hfinj, ?_, ?_⟩⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          have huI := Finset.mem_Ico.mp hfi.1
          have hvI := hT_range (m - f i) hfi.2.2.1
          have hd4 := XSeq_div4 (n + 1)
          exact ⟨by omega, huI.2, hvI.2⟩
        · intro i
          have hfi := Finset.mem_filter.mp (hfmem i)
          exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hfi.2.1, hfi.2.2.2.1⟩)),
            Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hfi.2.2.1, hfi.2.2.2.2⟩))⟩
    · exact ⟨fun _ => 0, fun h => (hm h).elim⟩
  let uList : ℕ → Fin (eSeq (n + 1)) → ℕ := fun m => Classical.choose (h_exists_u m)
  refine ⟨{
    A_le := A_next
    B := B_next
    uList := uList
    H_map := H_next
    A_sub := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h23
      · have hxI := Finset.mem_Ico.mp (sd.A_sub h1)
        exact Finset.mem_Ico.mpr ⟨hxI.1, lt_trans hxI.2 (XSeq_lt_succ (n + 1))⟩
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · have hxI := hT_range x (Finset.mem_sdiff.mp h2).1
          have hpos := XSeq_pos (n + 1)
          exact Finset.mem_Ico.mpr ⟨by omega, hxI.2⟩
        · have hxI := hP_range x h3
          have hpos := XSeq_pos (n + 1)
          exact Finset.mem_Ico.mpr ⟨by omega, hxI.2⟩
    A_dens := by
      refine le_trans hDens ?_
      have hsub : T_clean ⊆ A_next :=
        Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hsub))
    A_card := by
      have h1 : A_next.card ≤ sd.A_le.card + (T_clean ∪ P_next).card := Finset.card_union_le _ _
      have h2 : (T_clean ∪ P_next).card ≤ T_clean.card + P_next.card := Finset.card_union_le _ _
      have h3 : T_clean.card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
      have hA_le_X1 : sd.A_le.card ≤ (XSeq (n + 1)) ^ 60 := by
        have hprev := sd.A_card
        have hge := XSeq_ge_10000 n
        have h61 : (XSeq n) ^ 61 ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
        have hX1 : 3 * (XSeq n) ^ 60 ≤ XSeq (n + 1) := by
          rw [XSeq_succ]
          calc 3 * (XSeq n) ^ 60 ≤ XSeq n * (XSeq n) ^ 60 := Nat.mul_le_mul_right _ (by omega)
            _ = (XSeq n) ^ 61 := (pow_succ' _ _).symm
            _ ≤ (XSeq n) ^ 100 := h61
        have hX1p : XSeq (n + 1) ≤ (XSeq (n + 1)) ^ 60 := by
          calc XSeq (n + 1) = (XSeq (n + 1)) ^ 1 := (pow_one _).symm
            _ ≤ (XSeq (n + 1)) ^ 60 := XSeq_pow_le_succ (by decide)
        omega
      have hP_le60 : P_next.card ≤ (XSeq (n + 1)) ^ 60 :=
        le_trans hP_card (XSeq_pow_le_succ (by decide))
      omega
    B_sub := hB_sub
    B_disj := by
      intro b hb hbA
      have hbI := Finset.mem_Ico.mp (hB_sub hb)
      have hd8 := XSeq_div8 (n + 2)
      rcases Finset.mem_union.mp hbA with h1 | h23
      · have hxI := Finset.mem_Ico.mp (sd.A_sub h1)
        omega
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · have hbF : b ∈ F_next := Finset.mem_union_left _ (Finset.mem_union_left _ hb)
          exact hT_not_F b (Finset.mem_sdiff.mp h2).1 hbF
        · rcases Finset.mem_biUnion.mp h3 with ⟨q, hq, hbq⟩
          rcases Finset.mem_image.mp hbq with ⟨h, hh, hsub_eq⟩
          have hb' : canaryVal n q.1 q.2 ∈ B_next := Finset.mem_image.mpr ⟨q, hq, rfl⟩
          have hh_b := hH_pair_bounds q hq h hh
          have hd4 := XSeq_div4 n
          have hge_n := XSeq_ge_10000 n
          have hh_pos : 1 ≤ h := by omega
          by_cases hlt : b < canaryVal n q.1 q.2
          · have hsp := hB_spacing b hb (canaryVal n q.1 q.2) hb' hlt
            omega
          · omega
    u_inj := fun m hm => (Classical.choose_spec (h_exists_u m) hm).1
    u_bounds := fun m hm => (Classical.choose_spec (h_exists_u m) hm).2.1
    u_mem := fun m hm => (Classical.choose_spec (h_exists_u m) hm).2.2
    H_sub := by
      intro b hb h hh
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      rw [hH_next_eq p hp] at hh
      exact Finset.mem_union_left _ (hH_pair_bounds p hp h hh).2.2
    H_bounds := by
      intro b hb h hh
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      rw [hH_next_eq p hp] at hh
      have hhb := hH_pair_bounds p hp h hh
      simpa using ⟨hhb.1, hhb.2.1⟩
    H_partner := by
      intro b hb h hh
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      rw [hH_next_eq p hp] at hh
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩))
    H_card := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      rw [hH_next_eq p hp]
      have hm : p.1 ∈ TFin n \ sd.B := (Finset.mem_product.mp hp).1
      have hcard := hitSet_card (n := n) (mask := p.2) (sd.u_inj p.1 hm)
        (fun i => (sd.u_bounds p.1 hm i).2.1)
      simpa using le_of_eq hcard.symm
    H_isol := by
      intro b hb a ha c hc hab
      have hbI := Finset.mem_Ico.mp (hB_sub hb)
      have hd8 := XSeq_div8 (n + 2)
      -- Helper for symmetric A_le vs P_next case
      have hAP : ∀ x ∈ sd.A_le, ∀ y ∈ P_next, x + y = b → x ∈ H_next b := by
        intro x hx y hy hxy
        have hxI := Finset.mem_Ico.mp (sd.A_sub hx)
        rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hyq⟩
        rcases Finset.mem_image.mp hyq with ⟨h, hh, rfl⟩
        have hb' : canaryVal n q.1 q.2 ∈ B_next := Finset.mem_image.mpr ⟨q, hq, rfl⟩
        have hb'I := Finset.mem_Ico.mp (hB_sub hb')
        have hh_lt := (hH_pair_bounds q hq h hh).2.1
        have hbeq : canaryVal n q.1 q.2 = b := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hsp := hB_spacing _ hb' b hb hlt
            omega
          · have hsp := hB_spacing b hb _ hb' hgt
            omega
        have hxh : x = h := by omega
        rw [← hbeq, hH_next_eq q hq, hxh]
        exact hh
      -- Helper for symmetric T_clean vs P_next contradiction
      have hTP : ∀ x ∈ T_clean, ∀ y ∈ P_next, x + y = b → False := by
        intro x hx y hy hxy
        have hxT := (Finset.mem_sdiff.mp hx).1
        have hxR := hT_range x hxT
        have hxF := hT_not_F x hxT
        rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hyq⟩
        rcases Finset.mem_image.mp hyq with ⟨h, hh, hyeq⟩
        have hb' : canaryVal n q.1 q.2 ∈ B_next := Finset.mem_image.mpr ⟨q, hq, rfl⟩
        have hb'I := Finset.mem_Ico.mp (hB_sub hb')
        have hh_lt := (hH_pair_bounds q hq h hh).2.1
        by_cases hlt : canaryVal n q.1 q.2 < b
        · have hsp := hB_spacing _ hb' b hb hlt
          have hmemF : x ∈ F_diff := by
            rw [Finset.mem_image]
            refine ⟨(b, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hy⟩, by omega⟩, by omega⟩
          exact hxF (Finset.mem_union_right _ hmemF)
        · by_cases heq : canaryVal n q.1 q.2 = b
          · omega
          · have hgt : b < canaryVal n q.1 q.2 := by omega
            have hsp := hB_spacing b hb _ hb' hgt
            omega
      -- Helper for symmetric A_le vs T_clean contradiction
      have hAT : ∀ x ∈ sd.A_le, ∀ y ∈ T_clean, x + y = b → False := by
        intro x hx y hy hxy
        have hxI := Finset.mem_Ico.mp (sd.A_sub hx)
        have hyS := Finset.mem_sdiff.mp hy
        have hbad : y ∈ badSet sd.A_le B_next T := by
          refine Finset.mem_filter.mpr ⟨hyS.1, b, hb, by omega, by omega, ?_⟩
          rw [show b - y = x by omega]
          exact Finset.mem_union_left _ hx
        exact hyS.2 hbad
      rcases Finset.mem_union.mp ha with ha1 | ha23 <;>
        rcases Finset.mem_union.mp hc with hc1 | hc23
      · have haI := Finset.mem_Ico.mp (sd.A_sub ha1)
        have hcI := Finset.mem_Ico.mp (sd.A_sub hc1)
        omega
      · rcases Finset.mem_union.mp hc23 with hc2 | hc3
        · exact (hAT a ha1 c hc2 hab).elim
        · exact Or.inl (hAP a ha1 c hc3 hab)
      · rcases Finset.mem_union.mp ha23 with ha2 | ha3
        · exact (hAT c hc1 a ha2 (by omega)).elim
        · exact Or.inr (hAP c hc1 a ha3 (by omega))
      · rcases Finset.mem_union.mp ha23 with ha2 | ha3 <;>
          rcases Finset.mem_union.mp hc23 with hc2 | hc3
        · have haS := Finset.mem_sdiff.mp ha2
          have hcS := Finset.mem_sdiff.mp hc2
          have haR := hT_range a haS.1
          have hcR := hT_range c hcS.1
          have hpos := XSeq_pos (n + 1)
          by_cases hle : a ≤ c
          · have hbad : c ∈ badSet sd.A_le B_next T := by
              refine Finset.mem_filter.mpr ⟨hcS.1, b, hb, by omega, by omega, ?_⟩
              rw [show b - c = a by omega]
              exact Finset.mem_union_right _ haS.1
            exact (hcS.2 hbad).elim
          · have hbad : a ∈ badSet sd.A_le B_next T := by
              refine Finset.mem_filter.mpr ⟨haS.1, b, hb, by omega, by omega, ?_⟩
              rw [show b - a = c by omega]
              exact Finset.mem_union_right _ hcS.1
            exact (haS.2 hbad).elim
        · exact (hTP a ha2 c hc3 hab).elim
        · exact (hTP c hc2 a ha3 (by omega)).elim
        · rcases Finset.mem_biUnion.mp ha3 with ⟨q₁, hq₁, haq₁⟩
          rcases Finset.mem_image.mp haq₁ with ⟨h₁, hh₁, rfl⟩
          rcases Finset.mem_biUnion.mp hc3 with ⟨q₂, hq₂, hcq₂⟩
          rcases Finset.mem_image.mp hcq₂ with ⟨h₂, hh₂, rfl⟩
          have hb₁ := Finset.mem_Ico.mp (hB_sub (Finset.mem_image.mpr ⟨q₁, hq₁, rfl⟩))
          have hb₂ := Finset.mem_Ico.mp (hB_sub (Finset.mem_image.mpr ⟨q₂, hq₂, rfl⟩))
          have hh₁_lt := (hH_pair_bounds q₁ hq₁ h₁ hh₁).2.1
          have hh₂_lt := (hH_pair_bounds q₂ hq₂ h₂ hh₂).2.1
          omega
  }, ?_⟩
  refine ⟨Finset.subset_union_left, ?_, ?_⟩
  · intro x hx hxlt
    rcases Finset.mem_union.mp hx with h1 | h23
    · exact h1
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · have := hT_range x (Finset.mem_sdiff.mp h2).1; omega
      · have := hP_range x h3; omega
  · intro m hm mask hmask
    have hp : (m, mask) ∈ idxSet := Finset.mem_product.mpr ⟨hm, Finset.mem_range.mpr hmask⟩
    exact ⟨Finset.mem_image.mpr ⟨(m, mask), hp, rfl⟩, hH_next_eq (m, mask) hp⟩

noncomputable def stage : (n : ℕ) → StageData n
  | 0 => Classical.choose stage_zero
  | n + 1 => Classical.choose (stage_step n (stage n))

lemma stage_zero_B : (stage 0).B = ∅ :=
  Classical.choose_spec stage_zero

lemma stage_succ_rel (n : ℕ) : StageStepRel (stage n) (stage (n + 1)) :=
  Classical.choose_spec (stage_step n (stage n))

end Section3B_DeterministicStages

section Section4_Assembly

def S_set : Set ℕ := {x | ∃ n, x ∈ (stage n).A_le}

lemma stage_A_mono {m n : ℕ} (hmn : m ≤ n) : (stage m).A_le ⊆ (stage n).A_le := by
  induction n, hmn using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih => exact Finset.Subset.trans ih (stage_succ_rel k).1

lemma stage_A_back {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ (stage n).A_le)
    (hlt : x < XSeq (m + 1)) : x ∈ (stage m).A_le := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ k hmk ih =>
    have hlt' : x < XSeq (k + 1) := lt_of_lt_of_le hlt (XSeq_mono (Nat.succ_le_succ hmk))
    exact ih ((stage_succ_rel k).2.1 x hx hlt')

lemma mem_S_iff_stage (n x : ℕ) (hx : x < XSeq (n + 1)) :
    x ∈ S_set ↔ x ∈ (stage n).A_le := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkn : k ≤ n
    · exact stage_A_mono hkn hk
    · exact stage_A_back (by omega) hk hx
  · intro h
    exact ⟨n, h⟩

lemma exists_stage_TFin {m : ℕ} (hm : 3 * (XSeq 0 / 2) ≤ m) : ∃ n, m ∈ TFin n := by
  have hex : ∃ k, m < 3 * (XSeq (k + 1) / 2) := by
    refine ⟨m, ?_⟩
    have h1 := XSeq_gt_self (m + 1)
    have hd2 := XSeq_div2 (m + 1)
    omega
  let k := Nat.find hex
  have hk_lt : m < 3 * (XSeq (k + 1) / 2) := Nat.find_spec hex
  by_cases hk0 : k = 0
  · refine ⟨0, Finset.mem_Ico.mpr ⟨hm, ?_⟩⟩
    rwa [hk0] at hk_lt
  · have hprev : ¬ (m < 3 * (XSeq ((k - 1) + 1) / 2)) :=
      Nat.find_min hex (by omega : k - 1 < k)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hprev
    exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, hk_lt⟩⟩

lemma real_log_le_of_lt_two_pow {m k : ℕ} (hm : 0 < m) (hle : m ≤ 2 ^ k) :
    Real.log (m : ℝ) ≤ (k : ℝ) := by
  have h1 : (m : ℝ) ≤ Real.exp (k : ℝ) := by
    calc (m : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (2 : ℝ) ^ k := by push_cast; rfl
      _ ≤ Real.exp (k : ℝ) := two_pow_le_exp k
  have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ)) h1
  rwa [Real.log_exp] at h2

lemma S_log_bound :
    ∀ᶠ m : ℕ in atTop, (1 / 20000 : ℝ) * Real.log m ≤ ((reps 2 S_set m).ncard : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨3 * (XSeq 0 / 2), fun m hm => ?_⟩
  have hm_pos : 0 < m := by have := XSeq_ge_10000 0; omega
  rcases exists_stage_TFin hm with ⟨n, hmT⟩
  have hfin := reps_finite 2 S_set m
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_cases hmB : m ∈ (stage n).B
  · have hn_ne0 : n ≠ 0 := by
      intro h0
      subst h0
      rw [stage_zero_B] at hmB
      exact Finset.notMem_empty m hmB
    let H := (stage n).H_map m
    let g : ℕ → Multiset ℕ := fun h => {h, m - h}
    have hsub : H.image g ⊆ hfin.toFinset := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨h, hh, rfl⟩
      rw [Set.Finite.mem_toFinset]
      have hhb := (stage n).H_bounds m hmB h hh
      have hbI := Finset.mem_Ico.mp ((stage n).B_sub hmB)
      have h16 : 16 * XSeq n ≤ XSeq (n + 1) := by
        rw [XSeq_succ]
        have hge := XSeq_ge_10000 n
        have h2 : (XSeq n) ^ 2 ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
        nlinarith
      have hd8 := XSeq_div8 (n + 1)
      refine ⟨by simp [g], ?_, ?_⟩
      · intro a ha
        simp [g] at ha
        rcases ha with rfl | rfl
        · exact ⟨n, (stage n).H_sub m hmB hh⟩
        · exact ⟨n, (stage n).H_partner m hmB h hh⟩
      · simp only [g, Multiset.sum_pair]
        omega
    have hinj : Set.InjOn g (H : Set ℕ) := by
      intro h₁ hh₁ h₂ hh₂ heq
      dsimp only [g] at heq
      have hmem : h₁ ∈ ({h₂, m - h₂} : Multiset ℕ) := by
        rw [← heq]; simp
      simp at hmem
      rcases hmem with rfl | hne
      · rfl
      · have hb1 := (stage n).H_bounds m hmB h₁ (Finset.mem_coe.mp hh₁)
        have hb2 := (stage n).H_bounds m hmB h₂ (Finset.mem_coe.mp hh₂)
        have hbI := Finset.mem_Ico.mp ((stage n).B_sub hmB)
        have h16 : 16 * XSeq n ≤ XSeq (n + 1) := by
          rw [XSeq_succ]
          have hge := XSeq_ge_10000 n
          have h2 : (XSeq n) ^ 2 ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
          nlinarith
        have hd8 := XSeq_div8 (n + 1)
        omega
    have hcard_ge : eSeq (n - 1) ≤ hfin.toFinset.card := by
      calc eSeq (n - 1) ≤ H.card := (stage n).H_card m hmB
        _ = (H.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
    have hm_le : m ≤ 2 ^ (eSeq (n + 1)) := by
      have hbI := Finset.mem_Ico.mp ((stage n).B_sub hmB)
      have hd8 := XSeq_div8 (n + 1)
      change m ≤ XSeq (n + 1)
      omega
    have hlog := real_log_le_of_lt_two_pow hm_pos hm_le
    have heq_e : eSeq (n + 1) = 10000 * eSeq (n - 1) := by
      have hnp : n + 1 = (n - 1) + 2 := by omega
      rw [hnp, eSeq_succ, eSeq_succ]
      ring
    have hcast_e : (eSeq (n + 1) : ℝ) = 10000 * (eSeq (n - 1) : ℝ) := by
      exact_mod_cast heq_e
    have hcast_c : (eSeq (n - 1) : ℝ) ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast hcard_ge
    linarith
  · have hm_nc : m ∈ TFin n \ (stage n).B := Finset.mem_sdiff.mpr ⟨hmT, hmB⟩
    let u := (stage n).uList m
    let f : Fin (eSeq n) → Multiset ℕ := fun i => {u i, m - u i}
    have hsub : Finset.univ.image f ⊆ hfin.toFinset := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩
      rw [Set.Finite.mem_toFinset]
      have hb : XSeq n / 4 ≤ u i ∧ u i < m / 2 ∧ m - u i < XSeq (n + 1) :=
        (stage n).u_bounds m hm_nc i
      have hmem := (stage n).u_mem m hm_nc i
      refine ⟨by simp [f], ?_, ?_⟩
      · intro a ha
        simp [f] at ha
        rcases ha with rfl | rfl
        · exact ⟨n, hmem.1⟩
        · exact ⟨n, hmem.2⟩
      · simp only [f, Multiset.sum_pair]
        omega
    have hinj : Function.Injective f := by
      intro i j heq
      dsimp only [f] at heq
      have hmem : u i ∈ ({u j, m - u j} : Multiset ℕ) := by
        rw [← heq]; simp
      simp at hmem
      rcases hmem with hu | hne
      · exact (stage n).u_inj m hm_nc hu
      · have hi : XSeq n / 4 ≤ u i ∧ u i < m / 2 ∧ m - u i < XSeq (n + 1) :=
          (stage n).u_bounds m hm_nc i
        have hj : XSeq n / 4 ≤ u j ∧ u j < m / 2 ∧ m - u j < XSeq (n + 1) :=
          (stage n).u_bounds m hm_nc j
        omega
    have hcard_ge : eSeq n ≤ hfin.toFinset.card := by
      calc eSeq n = (Finset.univ : Finset (Fin (eSeq n))).card := (Fintype.card_fin _).symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
    have hm_le : m ≤ 2 ^ (eSeq (n + 1) + 1) := by
      have hmI := Finset.mem_Ico.mp hmT
      have hd2 := XSeq_div2 (n + 1)
      rw [pow_succ']
      change m ≤ 2 * XSeq (n + 1)
      omega
    have hlog := real_log_le_of_lt_two_pow hm_pos hm_le
    have he1 : eSeq (n + 1) + 1 ≤ 20000 * eSeq n := by
      rw [eSeq_succ]
      have := eSeq_ge n
      omega
    have hcast_e : ((eSeq (n + 1) + 1 : ℕ) : ℝ) ≤ 20000 * (eSeq n : ℝ) := by exact_mod_cast he1
    have hcast_c : (eSeq n : ℝ) ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast hcard_ge
    linarith

lemma S_sparse :
    ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ (S_set ∩ Set.Iio X).ncard * 3 + N < X := by
  intro N
  refine ⟨XSeq (N + 1), ?_, ?_⟩
  · exact le_of_lt (lt_trans (XSeq_gt_self N) (XSeq_lt_succ N))
  · have heq : S_set ∩ Set.Iio (XSeq (N + 1)) = ((stage N).A_le : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe]
      constructor
      · rintro ⟨hxS, hxlt⟩
        exact (mem_S_iff_stage N x hxlt).mp hxS
      · intro hxA
        have hxlt := (Finset.mem_Ico.mp ((stage N).A_sub hxA)).2
        exact ⟨(mem_S_iff_stage N x hxlt).mpr hxA, hxlt⟩
    rw [heq, Set.ncard_coe_finset]
    have hcard := (stage N).A_card
    have hN : N < XSeq N := XSeq_gt_self N
    have hX_le60 : XSeq N ≤ (XSeq N) ^ 60 := by
      calc XSeq N = (XSeq N) ^ 1 := (pow_one _).symm
        _ ≤ (XSeq N) ^ 60 := XSeq_pow_le_succ (by decide)
    have hge := XSeq_ge_10000 N
    have h61 : (XSeq N) ^ 61 ≤ (XSeq N) ^ 100 := XSeq_pow_le_succ (by decide)
    have h10 : 10 * (XSeq N) ^ 60 < XSeq (N + 1) := by
      rw [XSeq_succ]
      calc 10 * (XSeq N) ^ 60 < XSeq N * (XSeq N) ^ 60 :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (XSeq_pos N))
        _ = (XSeq N) ^ 61 := (pow_succ' _ _).symm
        _ ≤ (XSeq N) ^ 100 := h61
    omega

lemma reps2_eq_pair {D : Set ℕ} {b : ℕ} (hb0 : 0 < b) (hbD : b ∉ D)
    {W : Multiset ℕ} (hW : W ∈ reps 2 D b) :
    ∃ a c : ℕ, a ∈ D ∧ c ∈ D ∧ a + c = b := by
  rcases hW with ⟨hcard, hmem, hsum⟩
  have hlen : W.toList.length = 2 := by
    have h1 : W.toList.length = W.card := Multiset.length_toList W
    have hne0 : W.card ≠ 0 := by
      intro h0
      rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hsum
      omega
    have hne1 : W.card ≠ 1 := by
      intro h1
      rcases Multiset.card_eq_one.mp h1 with ⟨y, rfl⟩
      rw [Multiset.sum_singleton] at hsum
      exact hbD (hsum ▸ hmem y (Multiset.mem_singleton_self y))
    omega
  rcases List.length_eq_two.mp hlen with ⟨a, c, hlist⟩
  have hW_eq : W = {a, c} := by
    have hcoe := (Multiset.coe_toList W).symm
    rw [hlist] at hcoe
    exact hcoe
  rw [hW_eq] at hmem hsum
  refine ⟨a, c, hmem a (by simp), hmem c (by simp), ?_⟩
  simpa using hsum

lemma S_no_minimal :
    ∀ B₀ ⊆ S_set, basis 2 B₀ → ∃ x ∈ B₀, basis 2 (B₀ \ {x}) := by
  intro D hDS hD_basis
  rw [basis, Filter.eventually_atTop] at hD_basis
  rcases hD_basis with ⟨N₁, hN₁⟩
  -- D is nonempty since it represents max 1 N₁
  rcases hN₁ (max 1 N₁) (le_max_right 1 N₁) with ⟨W₀, hW₀c, hW₀m, hW₀s⟩
  have hW₀_ne : W₀ ≠ 0 := by
    intro h0
    rw [h0, Multiset.sum_zero] at hW₀s
    have : 1 ≤ max 1 N₁ := le_max_left 1 N₁
    omega
  rcases Multiset.exists_mem_of_ne_zero hW₀_ne with ⟨x, hxW₀⟩
  have hxD : x ∈ D := hW₀m x hxW₀
  refine ⟨x, hxD, ?_⟩
  rw [basis, Filter.eventually_atTop]
  let k₀ := max N₁ (4 * x + 4)
  let n₁ := k₀ + 1
  have hx_lt_n1 : x < XSeq k₀ / 4 := by
    have h1 := XSeq_gt_self k₀
    have hd4 := XSeq_div4 k₀
    have hk : 4 * x + 4 ≤ k₀ := le_max_right _ _
    omega
  have hN1_le_n1 : N₁ ≤ 3 * (XSeq n₁ / 2) := by
    have h1 : N₁ ≤ k₀ := le_max_left _ _
    have h2 : k₀ < XSeq n₁ := lt_trans (XSeq_gt_self k₀) (XSeq_lt_succ k₀)
    have hd2 := XSeq_div2 n₁
    omega
  refine ⟨3 * (XSeq n₁ / 2), fun m hm => ?_⟩
  have hm0 : 3 * (XSeq 0 / 2) ≤ m := by
    have hX0 := XSeq_mono (Nat.zero_le n₁)
    have hd2_0 := XSeq_div2 0
    have hd2_1 := XSeq_div2 n₁
    omega
  rcases exists_stage_TFin hm0 with ⟨n, hmT⟩
  have hn_ge : n₁ ≤ n := by
    by_contra hlt
    have hle : n + 1 ≤ n₁ := by omega
    have hXm := XSeq_mono hle
    have hmI := Finset.mem_Ico.mp hmT
    have hd2_a := XSeq_div2 (n + 1)
    have hd2_b := XSeq_div2 n₁
    omega
  have hx_lt_prev : x < XSeq (n - 1) / 4 := by
    have hXm := XSeq_mono (show k₀ ≤ n - 1 by omega)
    have hd4_a := XSeq_div4 k₀
    have hd4_b := XSeq_div4 (n - 1)
    omega
  by_cases hmB : m ∈ (stage n).B
  · have hm_ge_N1 : N₁ ≤ m := le_trans hN1_le_n1 hm
    rcases hN₁ m hm_ge_N1 with ⟨W, hW⟩
    have hm_pos : 0 < m := by
      have := (Finset.mem_Ico.mp hmT).1
      have := XSeq_ge_10000 n
      have := XSeq_div2 n
      omega
    have hm_lt_X : m < XSeq (n + 1) := by
      have hbI := Finset.mem_Ico.mp ((stage n).B_sub hmB)
      have hd8 := XSeq_div8 (n + 1)
      omega
    have hm_notD : m ∉ D := fun hmD =>
      (stage n).B_disj m hmB ((mem_S_iff_stage n m hm_lt_X).mp (hDS hmD))
    rcases reps2_eq_pair hm_pos hm_notD hW with ⟨a, c, haD, hcD, hac⟩
    have haA : a ∈ (stage n).A_le := (mem_S_iff_stage n a (by omega)).mp (hDS haD)
    have hcA : c ∈ (stage n).A_le := (mem_S_iff_stage n c (by omega)).mp (hDS hcD)
    have hisol := (stage n).H_isol m hmB a haA c hcA hac
    have hbI := Finset.mem_Ico.mp ((stage n).B_sub hmB)
    have hd8 := XSeq_div8 (n + 1)
    have hd4 := XSeq_div4 (n - 1)
    have h16 : 16 * XSeq n ≤ XSeq (n + 1) := by
      rw [XSeq_succ]
      have hge := XSeq_ge_10000 n
      have h2 : (XSeq n) ^ 2 ≤ (XSeq n) ^ 100 := XSeq_pow_le_succ (by decide)
      nlinarith
    have hXprev_le : XSeq (n - 1) ≤ XSeq n := XSeq_mono (Nat.sub_le n 1)
    have hne_ac : a ≠ x ∧ c ≠ x := by
      rcases hisol with haH | hcH
      · have hhb := (stage n).H_bounds m hmB a haH
        exact ⟨by omega, by omega⟩
      · have hhb := (stage n).H_bounds m hmB c hcH
        exact ⟨by omega, by omega⟩
    refine ⟨{a, c}, by simp, ?_, by simpa using hac⟩
    intro y hy
    simp at hy
    rcases hy with rfl | rfl
    · exact ⟨haD, hne_ac.1⟩
    · exact ⟨hcD, hne_ac.2⟩
  · have hm_nc : m ∈ TFin n \ (stage n).B := Finset.mem_sdiff.mpr ⟨hmT, hmB⟩
    let u := (stage n).uList m
    by_cases hpair : ∃ i : Fin (eSeq n), u i ∈ D ∧ m - u i ∈ D
    · rcases hpair with ⟨i, hui, hvi⟩
      have hb : XSeq n / 4 ≤ u i ∧ u i < m / 2 ∧ m - u i < XSeq (n + 1) :=
        (stage n).u_bounds m hm_nc i
      have hXprev_le : XSeq (n - 1) ≤ XSeq n := XSeq_mono (Nat.sub_le n 1)
      have hd4_a := XSeq_div4 (n - 1)
      have hd4_b := XSeq_div4 n
      have hne_u : u i ≠ x := by omega
      have hne_v : m - u i ≠ x := by omega
      refine ⟨{u i, m - u i}, by simp, ?_, ?_⟩
      · intro y hy
        simp at hy
        rcases hy with rfl | rfl
        · exact ⟨hui, hne_u⟩
        · exact ⟨hvi, hne_v⟩
      · simp only [Multiset.sum_pair]; omega
    · exfalso
      let P : Fin (eSeq n) → Prop := fun i => u i ∉ D
      let mask := bitMask P
      rcases bitAt_bitMask P with ⟨hmask_lt, hmask_bit⟩
      have hmask_lt' : mask < XSeq n := hmask_lt
      let b_star := canaryVal n m mask
      have hrel := (stage_succ_rel n).2.2 m hm_nc mask hmask_lt'
      have hb_mem : b_star ∈ (stage (n + 1)).B := hrel.1
      have hb_H : (stage (n + 1)).H_map b_star = hitSet n m u mask := hrel.2
      have hH_disj : ∀ h ∈ hitSet n m u mask, h ∉ D := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
        unfold hitElem
        dsimp only [mask]
        rw [hmask_bit i]
        by_cases hPi : P i
        · simp only [hPi, decide_true, ↓reduceIte]
          exact hPi
        · simp only [hPi, decide_false, Bool.false_eq_true, ↓reduceIte]
          intro hmv
          have hui : u i ∈ D := by
            dsimp [P] at hPi
            by_contra hnu
            exact hPi hnu
          exact hpair ⟨i, hui, hmv⟩
      have hbI : 5 * (XSeq (n + 2) / 8) ≤ b_star ∧ b_star < 7 * (XSeq (n + 2) / 8) :=
        Finset.mem_Ico.mp ((stage (n + 1)).B_sub hb_mem)
      have hd8 := XSeq_div8 (n + 2)
      have hb_ge_N1 : N₁ ≤ b_star := by
        have hX_le : XSeq n₁ ≤ XSeq (n + 1) := XSeq_mono (by omega)
        have h16 : 16 * XSeq (n + 1) ≤ XSeq (n + 2) := by
          rw [XSeq_succ (n + 1)]
          have hge := XSeq_ge_10000 (n + 1)
          have h2 : (XSeq (n + 1)) ^ 2 ≤ (XSeq (n + 1)) ^ 100 := XSeq_pow_le_succ (by decide)
          nlinarith
        have hd2 := XSeq_div2 n₁
        omega
      rcases hN₁ b_star hb_ge_N1 with ⟨W, hW⟩
      have hb_pos : 0 < b_star := by
        have hge := XSeq_ge_10000 (n + 2)
        omega
      have hb_lt_X : b_star < XSeq (n + 2) := by omega
      have hb_notD : b_star ∉ D := fun hbD =>
        (stage (n + 1)).B_disj b_star hb_mem
          ((mem_S_iff_stage (n + 1) b_star hb_lt_X).mp (hDS hbD))
      rcases reps2_eq_pair hb_pos hb_notD hW with ⟨a, c, haD, hcD, hac⟩
      have ha_lt : a < XSeq (n + 1 + 1) := by change a < XSeq (n + 2); omega
      have hc_lt : c < XSeq (n + 1 + 1) := by change c < XSeq (n + 2); omega
      have haA : a ∈ (stage (n + 1)).A_le :=
        (mem_S_iff_stage (n + 1) a ha_lt).mp (hDS haD)
      have hcA : c ∈ (stage (n + 1)).A_le :=
        (mem_S_iff_stage (n + 1) c hc_lt).mp (hDS hcD)
      have hisol := (stage (n + 1)).H_isol b_star hb_mem a haA c hcA hac
      rw [hb_H] at hisol
      rcases hisol with haH | hcH
      · exact hH_disj a haH haD
      · exact hH_disj c hcH hcD

end Section4_Assembly

end Erdos870

theorem Conjectures.Cuts.Refute2859581e439a8c272b3cb696 : ¬ (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let reps (k : ℕ) (A : Set ℕ) (n : ℕ) := {S : Multiset ℕ | S.card ≤ k ∧ (∀ a ∈ S, a ∈ A) ∧ S.sum = n};
let basis (k : ℕ) (A : Set ℕ) := ∀ᶠ n : ℕ in atTop, (reps k A n).Nonempty;
∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, basis k A →
  (∀ᶠ n : ℕ in atTop, c * Real.log n ≤ ((reps k A n).ncard : ℝ)) →
  ∃ B ⊆ A, basis k B ∧ ∀ C : Set ℕ, C ⊂ B → ¬ basis k C
) :=
  Erdos870.refute_erdos_870_from_order2 Erdos870.S_set (1 / 20000) (by norm_num)
    Erdos870.S_log_bound Erdos870.S_sparse Erdos870.S_no_minimal
