import Mathlib

/-!
# Erdős problem 354: completeness of two floor sequences

For positive reals a, b with irrational ratio, every large integer is a sum of terms
floor(2 ^ i * a) and floor(2 ^ j * b) with distinct indices in each family (first question),
and the same holds for a single base strictly between 1 and 2 (second question).

First question: the proof of Yingzhe Yu and Kani Chen, ported from their formalization
https://github.com/Andrewyzzz/erdos354 (Apache License 2.0, Copyright 2026 Yingzhe Yu and
Kani Chen, commit c735d9389a79a2aa20fc04103d8890dd330b531e).
Second question: the base sqrt of the golden ratio, ported from
https://github.com/KitaKen1/erdos-354-part-ii (Apache License 2.0, commit
5536b1874d734cfaac522a379722b8cd828dd343).
Changes made here: the modules are merged in dependency order for the pinned Mathlib,
comments are removed, a few proof steps are repaired for interface changes, some
identifiers are renamed, and a final bridge to the frozen statement is added.
-/

section
namespace Dyadic354.BGCapacity

open Filter Asymptotics

theorem logarithmic_bound (a c d : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0  ≤  d) :
    ∃ L : ℝ, 0 < L ∧ ∀ T X : ℝ, 1  ≤  T → 1  ≤  Real.log T →
      c * Real.exp (a * X)  ≤  2 * T + d → X  ≤  L * Real.log T := by
  let C := (d + 2) / c
  let L := (1 + |Real.log C|) / a
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro T X hT hlog hbound
  have hCT : Real.exp (a * X)  ≤  C * T := by
    apply (mul_le_mul_iff_of_pos_left hc).mp
    dsimp [C]
    field_simp
    nlinarith
  have h := Real.log_le_log (Real.exp_pos _) hCT
  rw [Real.log_exp, Real.log_mul hC.ne' (by linarith : T ≠ 0)] at h
  have habs := le_abs_self (Real.log C)
  have hprod := mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log C))
  have hmul : a * X  ≤  (1 + |Real.log C|) * Real.log T := by nlinarith
  dsimp [L]
  apply (mul_le_mul_iff_of_pos_left ha).mp
  field_simp
  nlinarith

theorem seed_size_eventually (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ H K : ℕ,
      (H : ℝ) ^ 2  ≤  4 * T → (K : ℝ)  ≤  L * Real.log T →
      (max (N + 1) (H * (K + 1) + 1) : ℝ)  ≤  T ^ (3 / 4 : ℝ) := by
  have hlog : (fun x : ℝ => L * Real.log x + 1) =o[atTop] (fun x => x ^ (1 / 4 : ℝ)) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_left L
    have h2 : (fun _x : ℝ => (1 : ℝ)) =o[atTop] (fun x => x ^ (1 / 4 : ℝ)) :=
      (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (tendsto_rpow_atTop (by norm_num))
    exact h1.add h2
  have hconst : (fun _x : ℝ => (N : ℝ) + 1) =o[atTop] (fun x => x ^ (3 / 4 : ℝ)) :=
    (isLittleO_const_id_atTop ((N : ℝ) + 1)).comp_tendsto (tendsto_rpow_atTop (by norm_num))
  filter_upwards [hlog.bound (by norm_num : (0 : ℝ) < 1 / 4),
    hconst.bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (1 : ℝ)] with T hlog hconst hT
  have hTpos : 0 < T := by linarith
  have hl0 : 0  ≤  Real.log T := Real.log_nonneg hT
  simp only [Real.norm_eq_abs] at hlog hconst
  rw [abs_of_nonneg (by positivity : 0  ≤  L * Real.log T + 1),
    abs_of_nonneg (Real.rpow_nonneg hTpos.le _)] at hlog
  rw [abs_of_nonneg (by positivity : 0  ≤  (N : ℝ) + 1),
    abs_of_nonneg (Real.rpow_nonneg hTpos.le _)] at hconst
  intro H K hH hK
  have hroot : (H : ℝ)  ≤  2 * Real.sqrt T := by
    nlinarith [Real.sq_sqrt hTpos.le, Real.sqrt_nonneg T, Nat.cast_nonneg (α := ℝ) H]
  have hp : Real.sqrt T * T ^ (1 / 4 : ℝ) = T ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTpos]
    norm_num
  have hHK := mul_le_mul hroot (show (K : ℝ) + 1  ≤  (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) by linarith)
    (by positivity) (by positivity)
  have hmax : (max (N + 1) (H * (K + 1) + 1) : ℝ)  ≤  (N : ℝ) + 1 + (H : ℝ) * ((K : ℝ) + 1) := by
    apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) H, Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
  nlinarith

theorem event_power_bound (B k : ℕ) (hB : 1 < B) (hk : 0 < k)
    (L T : ℝ) (hT : 1  ≤  T) (hcost : 8 * L * Real.log (B : ℝ)  ≤  k)
    (K : ℕ) (hK : (K : ℝ)  ≤  L * Real.log T) :
    (B : ℝ) ^ (K / k + 1)  ≤  (B : ℝ) * T ^ (1 / 8 : ℝ) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast hB)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlogT : 0  ≤  Real.log T := Real.log_nonneg hT
  have hdiv : ((K / k : ℕ) : ℝ) * (k : ℝ)  ≤  K := by exact_mod_cast Nat.div_mul_le_self K k
  have hmul := mul_le_mul_of_nonneg_right hdiv hlogB.le
  have hKmul := mul_le_mul_of_nonneg_right hK hlogB.le
  have hcmul := mul_le_mul_of_nonneg_right hcost hlogT
  have hscale : ((K / k : ℕ) : ℝ) * Real.log (B : ℝ)  ≤  Real.log T / 8 := by
    apply (mul_le_mul_iff_of_pos_right hkR).mp
    nlinarith
  have hbound : ((K / k + 1 : ℕ) : ℝ) * Real.log (B : ℝ)  ≤ 
      Real.log (B : ℝ) + Real.log T * (1 / 8 : ℝ) := by
    push_cast
    linarith
  calc
    (B : ℝ) ^ (K / k + 1) = Real.exp (((K / k + 1 : ℕ) : ℝ) * Real.log (B : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hBpos]
    _  ≤  Real.exp (Real.log (B : ℝ) + Real.log T * (1 / 8 : ℝ)) := Real.exp_le_exp.mpr hbound
    _ = (B : ℝ) * T ^ (1 / 8 : ℝ) := by
      rw [Real.exp_add, Real.exp_log hBpos, Real.rpow_def_of_pos (by linarith : 0 < T)]

theorem eventual_capacity (L : ℝ) (hL : 0 < L) (B N : ℕ) (hB : 1 < B) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ T : ℕ in atTop, ∀ H K : ℕ,
      H ^ 2  ≤  4 * T → (K : ℝ)  ≤  L * Real.log (T : ℝ) →
      2 * B ^ (K / k + 1) * max (N + 1) (H * (K + 1) + 1)  ≤  T := by
  let k : ℕ := ⌈8 * L * Real.log (B : ℝ)⌉₊ + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hcost : 8 * L * Real.log (B : ℝ)  ≤  k := by
    have h := Nat.le_ceil (8 * L * Real.log (B : ℝ))
    dsimp [k]
    push_cast
    linarith
  refine ⟨k, hk, ?_⟩
  have hseed := tendsto_natCast_atTop_atTop.eventually (seed_size_eventually L hL N)
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop (2 * (B : ℝ))
  have hbigN := tendsto_natCast_atTop_atTop.eventually hbig
  filter_upwards [hseed, hbigN, eventually_ge_atTop 1] with T hs hb hT
  intro H K hH hK
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hx := hs H K (by exact_mod_cast hH) hK
  have hp := event_power_bound B k hB hk L T (by exact_mod_cast hT) hcost K hK
  have hresult : (2 : ℝ) * (B : ℝ) ^ (K / k + 1) *
      (max (N + 1) (H * (K + 1) + 1) : ℝ)  ≤  (T : ℝ) := by
    calc
      _  ≤  2 * ((B : ℝ) * (T : ℝ) ^ (1 / 8 : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ) := by gcongr
      _ = (2 * (B : ℝ)) * (T : ℝ) ^ (7 / 8 : ℝ) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add hTpos]
        norm_num
        ring
      _  ≤  (T : ℝ) ^ (1 / 8 : ℝ) * (T : ℝ) ^ (7 / 8 : ℝ) := by gcongr
      _ = (T : ℝ) := by rw [← Real.rpow_add hTpos]; norm_num
  exact_mod_cast hresult

end Dyadic354.BGCapacity
end

section
namespace Dyadic354

def IsSubsetSum {ι : Type*} (w : ι → ℤ) (z : ℤ) : Prop :=
  ∃ s : Finset ι, z = ∑ i ∈ s, w i

abbrev OriginalIndex := ℕ × Bool

def finiteSubsetSums {ι : Type*} [DecidableEq ι] (w : ι → ℤ) (s : Finset ι) : Finset ℤ :=
  s.powerset.image (fun t => ∑ i ∈ t, w i)

theorem mem_finiteSubsetSums {ι : Type*} [DecidableEq ι]
    (w : ι → ℤ) (s : Finset ι) (z : ℤ) :
    z ∈ finiteSubsetSums w s ↔ ∃ t  ⊆  s, z = ∑ i ∈ t, w i := by
  simp only [finiteSubsetSums, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨t, ht, hz⟩
    exact ⟨t, ht, hz.symm⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨t, ht, hz.symm⟩

structure Linear where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr, Inhabited

namespace Linear

def eval (v : Linear) (p q : ℤ) : ℤ := v.a * p + v.b * q
def add (v w : Linear) : Linear := ⟨v.a + w.a, v.b + w.b⟩
def sub (v w : Linear) : Linear := ⟨v.a - w.a, v.b - w.b⟩
def Nonneg (v : Linear) : Prop := 0  ≤  2 * v.a + v.b ∧ 0  ≤  v.a + v.b
def Positive (v : Linear) : Prop := Nonneg v ∧ (v.a ≠ 0 ∨ v.b ≠ 0)

instance (v : Linear) : Decidable (Nonneg v) := inferInstanceAs (Decidable (_ ∧ _))
instance (v : Linear) : Decidable (Positive v) := inferInstanceAs (Decidable (_ ∧ _))

@[simp] theorem eval_add (v w : Linear) (p q : ℤ) :
    (v.add w).eval p q = v.eval p q + w.eval p q := by
  simp only [eval, add]
  ring

@[simp] theorem eval_sub (v w : Linear) (p q : ℤ) :
    (v.sub w).eval p q = v.eval p q - w.eval p q := by
  simp only [eval, sub]
  ring

theorem cone_identity (v : Linear) (p q : ℤ) :
    v.eval p q = (2 * v.a + v.b) * (p - q) + (v.a + v.b) * (2 * q - p) := by
  unfold eval
  ring

theorem nonneg_on_cone (v : Linear) (h : v.Nonneg) (p q : ℤ)
    (hqp : q  ≤  p) (hpq : p  ≤  2 * q) : 0  ≤  v.eval p q := by
  rw [cone_identity]
  exact add_nonneg (mul_nonneg h.1 (by omega)) (mul_nonneg h.2 (by omega))

theorem positive_on_cone (v : Linear) (h : v.Positive) (p q : ℤ)
    (hqp : q < p) (hpq : p < 2 * q) : 0 < v.eval p q := by
  rw [cone_identity]
  have hx : 0 < p - q := by omega
  have hy : 0 < 2 * q - p := by omega
  have hn := h.1
  change 0  ≤  2 * v.a + v.b ∧ 0  ≤  v.a + v.b at hn
  have hz : 0 < 2 * v.a + v.b ∨ 0 < v.a + v.b := by
    rcases h.2 with h | h <;> omega
  rcases hz with hz | hz
  · exact add_pos_of_pos_of_nonneg (mul_pos hz hx) (mul_nonneg hn.2 (le_of_lt hy))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hn.1 (le_of_lt hx)) (mul_pos hz hy)

end Linear
end Dyadic354
end

section
namespace Dyadic354.CoefficientInterval

theorem lower_interval (p q K z : ℤ) (hq : 0 < q) (hqp : q < p)
    (hK : p  ≤  K) (hcop : IsCoprime p q)
    (hzlo : q * (p - 1)  ≤  z) (hzhi : z  ≤  p * (K - 1)) :
    ∃ x y : ℤ, 0  ≤  x ∧ x < K ∧ 0  ≤  y ∧ y < K ∧ p * x + q * y = z := by
  obtain ⟨a, b, hab⟩ := hcop
  let y := (b * z) % p
  let x := a * z + q * ((b * z) / p)
  have hp : 0 < p := lt_trans hq hqp
  have hy0 : 0  ≤  y := Int.emod_nonneg _ (ne_of_gt hp)
  have hyp : y < p := Int.emod_lt_of_pos _ hp
  have heq : p * x + q * y = z := by
    have hr := Int.mul_ediv_add_emod (b * z) p
    dsimp [x, y]
    calc
      p * (a * z + q * (b * z / p)) + q * (b * z % p) =
          a * p * z + q * (p * (b * z / p) + b * z % p) := by ring
      _ = (a * p + b * q) * z := by rw [hr]; ring
      _ = z := by rw [hab, one_mul]
  have hx0 : 0  ≤  x := by
    have : q * y  ≤  q * (p - 1) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hq)
    nlinarith
  have hxK : x < K := by
    have : 0  ≤  q * y := mul_nonneg (le_of_lt hq) hy0
    nlinarith
  exact ⟨x, y, hx0, hxK, hy0, lt_of_lt_of_le hyp hK, heq⟩

theorem bounded_interval (p q K z : ℤ) (hq : 0 < q) (hqp : q < p)
    (hK : p  ≤  K) (hcop : IsCoprime p q)
    (hzlo : q * (p - 1)  ≤  z)
    (hzhi : z  ≤  (p + q) * (K - 1) - q * (p - 1)) :
    ∃ x y : ℤ, 0  ≤  x ∧ x < K ∧ 0  ≤  y ∧ y < K ∧ p * x + q * y = z := by
  by_cases hlow : z  ≤  p * (K - 1)
  · exact lower_interval p q K z hq hqp hK hcop hzlo hlow
  · have hK0 : 0  ≤  K - 1 := by omega
    have hcompare : q * (K - 1)  ≤  p * (K - 1) :=
      mul_le_mul_of_nonneg_right (le_of_lt hqp) hK0
    obtain ⟨x, y, hx0, hxK, hy0, hyK, heq⟩ :=
      lower_interval p q K ((p + q) * (K - 1) - z) hq hqp hK hcop
        (by omega) (by nlinarith)
    refine ⟨K - 1 - x, K - 1 - y, by omega, by omega, by omega, by omega, ?_⟩
    nlinarith

theorem binary_sum_exists (ℓ x : ℕ) (hx : x < 2 ^ ℓ) :
    ∃ s : Finset ℕ, s  ⊆  Finset.range ℓ ∧ x = ∑ i ∈ s, 2 ^ i := by
  induction ℓ generalizing x with
  | zero =>
      have : x = 0 := by simpa using hx
      exact ⟨∅, Finset.empty_subset _, by simp [this]⟩
  | succ ℓ ih =>
      by_cases hsmall : x < 2 ^ ℓ
      · obtain ⟨s, hs, heq⟩ := ih x hsmall
        exact ⟨s, hs.trans (Finset.range_mono (Nat.le_succ ℓ)), heq⟩
      · have hrem : x - 2 ^ ℓ < 2 ^ ℓ := by
          rw [pow_succ] at hx
          omega
        obtain ⟨s, hs, heq⟩ := ih (x - 2 ^ ℓ) hrem
        have hn : ℓ ∉ s := fun h => (Finset.mem_range.mp (hs h)).false
        refine ⟨insert ℓ s, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
          · exact Finset.range_mono (Nat.le_succ ℓ) (hs hi)
        · rw [Finset.sum_insert hn, ← heq]
          omega

end Dyadic354.CoefficientInterval
end

section
namespace Dyadic354.DBPhases

theorem residue_lift (p q r : ℤ) (hq : 0 < q) (hc : IsCoprime p q) :
    ∃ j m : ℤ, 0  ≤  j ∧ j < q ∧ p * j + q * m = r := by
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨(a * r) % q, b * r + p * ((a * r) / q),
    Int.emod_nonneg _ (ne_of_gt hq), Int.emod_lt_of_pos _ hq, ?_⟩
  have he := Int.mul_ediv_add_emod (a * r) q
  calc
    _ = p * (q * ((a * r) / q) + (a * r) % q) + q * b * r := by ring
    _ = (a * p + b * q) * r := by rw [he]; ring
    _ = r := by rw [hab, one_mul]

theorem phase_after (θ : ℝ) (p q : ℤ) (hq : 0 < q) (hc : IsCoprime p q)
    (happrox : |θ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2) (t : ℝ) :
    ∃ j m : ℤ, 0  ≤  j ∧ j < q ∧ t < θ * j + m ∧ θ * j + m < t + 3 / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let r : ℤ := ⌈(q : ℝ) * t⌉ + 1
  obtain ⟨j, m, hj0, hjq, he⟩ := residue_lift p q r hq hc
  have hj0R : (0 : ℝ)  ≤  j := by exact_mod_cast hj0
  have hjqR : (j : ℝ) < q := by exact_mod_cast hjq
  have heR : (p : ℝ) * j + (q : ℝ) * m = r := by exact_mod_cast he
  have hr0 : (q : ℝ) * t + 1  ≤  (r : ℝ) := by
    have h := Int.le_ceil ((q : ℝ) * t)
    dsimp [r]
    push_cast
    linarith
  have hr1 : (r : ℝ) < (q : ℝ) * t + 2 := by
    have h := Int.ceil_lt_add_one ((q : ℝ) * t)
    dsimp [r]
    push_cast
    linarith
  have herror : |(q : ℝ) * (θ * j + m) - r| < 1 := by
    have hid : (q : ℝ) * (θ * j + m) - r = (q : ℝ) * j * (θ - (p : ℝ) / q) := by
      rw [← heR]
      field_simp
      ring
    rw [hid, abs_mul, abs_of_nonneg (mul_nonneg hqR.le hj0R)]
    have heps := abs_nonneg (θ - (p : ℝ) / q)
    have hsmall : (q : ℝ) ^ 2 * |θ - (p : ℝ) / q| < 1 := by
      have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)).mp happrox
      nlinarith
    nlinarith
  obtain ⟨hlo, hhi⟩ := abs_lt.mp herror
  refine ⟨j, m, hj0, hjq, ?_, ?_⟩
  · nlinarith
  · apply (mul_lt_mul_iff_of_pos_right hqR).mp
    field_simp
    nlinarith

end Dyadic354.DBPhases
end

section
namespace Dyadic354.DBWindows

noncomputable def start (θ : ℝ) (q : ℤ) : ℤ := ⌈((q : ℝ) - 1) * θ⌉
noncomputable def finish (θ : ℝ) (q K : ℤ) : ℝ := θ * ((K : ℝ) - q) + K - 1

theorem start_bounds (θ : ℝ) (q : ℤ) (hθ : 1 < θ) (hθ2 : θ < 2) (hq : 2  ≤  q) :
    0  ≤  start θ q ∧ (start θ q : ℝ) < 2 * (q : ℝ) := by
  have hqR : (2 : ℝ)  ≤  q := by exact_mod_cast hq
  have hlow := Int.le_ceil (((q : ℝ) - 1) * θ)
  have hhigh := Int.ceil_lt_add_one (((q : ℝ) - 1) * θ)
  change ((q : ℝ) - 1) * θ  ≤  (start θ q : ℝ) at hlow
  change (start θ q : ℝ) < ((q : ℝ) - 1) * θ + 1 at hhigh
  constructor
  · have : (0 : ℝ)  ≤  start θ q := by nlinarith
    exact_mod_cast this
  · nlinarith

theorem window_after (θ : ℝ) (p q K ℓ : ℤ)
    (hθ : 1 < θ) (hθ2 : θ < 2) (hq : 2  ≤  q)
    (hc : IsCoprime p q) (happrox : |θ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2)
    (hℓ0 : 0  ≤  ℓ) (hℓ : ℓ  ≤  K - q) (t : ℝ)
    (htlo : θ * ℓ + start θ q  ≤  t) (hthi : t < θ * ℓ + K - 1) :
    ∃ x y : ℤ, 0  ≤  x ∧ x < K ∧ 0  ≤  y ∧ y < K ∧
      t < θ * x + y ∧ θ * x + y < t + 3 / q := by
  have hqR : (2 : ℝ)  ≤  q := by exact_mod_cast hq
  have hθ0 : 0  ≤  θ := by linarith
  obtain ⟨j, m, hj0, hjq, ht, ht'⟩ := DBPhases.phase_after θ p q (by omega) hc happrox (t - θ * ℓ)
  have hj0R : (0 : ℝ)  ≤  j := by exact_mod_cast hj0
  have hjR : (j : ℝ)  ≤  (q : ℝ) - 1 := by exact_mod_cast (show j  ≤  q - 1 by omega)
  have hs := Int.le_ceil (((q : ℝ) - 1) * θ)
  change ((q : ℝ) - 1) * θ  ≤  (start θ q : ℝ) at hs
  by_cases hcap : θ * j + m  ≤  (K : ℝ) - 1
  · refine ⟨ℓ + j, m, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ)  ≤  m := by nlinarith
      exact_mod_cast this
    · have : (m : ℝ) < K := by nlinarith
      exact_mod_cast this
    · push_cast; nlinarith
    · push_cast; nlinarith
  · refine ⟨ℓ, K - 1, hℓ0, by omega, by omega, by omega, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

theorem global_after (θ : ℝ) (p q K : ℤ)
    (hθ : 1 < θ) (hθ2 : θ < 2) (hq : 2  ≤  q) (hK : 8 * q  ≤  K)
    (hc : IsCoprime p q) (happrox : |θ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2)
    (t : ℝ) (htlo : (start θ q : ℝ)  ≤  t) (hthi : t < finish θ q K) :
    ∃ x y : ℤ, 0  ≤  x ∧ x < K ∧ 0  ≤  y ∧ y < K ∧
      t < θ * x + y ∧ θ * x + y < t + 3 / q := by
  let ℓ : ℤ := min ⌊(t - start θ q) / θ⌋ (K - q)
  have hθpos : 0 < θ := by linarith
  have hf0 : 0  ≤  ⌊(t - start θ q) / θ⌋ := by
    exact Int.floor_nonneg.mpr (div_nonneg (by linarith) hθpos.le)
  have hℓ0 : 0  ≤  ℓ := le_min hf0 (by omega)
  have hℓ : ℓ  ≤  K - q := min_le_right _ _
  have hlf : ℓ  ≤  ⌊(t - start θ q) / θ⌋ := min_le_left _ _
  have hlfR : (ℓ : ℝ)  ≤  ⌊(t - start θ q) / θ⌋ := by exact_mod_cast hlf
  have hlo : θ * ℓ + start θ q  ≤  t := by
    have hf := Int.floor_le ((t - start θ q) / θ)
    have hdiv := (le_div_iff₀ hθpos).mp (hlfR.trans hf)
    nlinarith
  have hhi : t < θ * ℓ + K - 1 := by
    by_cases heq : ℓ = K - q
    · rw [heq]
      push_cast
      exact hthi
    · have heq' : ℓ = ⌊(t - start θ q) / θ⌋ := by dsimp [ℓ] at *; omega
      have hf := Int.lt_floor_add_one ((t - start θ q) / θ)
      rw [← heq'] at hf
      have hmul := (div_lt_iff₀ hθpos).mp hf
      have hs := (start_bounds θ q hθ hθ2 hq).2
      have hqR : (2 : ℝ)  ≤  q := by exact_mod_cast hq
      have hKR : 8 * (q : ℝ)  ≤  K := by exact_mod_cast hK
      nlinarith
  exact window_after θ p q K ℓ hθ hθ2 hq hc happrox hℓ0 hℓ t hlo hhi

theorem span_large (θ : ℝ) (q K : ℤ)
    (hθ : 1 < θ) (hθ2 : θ < 2) (hq : 2  ≤  q) (hK : 8 * q  ≤  K) :
    (K : ℝ) + 1 < finish θ q K - start θ q := by
  have hs := (start_bounds θ q hθ hθ2 hq).2
  have hqR : (2 : ℝ)  ≤  q := by exact_mod_cast hq
  have hKR : 8 * (q : ℝ)  ≤  K := by exact_mod_cast hK
  unfold finish
  nlinarith

theorem endpoints_legal (θ : ℝ) (q K : ℤ)
    (hθ : 1 < θ) (hθ2 : θ < 2) (hq : 2  ≤  q) (hK : 8 * q  ≤  K) :
    (0  ≤  start θ q ∧ start θ q < K) ∧
    (0  ≤  K - q ∧ K - q < K ∧ 0  ≤  K - 1 ∧ K - 1 < K) := by
  have hs := start_bounds θ q hθ hθ2 hq
  have hs' : start θ q < 2 * q := by exact_mod_cast hs.2
  omega

theorem global_at_or_after (θ : ℝ) (p q K : ℤ)
    (hθ : 1 < θ) (hθ2 : θ < 2) (hq : 2  ≤  q) (hK : 8 * q  ≤  K)
    (hc : IsCoprime p q) (happrox : |θ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2)
    (t : ℝ) (htlo : (start θ q : ℝ)  ≤  t) (hthi : t  ≤  finish θ q K) :
    ∃ x y : ℤ, 0  ≤  x ∧ x < K ∧ 0  ≤  y ∧ y < K ∧
      t  ≤  θ * x + y ∧ θ * x + y < t + 3 / q := by
  rcases lt_or_eq_of_le hthi with ht | rfl
  · obtain ⟨x, y, hx0, hx, hy0, hy, hlo, hhi⟩ := global_after θ p q K hθ hθ2 hq hK hc happrox t htlo ht
    exact ⟨x, y, hx0, hx, hy0, hy, hlo.le, hhi⟩
  · have hleg := (endpoints_legal θ q K hθ hθ2 hq hK).2
    refine ⟨K - q, K - 1, hleg.1, hleg.2.1, hleg.2.2.1, hleg.2.2.2, ?_, ?_⟩
    · simp only [finish, Int.cast_sub, Int.cast_one]; linarith
    · have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hd : (0 : ℝ) < 3 / (q : ℝ) := by positivity
      simp only [finish, Int.cast_sub, Int.cast_one]
      linarith

end Dyadic354.DBWindows
end

section
namespace Dyadic354

noncomputable def floorMultiples (a γ : ℝ) (n : ℕ) : ℤ := ⌊γ ^ n * a⌋

noncomputable def interleave (a b γ : ℝ) (n : ℕ) : ℤ :=
  if n % 2 = 0 then floorMultiples a γ (n / 2)
  else floorMultiples b γ (n / 2)

def IndexedComplete (w : ℕ → ℤ) : Prop :=
  ∀ᶠ k in Filter.atTop, IsSubsetSum w k

def PartI : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → Irrational (α / β) →
    IndexedComplete (interleave α β 2)

def SetComplete (A : Set ℤ) : Prop :=
  ∀ᶠ k in Filter.atTop, ∃ s : Finset ℤ, (s : Set ℤ)  ⊆  A ∧ k = ∑ x ∈ s, x

def SetStronglyComplete (A : Set ℤ) : Prop :=
  ∀ B : Set ℤ, B.Finite → SetComplete (A \ B)

noncomputable def dyadicValueSet (α β : ℝ) : Set ℤ :=
  Set.range (interleave α β 2) \ {0}

def StrongCompleteness : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → Irrational (α / β) →
    SetStronglyComplete (dyadicValueSet α β)

theorem indexedComplete_iff (w : ℕ → ℤ) :
    IndexedComplete w ↔ ∃ N : ℤ, ∀ k  ≥  N, ∃ s : Finset ℕ, k = ∑ i ∈ s, w i := by
  exact Filter.eventually_atTop

end Dyadic354
end

section
namespace Dyadic354
namespace Certificate

abbrev Digits := Bool × Bool

def digit (b : Bool) : ℤ := if b then 1 else 0

def aCoeff : Fin 6 → ℤ := ![1, 0, 2, 0, 4, 0]
def bCoeff : Fin 6 → ℤ := ![0, 1, 0, 2, 0, 4]

def constants (first second third : Digits) : Fin 6 → ℤ :=
  ![digit first.1, digit first.2,
    2 * digit first.1 + digit second.1, 2 * digit first.2 + digit second.2,
    4 * digit first.1 + 2 * digit second.1 + digit third.1,
    4 * digit first.2 + 2 * digit second.2 + digit third.2]

def support (mask thirdMask : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter (fun i =>
    if i.val < 4 then mask.testBit i.val else thirdMask.testBit (i.val - 4))

def coefficient (mask thirdMask : ℕ) : Linear :=
  ⟨∑ i ∈ support mask thirdMask, aCoeff i, ∑ i ∈ support mask thirdMask, bCoeff i⟩

def constant (first second third : Digits) (mask thirdMask : ℕ) : ℤ :=
  ∑ i ∈ support mask thirdMask, constants first second third i

def weights (first second third : Digits) (d K p q : ℤ) (i : Fin 6) : ℤ :=
  d * K * (aCoeff i * p + bCoeff i * q) + constants first second third i

theorem offset_eq_sum (first second third : Digits) (d K p q : ℤ) (mask tm : ℕ) :
    d * K * (coefficient mask tm).eval p q + constant first second third mask tm =
      ∑ i ∈ support mask tm, weights first second third d K p q i := by
  simp only [weights, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, coefficient, Linear.eval, constant]

theorem offset_isSubsetSum (first second third : Digits) (d K p q : ℤ) (mask tm : ℕ) :
    IsSubsetSum (weights first second third d K p q)
      (d * K * (coefficient mask tm).eval p q + constant first second third mask tm) :=
  ⟨support mask tm, offset_eq_sum first second third d K p q mask tm⟩

theorem weights_explicit (first second third : Digits) (d K p q : ℤ) :
    weights first second third d K p q =
      ![d*K*p + digit first.1, d*K*q + digit first.2,
        2*d*K*p + 2*digit first.1 + digit second.1,
        2*d*K*q + 2*digit first.2 + digit second.2,
        4*d*K*p + 4*digit first.1 + 2*digit second.1 + digit third.1,
        4*d*K*q + 4*digit first.2 + 2*digit second.2 + digit third.2] := by
  funext i
  fin_cases i <;> simp [weights, aCoeff, bCoeff, constants] <;> ring

structure Node where
  mask0 : ℕ
  mask1 : ℕ
  thirdMask : ℕ
  lo : Linear
  hi : Linear
  deriving DecidableEq, Repr, Inhabited

def unit : Linear := ⟨1, 1⟩

def EndpointsCheck (n : Node) : Prop :=
  let a := coefficient n.mask0 n.thirdMask
  let b := coefficient n.mask1 n.thirdMask
  (n.lo = a ∧ n.hi = b.add unit ∧ (a.sub b).Nonneg) ∨
    (n.lo = b ∧ n.hi = a.add unit ∧ (b.sub a).Nonneg)

def NodeChecks (first second : Digits) (n : Node) : Prop :=
  n.mask0 < 16 ∧ n.mask1 < 16 ∧ n.thirdMask < 4 ∧
  EndpointsCheck n ∧ (n.hi.sub n.lo).Positive ∧
  ∀ third : Digits,
    0  ≤  constant first second third n.mask0 n.thirdMask ∧
    constant first second third n.mask1 n.thirdMask =
      constant first second third n.mask0 n.thirdMask + 1 ∧
    constant first second third n.mask1 n.thirdMask  ≤  22

instance (n : Node) : Decidable (EndpointsCheck n) := by unfold EndpointsCheck; infer_instance
instance (f s : Digits) (n : Node) : Decidable (NodeChecks f s n) := by
  unfold NodeChecks
  infer_instance

def NodeMeaning (first second : Digits) (n : Node) (p q : ℤ) : Prop :=
  n.mask0 < 16 ∧ n.mask1 < 16 ∧ n.thirdMask < 4 ∧
  n.lo.eval p q = max ((coefficient n.mask0 n.thirdMask).eval p q)
    ((coefficient n.mask1 n.thirdMask).eval p q) ∧
  n.hi.eval p q = min ((coefficient n.mask0 n.thirdMask).eval p q)
    ((coefficient n.mask1 n.thirdMask).eval p q) + p + q ∧
  n.lo.eval p q < n.hi.eval p q ∧
  ∀ third : Digits, ∃ c : ℤ, 0  ≤  c ∧ c + 1  ≤  22 ∧
    constant first second third n.mask0 n.thirdMask = c ∧
    constant first second third n.mask1 n.thirdMask = c + 1 ∧
    ∀ d K : ℤ,
      IsSubsetSum (weights first second third d K p q)
        (d*K*(coefficient n.mask0 n.thirdMask).eval p q + c) ∧
      IsSubsetSum (weights first second third d K p q)
        (d*K*(coefficient n.mask1 n.thirdMask).eval p q + c + 1)

theorem endpoints_sound (n : Node) (h : EndpointsCheck n) (p q : ℤ)
    (hqp : q < p) (hpq : p < 2*q) :
    n.lo.eval p q = max ((coefficient n.mask0 n.thirdMask).eval p q)
      ((coefficient n.mask1 n.thirdMask).eval p q) ∧
    n.hi.eval p q = min ((coefficient n.mask0 n.thirdMask).eval p q)
      ((coefficient n.mask1 n.thirdMask).eval p q) + p + q := by
  rcases h with ⟨hl, hu, hc⟩ | ⟨hl, hu, hc⟩
  · have ho := Linear.nonneg_on_cone _ hc p q (le_of_lt hqp) (le_of_lt hpq)
    simp only [Linear.eval_sub] at ho
    have ho' := sub_nonneg.mp ho
    rw [hl, hu, max_eq_left ho', min_eq_right ho', Linear.eval_add]
    simp [unit, Linear.eval, add_assoc]
  · have ho := Linear.nonneg_on_cone _ hc p q (le_of_lt hqp) (le_of_lt hpq)
    simp only [Linear.eval_sub] at ho
    have ho' := sub_nonneg.mp ho
    rw [hl, hu, max_eq_right ho', min_eq_left ho', Linear.eval_add]
    simp [unit, Linear.eval, add_assoc]

theorem node_sound (first second : Digits) (n : Node) (h : NodeChecks first second n)
    (p q : ℤ) (hqp : q < p) (hpq : p < 2*q) : NodeMeaning first second n p q := by
  rcases h with ⟨hm0, hm1, htm, he, hw, hc⟩
  obtain ⟨hl, hu⟩ := endpoints_sound n he p q hqp hpq
  have width := Linear.positive_on_cone _ hw p q hqp hpq
  simp only [Linear.eval_sub] at width
  refine ⟨hm0, hm1, htm, hl, hu, by omega, ?_⟩
  intro third
  obtain ⟨h0, h1, h22⟩ := hc third
  refine ⟨constant first second third n.mask0 n.thirdMask, h0, by omega, rfl, h1, ?_⟩
  intro d K
  constructor
  · exact offset_isSubsetSum first second third d K p q n.mask0 n.thirdMask
  · have hr := offset_isSubsetSum first second third d K p q n.mask1 n.thirdMask
    rw [h1] at hr
    simpa only [add_assoc] using hr

structure Template where
  first : Digits
  second : Digits
  chain : List Node
  deriving DecidableEq, Repr, Inhabited

def nodeAt (t : Template) (i : ℕ) : Node := t.chain[i]?.getD default

def ChainChecks (t : Template) : Prop :=
  0 < t.chain.length ∧
  (∀ i : Fin t.chain.length, NodeChecks t.first t.second (nodeAt t i.val)) ∧
  (∀ i : Fin (t.chain.length - 1),
    ((nodeAt t i.val).hi.sub (nodeAt t (i.val+1)).lo).Positive ∧
    ((nodeAt t (i.val+1)).hi.sub (nodeAt t i.val).lo).Positive) ∧
  ((⟨1,2⟩ : Linear).sub (nodeAt t 0).lo).Nonneg ∧
  ((nodeAt t (t.chain.length-1)).hi.sub ⟨7,6⟩).Nonneg

instance (t : Template) : Decidable (ChainChecks t) := by unfold ChainChecks; infer_instance

theorem interval_chain_covers (lo hi : ℕ → ℤ) (n : ℕ)
    (links : ∀ i < n, lo (i+1)  ≤  hi i) (z : ℤ)
    (hlo : lo 0  ≤  z) (hhi : z  ≤  hi n) :
    ∃ i  ≤  n, lo i  ≤  z ∧ z  ≤  hi i := by
  induction n with
  | zero => exact ⟨0, le_refl _, hlo, hhi⟩
  | succ n ih =>
    by_cases hz : z  ≤  hi n
    · obtain ⟨i, hin, hil, hiu⟩ := ih (fun i h => links i (by omega)) hz
      exact ⟨i, by omega, hil, hiu⟩
    · exact ⟨n+1, le_refl _, by have := links n (by omega); omega, hhi⟩

def ChainMeaning (t : Template) (p q : ℤ) : Prop :=
  0 < t.chain.length ∧
  (∀ i : Fin t.chain.length, NodeMeaning t.first t.second (nodeAt t i.val) p q) ∧
  (∀ i : Fin (t.chain.length-1),
    (nodeAt t (i.val+1)).lo.eval p q < (nodeAt t i.val).hi.eval p q ∧
    (nodeAt t i.val).lo.eval p q < (nodeAt t (i.val+1)).hi.eval p q) ∧
  (nodeAt t 0).lo.eval p q  ≤  p+2*q ∧
  7*p+6*q  ≤  (nodeAt t (t.chain.length-1)).hi.eval p q ∧
  (∀ z : ℤ, p+2*q  ≤  z → z  ≤  7*p+6*q →
    ∃ i : Fin t.chain.length, (nodeAt t i.val).lo.eval p q  ≤  z ∧
      z  ≤  (nodeAt t i.val).hi.eval p q)

theorem chain_sound (t : Template) (h : ChainChecks t) (p q : ℤ)
    (hqp : q < p) (hpq : p < 2*q) : ChainMeaning t p q := by
  rcases h with ⟨hn, hnodes, hlinks, hfirst, hlast⟩
  have hnodes' := fun i => node_sound t.first t.second (nodeAt t i.val) (hnodes i) p q hqp hpq
  have hlinks' : ∀ i : Fin (t.chain.length-1),
      (nodeAt t (i.val+1)).lo.eval p q < (nodeAt t i.val).hi.eval p q ∧
      (nodeAt t i.val).lo.eval p q < (nodeAt t (i.val+1)).hi.eval p q := by
    intro i
    have h1 := Linear.positive_on_cone _ (hlinks i).1 p q hqp hpq
    have h2 := Linear.positive_on_cone _ (hlinks i).2 p q hqp hpq
    simp only [Linear.eval_sub] at h1 h2
    constructor <;> omega
  have hf := Linear.nonneg_on_cone _ hfirst p q (le_of_lt hqp) (le_of_lt hpq)
  have hl := Linear.nonneg_on_cone _ hlast p q (le_of_lt hqp) (le_of_lt hpq)
  simp only [Linear.eval_sub] at hf hl
  change 0  ≤  (1*p+2*q) - (nodeAt t 0).lo.eval p q at hf
  change 0  ≤  (nodeAt t (t.chain.length-1)).hi.eval p q - (7*p+6*q) at hl
  have hf' : (nodeAt t 0).lo.eval p q  ≤  p+2*q := by omega
  have hl' : 7*p+6*q  ≤  (nodeAt t (t.chain.length-1)).hi.eval p q := by
    omega
  refine ⟨hn, hnodes', hlinks', hf', hl', ?_⟩
  intro z hz0 hz1
  obtain ⟨i, hi, hil, hiu⟩ := interval_chain_covers
    (fun i => (nodeAt t i).lo.eval p q) (fun i => (nodeAt t i).hi.eval p q)
    (t.chain.length-1)
    (fun i hi => le_of_lt (hlinks' ⟨i, hi⟩).1) z (le_trans hf' hz0) (le_trans hz1 hl')
  exact ⟨⟨i, by omega⟩, hil, hiu⟩

def CertificateChecks (data : List Template) : Prop :=
  ∀ first second : Digits, first ≠ (false, false) →
    ∃ t ∈ data, t.first = first ∧ t.second = second ∧ ChainChecks t

instance (data : List Template) : Decidable (CertificateChecks data) := by
  unfold CertificateChecks
  infer_instance

def checkCertificate (data : List Template) : Bool := decide (CertificateChecks data)

def MathematicallyCorrect (data : List Template) : Prop :=
  ∀ first second : Digits, first ≠ (false, false) →
    ∀ p q : ℤ, 0 < q → q < p → p < 2*q →
      ∃ t ∈ data, t.first = first ∧ t.second = second ∧ ChainMeaning t p q

theorem checkCertificate_sound (data : List Template) (h : checkCertificate data = true) :
    MathematicallyCorrect data := by
  have hc : CertificateChecks data := of_decide_eq_true h
  intro first second hn p q _hq hqp hpq
  obtain ⟨t, ht, hf, hs, hc⟩ := hc first second hn
  exact ⟨t, ht, hf, hs, chain_sound t hc p q hqp hpq⟩

end Certificate
end Dyadic354
end

section
namespace Dyadic354.FloorSequence

noncomputable abbrev term (α : ℝ) (n : ℕ) : ℤ := floorMultiples α 2 n

noncomputable def correction (α : ℝ) (n : ℕ) : ℤ := term α (n + 1) - 2 * term α n

theorem correction_bounds (α : ℝ) (n : ℕ) :
    0  ≤  correction α n ∧ correction α n  ≤  1 := by
  have h0 := Int.floor_le ((2 : ℝ) ^ n * α)
  have h1 := Int.lt_floor_add_one ((2 : ℝ) ^ n * α)
  have h2 := Int.floor_le ((2 : ℝ) ^ (n + 1) * α)
  have h3 := Int.lt_floor_add_one ((2 : ℝ) ^ (n + 1) * α)
  have hpow : (2 : ℝ) ^ (n + 1) * α = 2 * ((2 : ℝ) ^ n * α) := by
    rw [pow_succ]
    ring
  have hlo : (2 : ℤ) * ⌊(2 : ℝ) ^ n * α⌋  ≤  ⌊(2 : ℝ) ^ (n + 1) * α⌋ := by
    have hr : (2 : ℝ) * (⌊(2 : ℝ) ^ n * α⌋ : ℝ) <
        (⌊(2 : ℝ) ^ (n + 1) * α⌋ : ℝ) + 1 := by nlinarith
    have hz : (2 : ℤ) * ⌊(2 : ℝ) ^ n * α⌋ < ⌊(2 : ℝ) ^ (n + 1) * α⌋ + 1 := by
      exact_mod_cast hr
    omega
  have hhi : ⌊(2 : ℝ) ^ (n + 1) * α⌋ < (2 : ℤ) * ⌊(2 : ℝ) ^ n * α⌋ + 2 := by
    have hr : (⌊(2 : ℝ) ^ (n + 1) * α⌋ : ℝ) <
        (2 : ℝ) * (⌊(2 : ℝ) ^ n * α⌋ : ℝ) + 2 := by nlinarith
    exact_mod_cast hr
  change 0  ≤  ⌊(2 : ℝ) ^ (n + 1) * α⌋ - 2 * ⌊(2 : ℝ) ^ n * α⌋ ∧
    ⌊(2 : ℝ) ^ (n + 1) * α⌋ - 2 * ⌊(2 : ℝ) ^ n * α⌋  ≤  1
  omega

noncomputable def bit (α : ℝ) (n : ℕ) : Bool := decide (correction α n = 1)

theorem digit_bit (α : ℝ) (n : ℕ) : Certificate.digit (bit α n) = correction α n := by
  have hb := correction_bounds α n
  by_cases h : correction α n = 1
  · simp [bit, Certificate.digit, h]
  · have hz : correction α n = 0 := by omega
    simp [bit, Certificate.digit, hz]

theorem recurrence (α : ℝ) (n : ℕ) :
    term α (n + 1) = 2 * term α n + Certificate.digit (bit α n) := by
  rw [digit_bit]
  unfold correction
  ring

theorem next_bounds (α : ℝ) (n : ℕ) :
    2 * term α n  ≤  term α (n + 1) ∧ term α (n + 1)  ≤  2 * term α n + 1 := by
  have h := correction_bounds α n
  unfold correction at h
  omega

theorem normalized_bounds (α β : ℝ)
    (hb : 0 < term β 0) (hba : term β 0 < term α 0) (hab : term α 0 < 2 * term β 0) :
    ∀ n, 0 < term β n ∧ term β n < term α n ∧ term α n < 2 * term β n := by
  intro n
  induction n with
  | zero => exact ⟨hb, hba, hab⟩
  | succ n ih =>
      have ha := next_bounds α n
      have hb := next_bounds β n
      omega

theorem prefix_deficit (α : ℝ) (n : ℕ) :
    term α n - ∑ i ∈ Finset.range n, term α i =
      term α 0 + ∑ i ∈ Finset.range n, correction α i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      unfold correction
      unfold correction at ih
      linarith

theorem prefix_sum_lt (α : ℝ) (hα : 0 < term α 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, term α i) < term α n := by
  have hd := prefix_deficit α n
  have hc : 0  ≤  ∑ i ∈ Finset.range n, correction α i :=
    Finset.sum_nonneg (fun i _ => (correction_bounds α i).1)
  omega

theorem interleave_even (α β γ : ℝ) (n : ℕ) :
    interleave α β γ (2 * n) = floorMultiples α γ n := by
  simp [interleave]

theorem interleave_odd (α β γ : ℝ) (n : ℕ) :
    interleave α β γ (2 * n + 1) = floorMultiples β γ n := by
  simp [interleave, Nat.add_div]

theorem paired_prefix_sum (α β γ : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), interleave α β γ i) =
      ∑ i ∈ Finset.range n, (floorMultiples α γ i + floorMultiples β γ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, interleave_even, interleave_odd]
      ring

theorem paired_prefix_lt (α β : ℝ) (hα : 0 < term α 0) (hβ : 0 < term β 0) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), interleave α β 2 i) < term α n + term β n := by
  rw [paired_prefix_sum, Finset.sum_add_distrib]
  exact add_lt_add (prefix_sum_lt α hα n) (prefix_sum_lt β hβ n)

end Dyadic354.FloorSequence
end

section
namespace Dyadic354.Representations

theorem subsetSum_disjSum {ι κ : Type*} (a : ι → ℤ) (b : κ → ℤ) (x y : ℤ)
    (hx : IsSubsetSum a x) (hy : IsSubsetSum b y) :
    IsSubsetSum (Sum.elim a b) (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  exact ⟨s.disjSum t, by simp [Finset.sum_disjSum, hs, ht]⟩

theorem subsetSum_embed {ι κ : Type*} [DecidableEq κ] (a : ι → ℤ) (b : κ → ℤ)
    (e : ι → κ) (he : Function.Injective e) (hw : ∀ i, b (e i) = a i)
    (s : Finset κ) (hb : ∀ i, e i ∈ s) (z : ℤ) (hz : IsSubsetSum a z) :
    z ∈ finiteSubsetSums b s := by
  obtain ⟨t, ht⟩ := hz
  apply (mem_finiteSubsetSums b s z).mpr
  refine ⟨t.image e, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hb j
  · rw [Finset.sum_image (fun i _ j _ hij => he hij)]
    simpa only [hw] using ht

theorem binary_scaled (ℓ : ℕ) (a x : ℤ) (hx0 : 0  ≤  x) (hx : x < (2 : ℤ) ^ ℓ) :
    IsSubsetSum (fun i : Fin ℓ => a * 2 ^ i.val) (a * x) := by
  have hxN : x.toNat < 2 ^ ℓ := by
    have hcast : (x.toNat : ℤ) < (2 : ℤ) ^ ℓ := by
      simpa only [Int.toNat_of_nonneg hx0] using hx
    exact_mod_cast hcast
  obtain ⟨s, hs, heq⟩ := CoefficientInterval.binary_sum_exists ℓ x.toNat hxN
  let e : {i // i ∈ s} → Fin ℓ := fun i => ⟨i.val, Finset.mem_range.mp (hs i.property)⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (congrArg Fin.val hij)
  refine ⟨s.attach.image e, ?_⟩
  rw [Finset.sum_image (fun i _ j _ hij => he hij), ← Finset.mul_sum]
  congr 1
  change x = ∑ i ∈ s.attach, (2 : ℤ) ^ i.val
  rw [Finset.sum_attach]
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) heq
  simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hx0] using hcast

abbrev BlockIndex (ℓ : ℕ) := Fin ℓ ⊕ Fin ℓ

def blockWeights (ℓ : ℕ) (d p q : ℤ) : BlockIndex ℓ → ℤ :=
  Sum.elim (fun i => d * p * 2 ^ i.val) (fun i => d * q * 2 ^ i.val)

theorem block_interval (ℓ : ℕ) (d p q z : ℤ) (hq : 0 < q) (hqp : q < p)
    (hK : p  ≤  (2 : ℤ) ^ ℓ) (hcop : IsCoprime p q)
    (hzlo : q * (p - 1)  ≤  z)
    (hzhi : z  ≤  (p + q) * ((2 : ℤ) ^ ℓ - 1) - q * (p - 1)) :
    IsSubsetSum (blockWeights ℓ d p q) (d * z) := by
  obtain ⟨x, y, hx0, hxK, hy0, hyK, heq⟩ :=
    CoefficientInterval.bounded_interval p q (2 ^ ℓ) z hq hqp hK hcop hzlo hzhi
  have h := subsetSum_disjSum _ _ _ _
    (binary_scaled ℓ (d * p) x hx0 hxK) (binary_scaled ℓ (d * q) y hy0 hyK)
  have heq' : d * p * x + d * q * y = d * z := by rw [← heq]; ring
  simpa only [blockWeights, heq'] using h

abbrev PackedIndex (n ℓ : ℕ) := Fin (2 * n) ⊕ (BlockIndex ℓ ⊕ Fin 6)

def packedWeights (n ℓ : ℕ) (old : Fin (2 * n) → ℤ)
    (first second third : Certificate.Digits) (d p q : ℤ) : PackedIndex n ℓ → ℤ :=
  Sum.elim old (Sum.elim (blockWeights ℓ d p q)
    (Certificate.weights first second third d (2 ^ ℓ) p q))

def position (n ℓ : ℕ) : PackedIndex n ℓ → ℕ
  | .inl i => i.val
  | .inr (.inl (.inl i)) => 2 * n + 2 * i.val
  | .inr (.inl (.inr i)) => 2 * n + 2 * i.val + 1
  | .inr (.inr i) => 2 * n + 2 * ℓ + i.val

theorem position_injective (n ℓ : ℕ) : Function.Injective (position n ℓ) := by
  intro i j hij
  rcases i with i | ((i | i) | i) <;> rcases j with j | ((j | j) | j)
  all_goals simp only [position] at hij
  all_goals try simp only [Sum.inl.injEq, Sum.inr.injEq]
  all_goals first | (apply Fin.ext; omega) | omega

theorem position_lt (n ℓ : ℕ) (i : PackedIndex n ℓ) :
    position n ℓ i < 2 * (n + ℓ + 3) := by
  rcases i with i | ((i | i) | i) <;> simp only [position] <;> omega

theorem packed_weights_match (n ℓ : ℕ) (v : ℕ → ℤ)
    (first second third : Certificate.Digits) (d p q : ℤ)
    (ha : ∀ i : Fin ℓ, v (2 * n + 2 * i.val) = d * p * 2 ^ i.val)
    (hb : ∀ i : Fin ℓ, v (2 * n + 2 * i.val + 1) = d * q * 2 ^ i.val)
    (hsix : ∀ i : Fin 6, v (2 * n + 2 * ℓ + i.val) =
      Certificate.weights first second third d (2 ^ ℓ) p q i) :
    ∀ i, v (position n ℓ i) =
      packedWeights n ℓ (fun j => v j.val) first second third d p q i := by
  intro i
  rcases i with i | ((i | i) | i)
  · rfl
  · exact ha i
  · exact hb i
  · exact hsix i

theorem packed_to_prefix (n ℓ : ℕ) (old : Fin (2 * n) → ℤ)
    (first second third : Certificate.Digits) (d p q : ℤ) (v : ℕ → ℤ)
    (hw : ∀ i, v (position n ℓ i) = packedWeights n ℓ old first second third d p q i)
    (z : ℤ) (hz : IsSubsetSum (packedWeights n ℓ old first second third d p q) z) :
    z ∈ finiteSubsetSums v (Finset.range (2 * (n + ℓ + 3))) := by
  exact subsetSum_embed _ v (position n ℓ) (position_injective n ℓ) hw _
    (fun i => Finset.mem_range.mpr (position_lt n ℓ i)) z hz

theorem prefix_block_offset (n ℓ : ℕ) (old : Fin (2 * n) → ℤ)
    (first second third : Certificate.Digits) (d p q f u : ℤ) (mask tm : ℕ)
    (hf : IsSubsetSum old f) (hq : 0 < q) (hqp : q < p)
    (hK : p  ≤  (2 : ℤ) ^ ℓ) (hcop : IsCoprime p q)
    (hulo : q * (p - 1)  ≤  u)
    (huhi : u  ≤  (p + q) * ((2 : ℤ) ^ ℓ - 1) - q * (p - 1)) :
    IsSubsetSum (packedWeights n ℓ old first second third d p q)
      (f + (d * u + (d * (2 : ℤ) ^ ℓ * (Certificate.coefficient mask tm).eval p q +
        Certificate.constant first second third mask tm))) := by
  exact subsetSum_disjSum _ _ _ _ hf (subsetSum_disjSum _ _ _ _
    (block_interval ℓ d p q u hq hqp hK hcop hulo huhi)
    (Certificate.offset_isSubsetSum first second third d (2 ^ ℓ) p q mask tm))

end Dyadic354.Representations
end

section
namespace Dyadic354
namespace CyclicGaps

def GapBound (S : Set ℤ) (h : ℕ) : Prop :=
  ∀ a : ℤ, ∃ i : ℕ, i  ≤  h ∧ a + (i : ℤ) ∈ S

def MissingRun (S : Set ℤ) (r : ℕ) : Prop :=
  ∃ a : ℤ, ∀ i : ℕ, i < r → a + (i : ℤ) ∉ S

theorem gapBound_mono {S : Set ℤ} {h k : ℕ} (hS : GapBound S h) (hk : h  ≤  k) :
    GapBound S k := by
  intro a
  obtain ⟨i, hi, hm⟩ := hS a
  exact ⟨i, le_trans hi hk, hm⟩

theorem not_missingRun_iff (S : Set ℤ) (h : ℕ) :
    ¬ MissingRun S (h+1) ↔ GapBound S h := by
  classical
  simp [MissingRun, GapBound]

def erodeSet (S : Set ℤ) : Set ℤ := S ∪ {z | z - 1 ∈ S}

theorem gapBound_erode_iff (S : Set ℤ) (h : ℕ) :
    GapBound (erodeSet S) h ↔ GapBound S (h+1) := by
  constructor
  · intro he a
    obtain ⟨i, hi, hm⟩ := he (a+1)
    rcases hm with hm | hm
    · refine ⟨i+1, by omega, ?_⟩
      convert hm using 1
      push_cast
      ring
    · refine ⟨i, by omega, ?_⟩
      change a+1+(i : ℤ)-1 ∈ S at hm
      convert hm using 1
      ring
  · intro hs a
    obtain ⟨i, hi, hm⟩ := hs (a-1)
    by_cases hz : i = 0
    · refine ⟨0, by omega, Or.inr ?_⟩
      simpa [hz] using hm
    · refine ⟨i-1, by omega, Or.inl ?_⟩
      have heq : a + ((i-1 : ℕ) : ℤ) = a-1+(i : ℤ) := by omega
      simpa only [heq] using hm

def lift {d : ℕ} (X : Finset (ZMod d)) : Set ℤ := {z | (z : ZMod d) ∈ X}

theorem modulus_bound {d : ℕ} [NeZero d] (X : Finset (ZMod d)) (hX : X.Nonempty) :
    GapBound (lift X) (d-1) := by
  intro a
  obtain ⟨x, hx⟩ := hX
  let r : ZMod d := x - (a : ZMod d)
  refine ⟨r.val, by have := ZMod.val_lt r; omega, ?_⟩
  change ((a + (r.val : ℤ) : ℤ) : ZMod d) ∈ X
  simpa [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, r] using hx

noncomputable def gap {d : ℕ} [NeZero d] (X : Finset (ZMod d)) (hX : X.Nonempty) : ℕ :=
  @Nat.find (fun h => GapBound (lift X) h) (Classical.decPred _)
    ⟨d-1, modulus_bound X hX⟩

theorem gap_spec {d : ℕ} [NeZero d] (X : Finset (ZMod d)) (hX : X.Nonempty) :
    GapBound (lift X) (gap X hX) := by
  classical
  exact Nat.find_spec ⟨d-1, modulus_bound X hX⟩

theorem gap_le_iff {d : ℕ} [NeZero d] (X : Finset (ZMod d)) (hX : X.Nonempty) (h : ℕ) :
    gap X hX  ≤  h ↔ GapBound (lift X) h := by
  classical
  constructor
  · exact gapBound_mono (gap_spec X hX)
  · exact Nat.find_min' ⟨d-1, modulus_bound X hX⟩

theorem gap_lt_modulus {d : ℕ} [NeZero d] (X : Finset (ZMod d)) (hX : X.Nonempty) :
    gap X hX < d := by
  have h := (gap_le_iff X hX (d-1)).2 (modulus_bound X hX)
  have hd : 0 < d := NeZero.pos d
  omega

theorem missingRun_iff_le_gap {d : ℕ} [NeZero d]
    (X : Finset (ZMod d)) (hX : X.Nonempty) (r : ℕ) :
    MissingRun (lift X) r ↔ r  ≤  gap X hX := by
  classical
  cases r with
  | zero => simp [MissingRun]
  | succ r =>
    have hb := gap_le_iff X hX r
    have hn := not_missingRun_iff (lift X) r
    constructor
    · intro hm
      have : ¬ gap X hX  ≤  r := fun h => (hn.mpr (hb.mp h)) hm
      omega
    · intro hr
      by_contra hm
      have := hb.mpr (hn.mp hm)
      omega

def erode {d : ℕ} (X : Finset (ZMod d)) : Finset (ZMod d) :=
  X ∪ X.image (fun x => x+1)

theorem erode_nonempty {d : ℕ} (X : Finset (ZMod d)) (hX : X.Nonempty) :
    (erode X).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  exact ⟨x, Finset.mem_union_left _ hx⟩

theorem lift_erode {d : ℕ} (X : Finset (ZMod d)) :
    lift (erode X) = erodeSet (lift X) := by
  ext z
  change (z : ZMod d) ∈ X ∪ X.image (fun x => x+1) ↔
    (z : ZMod d) ∈ X ∨ ((z-1 : ℤ) : ZMod d) ∈ X
  simp only [Finset.mem_union, Finset.mem_image, Int.cast_sub, Int.cast_one]
  constructor
  · rintro (hz | ⟨x, hx, he⟩)
    · exact Or.inl hz
    · right
      have : (z : ZMod d)-1 = x := by rw [← he]; ring
      rwa [this]
  · rintro (hz | hz)
    · exact Or.inl hz
    · exact Or.inr ⟨(z : ZMod d)-1, hz, by ring⟩

theorem erosion_exact {d : ℕ} [NeZero d] (X : Finset (ZMod d)) (hX : X.Nonempty) :
    gap (erode X) (erode_nonempty X hX) = gap X hX - 1 := by
  have hb : ∀ h, GapBound (lift (erode X)) h ↔ GapBound (lift X) (h+1) := by
    intro h
    rw [lift_erode]
    exact gapBound_erode_iff (lift X) h
  apply Nat.le_antisymm
  · apply (gap_le_iff _ _ _).2
    apply (hb _).2
    exact gapBound_mono (gap_spec X hX) (by omega)
  · have he := (hb _).1 (gap_spec (erode X) (erode_nonempty X hX))
    have := (gap_le_iff X hX _).2 he
    omega

theorem gap_eq_zero_iff_full {d : ℕ} [NeZero d]
    (X : Finset (ZMod d)) (hX : X.Nonempty) : gap X hX = 0 ↔ X = Finset.univ := by
  constructor
  · intro hg
    apply Finset.eq_univ_of_forall
    intro x
    have hb := gap_spec X hX
    rw [hg] at hb
    obtain ⟨i, hi, hm⟩ := hb (x.val : ℤ)
    have hz : i = 0 := by omega
    simpa [lift, hz, ZMod.natCast_zmod_val] using hm
  · intro hf
    apply Nat.eq_zero_of_le_zero
    apply (gap_le_iff X hX 0).2
    intro a
    exact ⟨0, le_refl _, by simp [lift, hf]⟩

theorem gap_modulus_one (X : Finset (ZMod 1)) (hX : X.Nonempty) : gap X hX = 0 := by
  have := gap_lt_modulus X hX
  omega

end CyclicGaps
end Dyadic354
end

section
namespace Dyadic354.NodeRepresentations

def margin (d p q S : ℤ) : ℤ := S + d * (q * (p - 1) + p + q) + 22

theorem residual_bounds (d K p q S L U l c f u z : ℤ)
    (hd : 0 < d) (hK : 0  ≤  K) (hpq : 0  ≤  p + q)
    (hf : 0  ≤  f ∧ f  ≤  S) (hc : 0  ≤  c ∧ c  ≤  22)
    (hL : l  ≤  L) (hU : U  ≤  l + p + q)
    (hzlo : d * K * L + margin d p q S  ≤  z)
    (hzhi : z  ≤  d * K * U - margin d p q S)
    (heq : z = f + (d * u + (d * K * l + c))) :
    q * (p - 1)  ≤  u ∧ u  ≤  (p + q) * (K - 1) - q * (p - 1) := by
  have hdK : 0  ≤  d * K := mul_nonneg (le_of_lt hd) hK
  have hl := mul_le_mul_of_nonneg_left hL hdK
  have hu := mul_le_mul_of_nonneg_left hU hdK
  have hdpq := mul_nonneg (le_of_lt hd) hpq
  dsimp [margin] at hzlo hzhi
  constructor <;> nlinarith [hf.1, hf.2, hc.1, hc.2]

theorem old_sum_bounds (n : ℕ) (old : Fin (2 * n) → ℤ)
    (hpos : ∀ i, 0  ≤  old i) (f : ℤ) (hf : IsSubsetSum old f) :
    0  ≤  f ∧ f  ≤  ∑ i, old i := by
  obtain ⟨s, rfl⟩ := hf
  exact ⟨Finset.sum_nonneg (fun i _ => hpos i),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hpos i)⟩

theorem mask_representation (n ℓ : ℕ) (old : Fin (2 * n) → ℤ)
    (first second third : Certificate.Digits) (d p q S L U z : ℤ) (mask tm : ℕ)
    (hd : 0 < d) (hq : 0 < q) (hqp : q < p) (hK : p  ≤  (2 : ℤ) ^ ℓ)
    (hcop : IsCoprime p q)
    (hbounds : ∀ f, IsSubsetSum old f → 0  ≤  f ∧ f  ≤  S)
    (hc : 0  ≤  Certificate.constant first second third mask tm ∧
      Certificate.constant first second third mask tm  ≤  22)
    (hL : (Certificate.coefficient mask tm).eval p q  ≤  L)
    (hU : U  ≤  (Certificate.coefficient mask tm).eval p q + p + q)
    (hzlo : d * (2 : ℤ) ^ ℓ * L + margin d p q S  ≤  z)
    (hzhi : z  ≤  d * (2 : ℤ) ^ ℓ * U - margin d p q S)
    (hres : ∃ f, IsSubsetSum old f ∧
      d ∣ z - Certificate.constant first second third mask tm - f) :
    IsSubsetSum (Representations.packedWeights n ℓ old first second third d p q) z := by
  obtain ⟨f, hf, v, hv⟩ := hres
  let u := v - (2 : ℤ) ^ ℓ * (Certificate.coefficient mask tm).eval p q
  have heq : z = f + (d * u + (d * (2 : ℤ) ^ ℓ *
      (Certificate.coefficient mask tm).eval p q +
      Certificate.constant first second third mask tm)) := by
    dsimp [u]
    nlinarith [hv]
  have hu := residual_bounds d (2 ^ ℓ) p q S L U
    ((Certificate.coefficient mask tm).eval p q)
    (Certificate.constant first second third mask tm) f u z hd (by positivity)
    (by omega) (hbounds f hf) hc hL hU hzlo hzhi heq
  rw [heq]
  exact Representations.prefix_block_offset n ℓ old first second third d p q f u mask tm
    hf hq hqp hK hcop hu.1 hu.2

theorem node_representation (n ℓ : ℕ) (old : Fin (2 * n) → ℤ)
    (first second third : Certificate.Digits) (node : Certificate.Node)
    (d p q S z : ℤ) (hd : 0 < d) (hq : 0 < q) (hqp : q < p)
    (hK : p  ≤  (2 : ℤ) ^ ℓ) (hcop : IsCoprime p q)
    (hbounds : ∀ f, IsSubsetSum old f → 0  ≤  f ∧ f  ≤  S)
    (hn : Certificate.NodeMeaning first second node p q)
    (hzlo : d * (2 : ℤ) ^ ℓ * node.lo.eval p q + margin d p q S  ≤  z)
    (hzhi : z  ≤  d * (2 : ℤ) ^ ℓ * node.hi.eval p q - margin d p q S)
    (hres : ∃ f, IsSubsetSum old f ∧
      (d ∣ z - Certificate.constant first second third node.mask0 node.thirdMask - f ∨
       d ∣ z - (Certificate.constant first second third node.mask0 node.thirdMask + 1) - f)) :
    IsSubsetSum (Representations.packedWeights n ℓ old first second third d p q) z := by
  obtain ⟨_, _, _, hlo, hhi, _, hc⟩ := hn
  obtain ⟨c, hc0, hc22, hcfirst, hcsecond, _⟩ := hc third
  obtain ⟨f, hf, hr | hr⟩ := hres
  · apply mask_representation n ℓ old first second third d p q S
      (node.lo.eval p q) (node.hi.eval p q) z node.mask0 node.thirdMask
      hd hq hqp hK hcop hbounds
    · rw [hcfirst]; omega
    · rw [hlo]; exact le_max_left _ _
    · rw [hhi]; linarith [min_le_left ((Certificate.coefficient node.mask0 node.thirdMask).eval p q)
        ((Certificate.coefficient node.mask1 node.thirdMask).eval p q)]
    · exact hzlo
    · exact hzhi
    · exact ⟨f, hf, hr⟩
  · apply mask_representation n ℓ old first second third d p q S
      (node.lo.eval p q) (node.hi.eval p q) z node.mask1 node.thirdMask
      hd hq hqp hK hcop hbounds
    · rw [hcsecond]; omega
    · rw [hlo]; exact le_max_right _ _
    · rw [hhi]; linarith [min_le_right ((Certificate.coefficient node.mask0 node.thirdMask).eval p q)
        ((Certificate.coefficient node.mask1 node.thirdMask).eval p q)]
    · exact hzlo
    · exact hzhi
    · refine ⟨f, hf, ?_⟩
      simpa only [hcfirst, hcsecond] using hr

def oldResidues (n d : ℕ) (old : Fin (2 * n) → ℤ) : Finset (ZMod d) :=
  (finiteSubsetSums old Finset.univ).image (fun f : ℤ => (f : ZMod d))

theorem oldResidues_nonempty (n d : ℕ) (old : Fin (2 * n) → ℤ) :
    (oldResidues n d old).Nonempty := by
  refine ⟨0, Finset.mem_image.mpr ⟨0, ?_, by simp⟩⟩
  exact (mem_finiteSubsetSums old Finset.univ 0).mpr ⟨∅, Finset.empty_subset _, by simp⟩

theorem lift_oldResidues_iff (n d : ℕ) (old : Fin (2 * n) → ℤ) (z : ℤ) :
    z ∈ CyclicGaps.lift (oldResidues n d old) ↔
      ∃ f, IsSubsetSum old f ∧ (d : ℤ) ∣ z - f := by
  change (z : ZMod d) ∈ (finiteSubsetSums old Finset.univ).image _ ↔ _
  constructor
  · intro hz
    obtain ⟨f, hf, he⟩ := Finset.mem_image.mp hz
    obtain ⟨s, _, hs⟩ := (mem_finiteSubsetSums old Finset.univ f).mp hf
    exact ⟨f, ⟨s, hs⟩, (ZMod.intCast_eq_intCast_iff_dvd_sub f z d).mp he⟩
  · rintro ⟨f, ⟨s, hs⟩, he⟩
    exact Finset.mem_image.mpr ⟨f,
      (mem_finiteSubsetSums old Finset.univ f).mpr ⟨s, Finset.subset_univ _, hs⟩,
      (ZMod.intCast_eq_intCast_iff_dvd_sub f z d).mpr he⟩

theorem node_window (n ℓ d : ℕ) [NeZero d] (old : Fin (2 * n) → ℤ)
    (first second third : Certificate.Digits) (node : Certificate.Node)
    (p q S a : ℤ) (k : ℕ) (hq : 0 < q) (hqp : q < p)
    (hK : p  ≤  (2 : ℤ) ^ ℓ) (hcop : IsCoprime p q)
    (hbounds : ∀ f, IsSubsetSum old f → 0  ≤  f ∧ f  ≤  S)
    (hn : Certificate.NodeMeaning first second node p q)
    (hk : 0 < k)
    (hg : CyclicGaps.gap (oldResidues n d old) (oldResidues_nonempty n d old)  ≤  k)
    (halo : (d : ℤ) * (2 : ℤ) ^ ℓ * node.lo.eval p q + margin d p q S  ≤  a)
    (hahi : a + (k : ℤ) - 1  ≤  (d : ℤ) * (2 : ℤ) ^ ℓ * node.hi.eval p q - margin d p q S) :
    ∃ z, IsSubsetSum (Representations.packedWeights n ℓ old first second third d p q) z ∧
      a  ≤  z ∧ z < a + (k : ℤ) := by
  let X := oldResidues n d old
  let c := Certificate.constant first second third node.mask0 node.thirdMask
  have hb := CyclicGaps.gap_spec (CyclicGaps.erode X)
    (CyclicGaps.erode_nonempty X (oldResidues_nonempty n d old))
  rw [CyclicGaps.erosion_exact X (oldResidues_nonempty n d old)] at hb
  obtain ⟨i, hi, him⟩ := (CyclicGaps.gapBound_mono hb (Nat.sub_le_sub_right hg 1)) (a - c)
  have hi' : (i : ℤ) < k := by omega
  refine ⟨a + i, ?_, by omega, by omega⟩
  apply node_representation n ℓ old first second third node d p q S (a + i)
    (by exact_mod_cast NeZero.pos d) hq hqp hK hcop hbounds hn (by omega) (by omega)
  rw [CyclicGaps.lift_erode] at him
  rcases him with him | him
  · obtain ⟨f, hf, hr⟩ := (lift_oldResidues_iff n d old (a - c + i)).mp him
    refine ⟨f, hf, Or.inl ?_⟩
    convert hr using 1
    dsimp [c]
    ring
  · obtain ⟨f, hf, hr⟩ := (lift_oldResidues_iff n d old (a - c + i - 1)).mp him
    refine ⟨f, hf, Or.inr ?_⟩
    convert hr using 1
    dsimp [c]
    ring

end Dyadic354.NodeRepresentations
end

section
namespace Dyadic354.Certificate

def template_0 : Template :=
  ⟨(true, false), (false, false), [
    ⟨3, 4, 0, ⟨2, 0⟩, ⟨2, 2⟩⟩,
    ⟨6, 5, 0, ⟨3, 0⟩, ⟨3, 2⟩⟩,
    ⟨2, 1, 2, ⟨1, 4⟩, ⟨1, 6⟩⟩,
    ⟨3, 4, 2, ⟨2, 4⟩, ⟨2, 6⟩⟩,
    ⟨6, 5, 2, ⟨3, 4⟩, ⟨3, 6⟩⟩,
    ⟨14, 7, 2, ⟨2, 7⟩, ⟨4, 6⟩⟩,
    ⟨2, 1, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨3, 4, 3, ⟨6, 4⟩, ⟨6, 6⟩⟩,
    ⟨6, 5, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_1 : Template :=
  ⟨(true, false), (false, true), [
    ⟨10, 9, 0, ⟨1, 2⟩, ⟨1, 4⟩⟩,
    ⟨11, 12, 0, ⟨2, 2⟩, ⟨2, 4⟩⟩,
    ⟨7, 13, 0, ⟨3, 2⟩, ⟨4, 2⟩⟩,
    ⟨2, 1, 1, ⟨5, 0⟩, ⟨5, 2⟩⟩,
    ⟨3, 4, 1, ⟨6, 0⟩, ⟨6, 2⟩⟩,
    ⟨6, 5, 1, ⟨7, 0⟩, ⟨7, 2⟩⟩,
    ⟨2, 1, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨3, 4, 3, ⟨6, 4⟩, ⟨6, 6⟩⟩,
    ⟨6, 5, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_2 : Template :=
  ⟨(true, false), (true, false), [
    ⟨10, 3, 0, ⟨0, 3⟩, ⟨2, 2⟩⟩,
    ⟨6, 5, 0, ⟨3, 0⟩, ⟨3, 2⟩⟩,
    ⟨2, 1, 2, ⟨1, 4⟩, ⟨1, 6⟩⟩,
    ⟨10, 3, 2, ⟨0, 7⟩, ⟨2, 6⟩⟩,
    ⟨6, 5, 2, ⟨3, 4⟩, ⟨3, 6⟩⟩,
    ⟨14, 7, 2, ⟨2, 7⟩, ⟨4, 6⟩⟩,
    ⟨2, 1, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨10, 3, 3, ⟨4, 7⟩, ⟨6, 6⟩⟩,
    ⟨6, 5, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_3 : Template :=
  ⟨(true, false), (true, true), [
    ⟨3, 9, 0, ⟨1, 2⟩, ⟨2, 2⟩⟩,
    ⟨6, 5, 0, ⟨3, 0⟩, ⟨3, 2⟩⟩,
    ⟨2, 1, 2, ⟨1, 4⟩, ⟨1, 6⟩⟩,
    ⟨7, 13, 0, ⟨3, 2⟩, ⟨4, 2⟩⟩,
    ⟨2, 1, 1, ⟨5, 0⟩, ⟨5, 2⟩⟩,
    ⟨6, 5, 2, ⟨3, 4⟩, ⟨3, 6⟩⟩,
    ⟨3, 9, 1, ⟨5, 2⟩, ⟨6, 2⟩⟩,
    ⟨6, 5, 1, ⟨7, 0⟩, ⟨7, 2⟩⟩,
    ⟨2, 1, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨14, 13, 1, ⟨7, 2⟩, ⟨7, 4⟩⟩,
    ⟨3, 9, 3, ⟨5, 6⟩, ⟨6, 6⟩⟩,
    ⟨6, 5, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_4 : Template :=
  ⟨(false, true), (false, false), [
    ⟨9, 10, 0, ⟨1, 2⟩, ⟨1, 4⟩⟩,
    ⟨12, 11, 0, ⟨2, 2⟩, ⟨2, 4⟩⟩,
    ⟨1, 3, 2, ⟨1, 5⟩, ⟨2, 5⟩⟩,
    ⟨9, 10, 2, ⟨1, 6⟩, ⟨1, 8⟩⟩,
    ⟨12, 11, 2, ⟨2, 6⟩, ⟨2, 8⟩⟩,
    ⟨7, 13, 2, ⟨3, 6⟩, ⟨4, 6⟩⟩,
    ⟨1, 2, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨4, 3, 3, ⟨6, 4⟩, ⟨6, 6⟩⟩,
    ⟨5, 6, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_5 : Template :=
  ⟨(false, true), (false, true), [
    ⟨9, 10, 0, ⟨1, 2⟩, ⟨1, 4⟩⟩,
    ⟨12, 11, 0, ⟨2, 2⟩, ⟨2, 4⟩⟩,
    ⟨1, 3, 2, ⟨1, 5⟩, ⟨2, 5⟩⟩,
    ⟨9, 10, 2, ⟨1, 6⟩, ⟨1, 8⟩⟩,
    ⟨12, 11, 2, ⟨2, 6⟩, ⟨2, 8⟩⟩,
    ⟨13, 14, 2, ⟨3, 6⟩, ⟨3, 8⟩⟩,
    ⟨1, 2, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨4, 3, 3, ⟨6, 4⟩, ⟨6, 6⟩⟩,
    ⟨5, 6, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_6 : Template :=
  ⟨(false, true), (true, false), [
    ⟨3, 9, 0, ⟨1, 2⟩, ⟨2, 2⟩⟩,
    ⟨5, 6, 0, ⟨3, 0⟩, ⟨3, 2⟩⟩,
    ⟨1, 2, 2, ⟨1, 4⟩, ⟨1, 6⟩⟩,
    ⟨1, 3, 2, ⟨1, 5⟩, ⟨2, 5⟩⟩,
    ⟨3, 9, 2, ⟨1, 6⟩, ⟨2, 6⟩⟩,
    ⟨5, 6, 2, ⟨3, 4⟩, ⟨3, 6⟩⟩,
    ⟨3, 9, 1, ⟨5, 2⟩, ⟨6, 2⟩⟩,
    ⟨5, 6, 1, ⟨7, 0⟩, ⟨7, 2⟩⟩,
    ⟨1, 2, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨1, 3, 3, ⟨5, 5⟩, ⟨6, 5⟩⟩,
    ⟨3, 9, 3, ⟨5, 6⟩, ⟨6, 6⟩⟩,
    ⟨5, 6, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_7 : Template :=
  ⟨(false, true), (true, true), [
    ⟨8, 10, 0, ⟨0, 3⟩, ⟨1, 3⟩⟩,
    ⟨6, 9, 0, ⟨2, 1⟩, ⟨2, 3⟩⟩,
    ⟨1, 2, 2, ⟨1, 4⟩, ⟨1, 6⟩⟩,
    ⟨8, 10, 2, ⟨0, 7⟩, ⟨1, 7⟩⟩,
    ⟨4, 6, 2, ⟨2, 5⟩, ⟨3, 5⟩⟩,
    ⟨8, 10, 1, ⟨4, 3⟩, ⟨5, 3⟩⟩,
    ⟨6, 9, 1, ⟨6, 1⟩, ⟨6, 3⟩⟩,
    ⟨1, 2, 3, ⟨5, 4⟩, ⟨5, 6⟩⟩,
    ⟨1, 3, 3, ⟨5, 5⟩, ⟨6, 5⟩⟩,
    ⟨9, 10, 3, ⟨5, 6⟩, ⟨5, 8⟩⟩,
    ⟨5, 6, 3, ⟨7, 4⟩, ⟨7, 6⟩⟩
  ]⟩

def template_8 : Template :=
  ⟨(true, true), (false, false), [
    ⟨3, 9, 0, ⟨1, 2⟩, ⟨2, 2⟩⟩,
    ⟨6, 11, 0, ⟨1, 3⟩, ⟨3, 2⟩⟩,
    ⟨0, 1, 2, ⟨1, 4⟩, ⟨1, 5⟩⟩,
    ⟨1, 8, 2, ⟨0, 6⟩, ⟨2, 5⟩⟩,
    ⟨3, 9, 2, ⟨1, 6⟩, ⟨2, 6⟩⟩,
    ⟨6, 11, 2, ⟨1, 7⟩, ⟨3, 6⟩⟩,
    ⟨7, 14, 2, ⟨2, 7⟩, ⟨4, 6⟩⟩,
    ⟨0, 1, 3, ⟨5, 4⟩, ⟨5, 5⟩⟩,
    ⟨1, 8, 3, ⟨4, 6⟩, ⟨6, 5⟩⟩,
    ⟨3, 9, 3, ⟨5, 6⟩, ⟨6, 6⟩⟩,
    ⟨6, 11, 3, ⟨5, 7⟩, ⟨7, 6⟩⟩
  ]⟩

def template_9 : Template :=
  ⟨(true, true), (false, true), [
    ⟨3, 8, 0, ⟨1, 1⟩, ⟨1, 3⟩⟩,
    ⟨6, 9, 0, ⟨2, 1⟩, ⟨2, 3⟩⟩,
    ⟨7, 11, 0, ⟨3, 1⟩, ⟨2, 4⟩⟩,
    ⟨1, 3, 2, ⟨1, 5⟩, ⟨2, 5⟩⟩,
    ⟨13, 15, 0, ⟨3, 3⟩, ⟨4, 3⟩⟩,
    ⟨3, 8, 1, ⟨5, 1⟩, ⟨5, 3⟩⟩,
    ⟨6, 9, 1, ⟨6, 1⟩, ⟨6, 3⟩⟩,
    ⟨7, 11, 1, ⟨7, 1⟩, ⟨6, 4⟩⟩,
    ⟨3, 8, 3, ⟨5, 5⟩, ⟨5, 7⟩⟩,
    ⟨6, 9, 3, ⟨6, 5⟩, ⟨6, 7⟩⟩,
    ⟨5, 7, 3, ⟨7, 5⟩, ⟨8, 5⟩⟩
  ]⟩

def template_10 : Template :=
  ⟨(true, true), (true, false), [
    ⟨3, 4, 0, ⟨2, 0⟩, ⟨2, 2⟩⟩,
    ⟨4, 5, 0, ⟨3, 0⟩, ⟨3, 1⟩⟩,
    ⟨5, 12, 0, ⟨2, 2⟩, ⟨4, 1⟩⟩,
    ⟨7, 13, 0, ⟨3, 2⟩, ⟨4, 2⟩⟩,
    ⟨0, 1, 1, ⟨5, 0⟩, ⟨5, 1⟩⟩,
    ⟨1, 8, 1, ⟨4, 2⟩, ⟨6, 1⟩⟩,
    ⟨3, 4, 1, ⟨6, 0⟩, ⟨6, 2⟩⟩,
    ⟨4, 5, 1, ⟨7, 0⟩, ⟨7, 1⟩⟩,
    ⟨5, 12, 1, ⟨6, 2⟩, ⟨8, 1⟩⟩,
    ⟨7, 13, 1, ⟨7, 2⟩, ⟨8, 2⟩⟩,
    ⟨3, 4, 3, ⟨6, 4⟩, ⟨6, 6⟩⟩,
    ⟨4, 5, 3, ⟨7, 4⟩, ⟨7, 5⟩⟩,
    ⟨5, 12, 3, ⟨6, 6⟩, ⟨8, 5⟩⟩
  ]⟩

def template_11 : Template :=
  ⟨(true, true), (true, true), [
    ⟨3, 4, 0, ⟨2, 0⟩, ⟨2, 2⟩⟩,
    ⟨6, 11, 0, ⟨1, 3⟩, ⟨3, 2⟩⟩,
    ⟨7, 12, 0, ⟨3, 1⟩, ⟨3, 3⟩⟩,
    ⟨3, 4, 2, ⟨2, 4⟩, ⟨2, 6⟩⟩,
    ⟨6, 11, 2, ⟨1, 7⟩, ⟨3, 6⟩⟩,
    ⟨3, 4, 1, ⟨6, 0⟩, ⟨6, 2⟩⟩,
    ⟨6, 11, 1, ⟨5, 3⟩, ⟨7, 2⟩⟩,
    ⟨7, 12, 1, ⟨7, 1⟩, ⟨7, 3⟩⟩,
    ⟨3, 4, 3, ⟨6, 4⟩, ⟨6, 6⟩⟩,
    ⟨6, 11, 3, ⟨5, 7⟩, ⟨7, 6⟩⟩
  ]⟩

def templates : List Template :=
  [template_0, template_1, template_2, template_3, template_4, template_5, template_6, template_7, template_8, template_9, template_10, template_11]

theorem certificate_checked : checkCertificate templates = true := by
  decide +kernel

theorem certificate_correct : MathematicallyCorrect templates :=
  checkCertificate_sound templates certificate_checked

theorem all_templates_checked : ∀ t ∈ templates, ChainChecks t := by
  decide +kernel

theorem all_templates_correct (t : Template) (ht : t ∈ templates)
    (p q : ℤ) (hqp : q < p) (hpq : p < 2*q) : ChainMeaning t p q :=
  chain_sound t (all_templates_checked t ht) p q hqp hpq

theorem certificate_counts : templates.length = 12 ∧
    (templates.map (fun t => t.chain.length)).sum = 125 ∧
    (templates.map (fun t => t.chain.length - 1)).sum = 113 := by
  decide +kernel

end Dyadic354.Certificate
end

section
namespace Dyadic354
namespace Mesh

def Consecutive (W : Finset ℤ) (a b : ℤ) : Prop :=
  a ∈ W ∧ b ∈ W ∧ a < b ∧ ∀ w ∈ W, a < w → b  ≤  w

instance (W : Finset ℤ) (a b : ℤ) : Decidable (Consecutive W a b) := by
  unfold Consecutive
  infer_instance

def gap (W : Finset ℤ) : ℕ :=
  (W.product W).sup (fun ab => if Consecutive W ab.1 ab.2 then (ab.2-ab.1).toNat else 0)

def span (W : Finset ℤ) (hW : W.Nonempty) : ℤ := W.max' hW - W.min' hW

def Encloses (W : Finset ℤ) (lo hi : ℤ) : Prop :=
  lo ∈ W ∧ hi ∈ W ∧ ∀ w ∈ W, lo  ≤  w ∧ w  ≤  hi

def MeshOn (W : Finset ℤ) (lo hi : ℤ) (k : ℕ) : Prop :=
  Encloses W lo hi ∧
    ∀ z : ℤ, lo  ≤  z → z  ≤  hi → ∃ w ∈ W, z  ≤  w ∧ w < z+(k : ℤ)

theorem gap_le_iff (W : Finset ℤ) (k : ℕ) :
    gap W  ≤  k ↔ ∀ a b, Consecutive W a b → b-a  ≤  (k : ℤ) := by
  unfold gap
  rw [Finset.sup_le_iff]
  constructor
  · intro h a b hab
    have he := h (a,b) (Finset.mem_product.mpr ⟨hab.1, hab.2.1⟩)
    simp only [if_pos hab] at he
    omega
  · intro h ab _hab
    by_cases hc : Consecutive W ab.1 ab.2
    · simp only [if_pos hc]
      have := h ab.1 ab.2 hc
      omega
    · simp [hc]

theorem gap_empty : gap ∅ = 0 := by simp [gap]

theorem gap_singleton (a : ℤ) : gap {a} = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (gap_le_iff _ 0).2
  intro x y h
  have hx : x = a := by simpa using h.1
  have hy : y = a := by simpa using h.2.1
  have := h.2.2.1
  omega

theorem encloses_min_max (W : Finset ℤ) (hW : W.Nonempty) :
    Encloses W (W.min' hW) (W.max' hW) := by
  refine ⟨W.min'_mem hW, W.max'_mem hW, ?_⟩
  intro w hw
  exact ⟨W.min'_le w hw, W.le_max' w hw⟩

theorem span_of_encloses (W : Finset ℤ) (hW : W.Nonempty) (lo hi : ℤ)
    (he : Encloses W lo hi) : span W hW = hi-lo := by
  have hl : W.min' hW = lo :=
    le_antisymm (W.min'_le lo he.1) (he.2.2 _ (W.min'_mem hW)).1
  have hu : W.max' hW = hi :=
    le_antisymm (he.2.2 _ (W.max'_mem hW)).2 (W.le_max' hi he.2.1)
  simp [span, hl, hu]

theorem span_singleton (a : ℤ) : span {a} (Finset.singleton_nonempty a) = 0 := by
  simp [span]

theorem meshOn_gap_le (W : Finset ℤ) (lo hi : ℤ) (k : ℕ)
    (hm : MeshOn W lo hi k) : gap W  ≤  k := by
  apply (gap_le_iff W k).2
  intro a b hab
  have ha := (hm.1.2.2 a hab.1).1
  have hb := (hm.1.2.2 b hab.2.1).2
  obtain ⟨w, hw, haw, hwk⟩ := hm.2 (a+1) (by omega) (by have := hab.2.2.1; omega)
  have hbw := hab.2.2.2 w hw (by omega)
  omega

theorem meshOn_of_gap_le (W : Finset ℤ) (lo hi : ℤ) (k : ℕ)
    (he : Encloses W lo hi) (hk : 0 < k) (hg : gap W  ≤  k) : MeshOn W lo hi k := by
  refine ⟨he, ?_⟩
  intro z hlz hzu
  let B := W.filter (fun w => z  ≤  w)
  have hB : B.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨he.2.1, hzu⟩⟩
  let b := B.min' hB
  have hb : b ∈ B := B.min'_mem hB
  have hbW : b ∈ W := (Finset.mem_filter.mp hb).1
  have hzb : z  ≤  b := (Finset.mem_filter.mp hb).2
  have bmin : ∀ w ∈ W, z  ≤  w → b  ≤  w := by
    intro w hw hzw
    exact B.min'_le w (Finset.mem_filter.mpr ⟨hw, hzw⟩)
  refine ⟨b, hbW, hzb, ?_⟩
  by_cases heq : b = z
  · omega
  · have hloz : lo < z := by
      by_contra hn
      have hb0 := bmin lo he.1 (by omega)
      omega
    let A := W.filter (fun w => w < z)
    have hA : A.Nonempty := ⟨lo, Finset.mem_filter.mpr ⟨he.1, hloz⟩⟩
    let a := A.max' hA
    have ha : a ∈ A := A.max'_mem hA
    have haW : a ∈ W := (Finset.mem_filter.mp ha).1
    have haz : a < z := (Finset.mem_filter.mp ha).2
    have hab : Consecutive W a b := by
      refine ⟨haW, hbW, by omega, ?_⟩
      intro w hw haw
      by_cases hwz : w < z
      · have hwa := A.le_max' w (Finset.mem_filter.mpr ⟨hw, hwz⟩)
        omega
      · exact bmin w hw (by omega)
    have hgap := (gap_le_iff W k).1 hg a b hab
    omega

theorem meshOn_iff_gap_le (W : Finset ℤ) (lo hi : ℤ) (k : ℕ)
    (he : Encloses W lo hi) (hk : 0 < k) : MeshOn W lo hi k ↔ gap W  ≤  k :=
  ⟨meshOn_gap_le W lo hi k, meshOn_of_gap_le W lo hi k he hk⟩

theorem gap_positive_of_encloses (W : Finset ℤ) (lo hi : ℤ)
    (he : Encloses W lo hi) (hlt : lo < hi) : 0 < gap W := by
  let B := W.filter (fun w => lo < w)
  have hB : B.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨he.2.1, hlt⟩⟩
  let b := B.min' hB
  have hb := Finset.mem_filter.mp (B.min'_mem hB)
  have hc : Consecutive W lo b := by
    refine ⟨he.1, hb.1, hb.2, ?_⟩
    intro w hw hlw
    exact B.min'_le w (Finset.mem_filter.mpr ⟨hw, hlw⟩)
  have := (gap_le_iff W (gap W)).1 (le_refl _) lo b hc
  omega

def translate (W : Finset ℤ) (c : ℤ) : Finset ℤ := W.image (fun w => w+c)

theorem meshOn_translate_union (W : Finset ℤ) (lo hi c : ℤ) (k : ℕ)
    (hm : MeshOn W lo hi k) (hc : 0  ≤  c) (hspan : c  ≤  hi-lo) :
    MeshOn (W ∪ translate W c) lo (hi+c) k := by
  have bounds : Encloses (W ∪ translate W c) lo (hi+c) := by
    refine ⟨Finset.mem_union_left _ hm.1.1, ?_, ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨hi, hm.1.2.1, rfl⟩)
    · intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · have := hm.1.2.2 w hw
        constructor <;> omega
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have := hm.1.2.2 v hv
        constructor <;> omega
  refine ⟨bounds, ?_⟩
  intro z hlz hzu
  by_cases hz : z  ≤  hi
  · obtain ⟨w, hw, hzw, hwk⟩ := hm.2 z hlz hz
    exact ⟨w, Finset.mem_union_left _ hw, hzw, hwk⟩
  · obtain ⟨w, hw, hzw, hwk⟩ := hm.2 (z-c) (by omega) (by omega)
    exact ⟨w+c, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩),
      by omega, by omega⟩

theorem translate_union_nonempty (W : Finset ℤ) (hW : W.Nonempty) (c : ℤ) :
    (W ∪ translate W c).Nonempty := hW.mono Finset.subset_union_left

theorem translate_union_gap_span (W : Finset ℤ) (hW : W.Nonempty) (c : ℤ) (k : ℕ)
    (hc : 0 < c) (hs : c  ≤  span W hW) (hg : gap W  ≤  k) :
    gap (W ∪ translate W c)  ≤  k ∧
    span (W ∪ translate W c) (translate_union_nonempty W hW c) = span W hW+c := by
  have he := encloses_min_max W hW
  have hlt : W.min' hW < W.max' hW := by unfold span at hs; omega
  have hk : 0 < k := lt_of_lt_of_le (gap_positive_of_encloses W _ _ he hlt) hg
  have hm := meshOn_of_gap_le W _ _ k he hk hg
  have hu := meshOn_translate_union W _ _ c k hm (le_of_lt hc) hs
  refine ⟨meshOn_gap_le _ _ _ _ hu, ?_⟩
  rw [span_of_encloses _ _ _ _ hu.1]
  unfold span
  omega

def residues (W : Finset ℤ) (m : ℕ) : Finset (ZMod m) := W.image (fun w : ℤ => (w : ZMod m))

theorem residues_nonempty (W : Finset ℤ) (hW : W.Nonempty) (m : ℕ) :
    (residues W m).Nonempty := hW.image _

theorem projection_window_bound (W : Finset ℤ) (lo hi : ℤ) (k m : ℕ) [NeZero m]
    (hm : MeshOn W lo hi k) (hs : (m : ℤ)  ≤  hi-lo) :
    CyclicGaps.GapBound (CyclicGaps.lift (residues W m)) (k-1) := by
  intro a
  let r : ZMod m := ((a-lo : ℤ) : ZMod m)
  let z : ℤ := lo + (r.val : ℤ)
  have hr := ZMod.val_lt r
  have hzl : lo  ≤  z := by dsimp [z]; omega
  have hzh : z  ≤  hi := by dsimp [z]; omega
  have hcast : (z : ZMod m) = (a : ZMod m) := by
    dsimp [z]
    simp [r, Int.cast_add, Int.cast_sub]
  obtain ⟨w, hw, hzw, hwk⟩ := hm.2 z hzl hzh
  let i := (w-z).toNat
  have he : (i : ℤ) = w-z := Int.toNat_of_nonneg (by omega)
  refine ⟨i, by omega, ?_⟩
  change ((a + (i : ℤ) : ℤ) : ZMod m) ∈ residues W m
  apply Finset.mem_image.mpr
  refine ⟨w, hw, ?_⟩
  have hwEq : w = z + (i : ℤ) := by omega
  calc
    (w : ZMod m) = (z : ZMod m) + ((i : ℤ) : ZMod m) := by
      rw [hwEq]
      exact Int.cast_add z (i : ℤ)
    _ = (a : ZMod m) + ((i : ℤ) : ZMod m) :=
      congrArg (fun x : ZMod m => x + ((i : ℤ) : ZMod m)) hcast
    _ = ((a + (i : ℤ) : ℤ) : ZMod m) := (Int.cast_add a (i : ℤ)).symm

theorem projection_gap (W : Finset ℤ) (hW : W.Nonempty) (k m : ℕ) [NeZero m]
    (hs : (m : ℤ)  ≤  span W hW) (hg : gap W  ≤  k) :
    CyclicGaps.gap (residues W m) (residues_nonempty W hW m)  ≤  k-1 := by
  have he := encloses_min_max W hW
  have hmpos : 0 < m := NeZero.pos m
  have hlt : W.min' hW < W.max' hW := by unfold span at hs; omega
  have hk := lt_of_lt_of_le (gap_positive_of_encloses W _ _ he hlt) hg
  have hm := meshOn_of_gap_le W _ _ k he hk hg
  apply (CyclicGaps.gap_le_iff _ _ _).2
  exact projection_window_bound W _ _ k m hm hs

def extend (W : Finset ℤ) (c : ℕ → ℤ) : ℕ → Finset ℤ
  | 0 => W
  | n+1 => extend W c n ∪ translate (extend W c n) (c n)

theorem extend_nonempty (W : Finset ℤ) (hW : W.Nonempty) (c : ℕ → ℤ) :
    ∀ n, (extend W c n).Nonempty
  | 0 => hW
  | n+1 => translate_union_nonempty _ (extend_nonempty W hW c n) (c n)

theorem propagate_iterate (W : Finset ℤ) (hW : W.Nonempty) (c : ℕ → ℤ) (k : ℕ)
    (hc : ∀ n, 0 < c n) (hd : ∀ n, c (n+1)  ≤  2*c n)
    (hs : c 0  ≤  span W hW) (hg : gap W  ≤  k) :
    ∀ n, gap (extend W c n)  ≤  k ∧
      c n  ≤  span (extend W c n) (extend_nonempty W hW c n) ∧
      span (extend W c n) (extend_nonempty W hW c n) = span W hW + ∑ i ∈ Finset.range n, c i := by
  intro n
  induction n with
  | zero => simpa [extend] using And.intro hg hs
  | succ n ih =>
    obtain ⟨hu, hspan⟩ := translate_union_gap_span (extend W c n)
      (extend_nonempty W hW c n) (c n) k (hc n) ih.2.1 ih.1
    change gap (extend W c n ∪ translate (extend W c n) (c n))  ≤  k ∧ _
    refine ⟨hu, ?_, ?_⟩
    · change c (n+1)  ≤  span (extend W c n ∪ translate (extend W c n) (c n)) _
      rw [hspan]
      have := hd n
      have := ih.2.1
      omega
    · change span (extend W c n ∪ translate (extend W c n) (c n)) _ = _
      rw [hspan, ih.2.2, Finset.sum_range_succ]
      omega

end Mesh
end Dyadic354
end

section
namespace Dyadic354.InitialMesh

open NodeRepresentations

def threshold (p q : ℤ) : ℤ := 2 * q * (p - 1) + 4 * (p + q) + 64

def leftEnd (d K p q S : ℤ) : ℤ := d * K * (p + 2 * q) + margin d p q S
def rightEnd (d K p q S : ℤ) : ℤ := d * K * (7 * p + 6 * q) - margin d p q S

theorem margin_budget (d K p q S : ℤ) (hd : 0 < d)
    (hS : S  ≤  d * (p + q) - 1) (hK : threshold p q  ≤  K) :
    64 * d - 42  ≤  d * K - 2 * margin d p q S ∧
    22 * d  ≤  d * K - 2 * margin d p q S := by
  have hmul := mul_le_mul_of_nonneg_left hK (le_of_lt hd)
  dsimp [threshold] at hmul
  dsimp [margin]
  constructor <;> nlinarith

theorem trimmed_chain_covers (t : Certificate.Template) (p q Q B a : ℤ) (k : ℕ)
    (ht : Certificate.ChainMeaning t p q) (hQ : 0  ≤  Q)
    (hbudget : (k : ℤ) - 1  ≤  Q - 2 * B)
    (halo : Q * (p + 2 * q) + B  ≤  a)
    (hahi : a + (k : ℤ) - 1  ≤  Q * (7 * p + 6 * q) - B) :
    ∃ i : Fin t.chain.length,
      Q * (Certificate.nodeAt t i.val).lo.eval p q + B  ≤  a ∧
      a + (k : ℤ) - 1  ≤  Q * (Certificate.nodeAt t i.val).hi.eval p q - B := by
  obtain ⟨hn, _, hlinks, hfirst, hlast, _⟩ := ht
  have links : ∀ i < t.chain.length - 1,
      Q * (Certificate.nodeAt t (i + 1)).lo.eval p q + B  ≤ 
      Q * (Certificate.nodeAt t i).hi.eval p q - B - (k : ℤ) + 1 := by
    intro i hi
    have hlink := (hlinks ⟨i, hi⟩).1
    change (Certificate.nodeAt t (i + 1)).lo.eval p q <
      (Certificate.nodeAt t i).hi.eval p q at hlink
    have hsep : (Certificate.nodeAt t (i + 1)).lo.eval p q + 1  ≤ 
        (Certificate.nodeAt t i).hi.eval p q := by omega
    have hmul := mul_le_mul_of_nonneg_left hsep hQ
    nlinarith
  have hstart : Q * (Certificate.nodeAt t 0).lo.eval p q + B  ≤  a := by
    have hmul := mul_le_mul_of_nonneg_left hfirst hQ
    omega
  have hend : a  ≤  Q * (Certificate.nodeAt t (t.chain.length - 1)).hi.eval p q - B -
      (k : ℤ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlast hQ
    omega
  obtain ⟨i, hi, hil, hiu⟩ := Certificate.interval_chain_covers
    (fun i => Q * (Certificate.nodeAt t i).lo.eval p q + B)
    (fun i => Q * (Certificate.nodeAt t i).hi.eval p q - B - (k : ℤ) + 1)
    (t.chain.length - 1) links a hstart hend
  refine ⟨⟨i, by omega⟩, hil, ?_⟩
  change a + (k : ℤ) - 1  ≤  Q * (Certificate.nodeAt t i).hi.eval p q - B
  omega

theorem chain_windows (n ℓ d : ℕ) [NeZero d] (old : Fin (2 * n) → ℤ)
    (t : Certificate.Template) (third : Certificate.Digits) (p q S a : ℤ) (k : ℕ)
    (hq : 0 < q) (hqp : q < p) (hK : p  ≤  (2 : ℤ) ^ ℓ) (hcop : IsCoprime p q)
    (hbounds : ∀ f, IsSubsetSum old f → 0  ≤  f ∧ f  ≤  S)
    (ht : Certificate.ChainMeaning t p q) (hk : 0 < k)
    (hg : CyclicGaps.gap (oldResidues n d old) (oldResidues_nonempty n d old)  ≤  k)
    (hbudget : (k : ℤ) - 1  ≤  (d : ℤ) * (2 : ℤ) ^ ℓ - 2 * margin d p q S)
    (halo : leftEnd d (2 ^ ℓ) p q S  ≤  a)
    (hahi : a + (k : ℤ) - 1  ≤  rightEnd d (2 ^ ℓ) p q S) :
    ∃ z, IsSubsetSum (Representations.packedWeights n ℓ old t.first t.second third d p q) z ∧
      a  ≤  z ∧ z < a + (k : ℤ) := by
  obtain ⟨i, hil, hiu⟩ := trimmed_chain_covers t p q (d * (2 : ℤ) ^ ℓ)
    (margin d p q S) a k ht (by positivity) hbudget halo hahi
  exact node_window n ℓ d old t.first t.second third (Certificate.nodeAt t i.val)
    p q S a k hq hqp hK hcop hbounds (ht.2.1 i) hk hg hil hiu

theorem mesh_from_windows (P : Finset ℤ) (lo hi : ℤ) (k : ℕ)
    (hlen : lo + (k : ℤ) - 1  ≤  hi)
    (hw : ∀ a : ℤ, lo  ≤  a → a + (k : ℤ) - 1  ≤  hi →
      ∃ z ∈ P, a  ≤  z ∧ z < a + (k : ℤ)) :
    let W := P.filter (fun z => lo  ≤  z ∧ z  ≤  hi)
    ∃ hW : W.Nonempty, W.min' hW  ≤  lo + (k : ℤ) - 1 ∧
      hi - (k : ℤ) + 1  ≤  W.max' hW ∧ Mesh.gap W  ≤  k ∧
      hi - lo - 2 * ((k : ℤ) - 1)  ≤  Mesh.span W hW := by
  let W := P.filter (fun z => lo  ≤  z ∧ z  ≤  hi)
  change ∃ hW : W.Nonempty, W.min' hW  ≤  lo + (k : ℤ) - 1 ∧
    hi - (k : ℤ) + 1  ≤  W.max' hW ∧ Mesh.gap W  ≤  k ∧
    hi - lo - 2 * ((k : ℤ) - 1)  ≤  Mesh.span W hW
  obtain ⟨u, hu, hlu, huk⟩ := hw lo (le_refl _) hlen
  have huW : u ∈ W := Finset.mem_filter.mpr ⟨hu, hlu, by omega⟩
  have hW : W.Nonempty := ⟨u, huW⟩
  obtain ⟨v, hv, hlv, hvk⟩ := hw (hi - (k : ℤ) + 1) (by omega) (by omega)
  have hvW : v ∈ W := Finset.mem_filter.mpr ⟨hv, by omega, by omega⟩
  have hmin := W.min'_le u huW
  have hmax := W.le_max' v hvW
  refine ⟨hW, by omega, by omega, ?_, ?_⟩
  · apply (Mesh.gap_le_iff W k).mpr
    intro a b hab
    have ha := (Finset.mem_filter.mp hab.1).2
    have hb := (Finset.mem_filter.mp hab.2.1).2
    by_cases hfit : a + (k : ℤ)  ≤  hi
    · obtain ⟨z, hz, haz, hzk⟩ := hw (a + 1) (by omega) (by omega)
      have hzW : z ∈ W := Finset.mem_filter.mpr ⟨hz, by omega, by omega⟩
      have hbz := hab.2.2.2 z hzW (by omega)
      omega
    · omega
  · dsimp [Mesh.span]
    omega

theorem span_budget (d K p q S : ℤ) (k : ℕ) (hd : 0 < d)
    (hq : 0 < q) (hqp : q < p) (hK : 0  ≤  K) (hk : (k : ℤ)  ≤  d)
    (hbudget : 22 * d  ≤  d * K - 2 * margin d p q S) :
    leftEnd d K p q S + (k : ℤ) - 1  ≤  rightEnd d K p q S ∧
    8 * d * K * q + 15 <
      rightEnd d K p q S - leftEnd d K p q S - 2 * ((k : ℤ) - 1) := by
  have hQ : 0  ≤  d * K := mul_nonneg (le_of_lt hd) hK
  have hsep : 1  ≤  6 * p - 4 * q := by omega
  have hmul := mul_le_mul_of_nonneg_left hsep hQ
  have hweight : 0  ≤  d * K * q := mul_nonneg hQ (le_of_lt hq)
  dsimp [leftEnd, rightEnd]
  constructor <;> nlinarith

theorem certificate_initial_mesh (n ℓ d : ℕ) [NeZero d] (old : Fin (2 * n) → ℤ)
    (first second third : Certificate.Digits) (p q : ℤ)
    (hfirst : first ≠ (false, false)) (hq : 0 < q) (hqp : q < p) (hpq : p < 2 * q)
    (hcop : IsCoprime p q) (hpos : ∀ i, 0  ≤  old i)
    (hS : (∑ i, old i) < (d : ℤ) * (p + q))
    (hK : threshold p q  ≤  (2 : ℤ) ^ ℓ) :
    let S := ∑ i, old i
    let k := max 1 (CyclicGaps.gap (oldResidues n d old) (oldResidues_nonempty n d old))
    let P := finiteSubsetSums (Representations.packedWeights n ℓ old first second third d p q)
      Finset.univ
    let W := P.filter (fun z => leftEnd d (2 ^ ℓ) p q S  ≤  z ∧ z  ≤  rightEnd d (2 ^ ℓ) p q S)
    ∃ hW : W.Nonempty, Mesh.gap W  ≤  k ∧
      rightEnd d (2 ^ ℓ) p q S - leftEnd d (2 ^ ℓ) p q S - 2 * ((k : ℤ) - 1)  ≤ 
        Mesh.span W hW ∧
      8 * (d : ℤ) * (2 : ℤ) ^ ℓ * q + 15 < Mesh.span W hW := by
  let S := ∑ i, old i
  let k := max 1 (CyclicGaps.gap (oldResidues n d old) (oldResidues_nonempty n d old))
  let P := finiteSubsetSums (Representations.packedWeights n ℓ old first second third d p q)
    Finset.univ
  have hd : (0 : ℤ) < d := by exact_mod_cast NeZero.pos d
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hgd := CyclicGaps.gap_lt_modulus (oldResidues n d old) (oldResidues_nonempty n d old)
  have hkd : (k : ℤ)  ≤  d := by dsimp [k]; omega
  have hg : CyclicGaps.gap (oldResidues n d old) (oldResidues_nonempty n d old)  ≤  k :=
    le_max_right _ _
  have hbudget := (margin_budget d (2 ^ ℓ) p q S hd (by omega) hK).2
  have hKp : p  ≤  (2 : ℤ) ^ ℓ := by
    have hprod : 0  ≤  q * (p - 1) := mul_nonneg (le_of_lt hq) (by omega)
    dsimp [threshold] at hK
    nlinarith
  have hb := span_budget d (2 ^ ℓ) p q S k hd hq hqp (by positivity) hkd hbudget
  have hw : ∀ a : ℤ, leftEnd d (2 ^ ℓ) p q S  ≤  a →
      a + (k : ℤ) - 1  ≤  rightEnd d (2 ^ ℓ) p q S →
      ∃ z ∈ P, a  ≤  z ∧ z < a + (k : ℤ) := by
    intro a halo hahi
    obtain ⟨t, _, hf, hs, ht⟩ := Certificate.certificate_correct first second hfirst p q hq hqp hpq
    obtain ⟨z, hz, hza, hzk⟩ := chain_windows n ℓ d old t third p q S a k hq hqp hKp hcop
      (old_sum_bounds n old hpos) ht hk hg (by omega) halo hahi
    rw [hf, hs] at hz
    obtain ⟨s, he⟩ := hz
    exact ⟨z, (mem_finiteSubsetSums _ _ _).mpr ⟨s, Finset.subset_univ _, he⟩, hza, hzk⟩
  obtain ⟨hW, _, _, hgap, hspan⟩ := mesh_from_windows P
    (leftEnd d (2 ^ ℓ) p q S) (rightEnd d (2 ^ ℓ) p q S) k hb.1 hw
  exact ⟨hW, hgap, hspan, lt_of_lt_of_le hb.2 hspan⟩

theorem prefix_initial_mesh (n ℓ d : ℕ) [NeZero d] (v : ℕ → ℤ)
    (first second third : Certificate.Digits) (p q : ℤ)
    (hfirst : first ≠ (false, false)) (hq : 0 < q) (hqp : q < p) (hpq : p < 2 * q)
    (hcop : IsCoprime p q) (hpos : ∀ i : Fin (2 * n), 0  ≤  v i.val)
    (hS : (∑ i : Fin (2 * n), v i.val) < (d : ℤ) * (p + q))
    (hK : threshold p q  ≤  (2 : ℤ) ^ ℓ)
    (ha : ∀ i : Fin ℓ, v (2 * n + 2 * i.val) = (d : ℤ) * p * 2 ^ i.val)
    (hb : ∀ i : Fin ℓ, v (2 * n + 2 * i.val + 1) = (d : ℤ) * q * 2 ^ i.val)
    (hsix : ∀ i : Fin 6, v (2 * n + 2 * ℓ + i.val) =
      Certificate.weights first second third d (2 ^ ℓ) p q i) :
    let old : Fin (2 * n) → ℤ := fun i => v i.val
    let k := max 1 (CyclicGaps.gap (oldResidues n d old) (oldResidues_nonempty n d old))
    ∃ W : Finset ℤ, ∃ hW : W.Nonempty,
      W  ⊆  finiteSubsetSums v (Finset.range (2 * (n + ℓ + 3))) ∧
      Mesh.gap W  ≤  k ∧ 8 * (d : ℤ) * (2 : ℤ) ^ ℓ * q + 15 < Mesh.span W hW := by
  let old : Fin (2 * n) → ℤ := fun i => v i.val
  let P := finiteSubsetSums (Representations.packedWeights n ℓ old first second third d p q)
    Finset.univ
  let W := P.filter (fun z => leftEnd d (2 ^ ℓ) p q (∑ i, old i)  ≤  z ∧
    z  ≤  rightEnd d (2 ^ ℓ) p q (∑ i, old i))
  obtain ⟨hW, hgap, _, hspan⟩ := certificate_initial_mesh n ℓ d old first second third p q
    hfirst hq hqp hpq hcop hpos hS hK
  refine ⟨W, hW, ?_, hgap, hspan⟩
  intro z hz
  have hzP : z ∈ P := (Finset.mem_filter.mp hz).1
  obtain ⟨s, _, he⟩ := (mem_finiteSubsetSums _ _ _).mp hzP
  exact Representations.packed_to_prefix n ℓ old first second third d p q v
    (Representations.packed_weights_match n ℓ v first second third d p q ha hb hsix) z ⟨s, he⟩

end Dyadic354.InitialMesh
end

section
namespace Dyadic354.PermanentMesh

def prefixSums (v : ℕ → ℤ) (N : ℕ) : Finset ℤ := finiteSubsetSums v (Finset.range N)

theorem prefix_nonempty (v : ℕ → ℤ) (N : ℕ) : (prefixSums v N).Nonempty := by
  exact ⟨0, (mem_finiteSubsetSums v _ 0).mpr ⟨∅, Finset.empty_subset _, by simp⟩⟩

theorem extend_step_subset (v : ℕ → ℤ) (N : ℕ) (W : Finset ℤ)
    (hW : W  ⊆  prefixSums v N) : W ∪ Mesh.translate W (v N)  ⊆  prefixSums v (N + 1) := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨s, hs, he⟩ := (mem_finiteSubsetSums _ _ _).mp (hW hz)
    exact (mem_finiteSubsetSums _ _ _).mpr
      ⟨s, hs.trans (Finset.range_mono (Nat.le_succ N)), he⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨s, hs, he⟩ := (mem_finiteSubsetSums _ _ _).mp (hW hw)
    have hNs : N ∉ s := fun hi => (Finset.mem_range.mp (hs hi)).false
    refine (mem_finiteSubsetSums _ _ _).mpr ⟨insert N s, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        exact Finset.mem_range.mpr (Nat.lt_succ_self N)
      · exact Finset.range_mono (Nat.le_succ N) (hs hi)
    · rw [Finset.sum_insert hNs, ← he, add_comm]

theorem extend_subset_prefix (v : ℕ → ℤ) (N : ℕ) (W : Finset ℤ)
    (hW : W  ⊆  prefixSums v N) :
    ∀ t, Mesh.extend W (fun i => v (N + i)) t  ⊆  prefixSums v (N + t) := by
  intro t
  induction t with
  | zero => simpa only [Mesh.extend, Nat.add_zero] using hW
  | succ t ih =>
      exact extend_step_subset v (N + t) _ ih

theorem gap_of_subset {m : ℕ} [NeZero m] (X Y : Finset (ZMod m))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : X  ⊆  Y) :
    CyclicGaps.gap Y hY  ≤  CyclicGaps.gap X hX := by
  apply (CyclicGaps.gap_le_iff Y hY _).mpr
  intro a
  obtain ⟨i, hi, hm⟩ := CyclicGaps.gap_spec X hX a
  exact ⟨i, hi, hXY hm⟩

theorem permanent_projection (v : ℕ → ℤ) (N : ℕ) (W : Finset ℤ)
    (hW : W.Nonempty) (k : ℕ) (hsub : W  ⊆  prefixSums v N)
    (hg : Mesh.gap W  ≤  k) (hs : v N  ≤  Mesh.span W hW)
    (hpos : ∀ t, 0 < v (N + t))
    (hdbl : ∀ t, v (N + (t + 1))  ≤  2 * v (N + t)) :
    ∀ t m : ℕ, ∀ _hm : NeZero m, (m : ℤ)  ≤  v (N + t) →
      CyclicGaps.gap (Mesh.residues (prefixSums v (N + t)) m)
        (Mesh.residues_nonempty _ (prefix_nonempty v (N + t)) m)  ≤  k - 1 := by
  intro t m hm hmv
  have hprop := Mesh.propagate_iterate W hW (fun i => v (N + i)) k hpos hdbl
    (by simpa only [Nat.add_zero] using hs) hg t
  let V := Mesh.extend W (fun i => v (N + i)) t
  have hV : V.Nonempty := Mesh.extend_nonempty W hW _ t
  have hproj := Mesh.projection_gap V hV k m (le_trans hmv hprop.2.1) hprop.1
  have hinc : Mesh.residues V m  ⊆  Mesh.residues (prefixSums v (N + t)) m := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨z, extend_subset_prefix v N W hsub t hz, rfl⟩
  exact le_trans (gap_of_subset _ _ (Mesh.residues_nonempty V hV m)
    (Mesh.residues_nonempty _ (prefix_nonempty v (N + t)) m) hinc) hproj

theorem certificate_permanent_descent (n ℓ d : ℕ) [NeZero d] (v : ℕ → ℤ)
    (first second third : Certificate.Digits) (p q : ℤ)
    (hfirst : first ≠ (false, false)) (hq : 0 < q) (hqp : q < p) (hpq : p < 2 * q)
    (hcop : IsCoprime p q) (hpos : ∀ i : Fin (2 * n), 0  ≤  v i.val)
    (hS : (∑ i : Fin (2 * n), v i.val) < (d : ℤ) * (p + q))
    (hK : InitialMesh.threshold p q  ≤  (2 : ℤ) ^ ℓ)
    (ha : ∀ i : Fin ℓ, v (2 * n + 2 * i.val) = (d : ℤ) * p * 2 ^ i.val)
    (hb : ∀ i : Fin ℓ, v (2 * n + 2 * i.val + 1) = (d : ℤ) * q * 2 ^ i.val)
    (hsix : ∀ i : Fin 6, v (2 * n + 2 * ℓ + i.val) =
      Certificate.weights first second third d (2 ^ ℓ) p q i)
    (hnext : v (2 * (n + ℓ + 3))  ≤  8 * (d : ℤ) * (2 : ℤ) ^ ℓ * q + 15)
    (hfuture : ∀ t, 0 < v (2 * (n + ℓ + 3) + t))
    (hdbl : ∀ t, v (2 * (n + ℓ + 3) + (t + 1))  ≤ 
      2 * v (2 * (n + ℓ + 3) + t)) :
    let old : Fin (2 * n) → ℤ := fun i => v i.val
    ∀ t m : ℕ, ∀ _hm : NeZero m, (m : ℤ)  ≤  v (2 * (n + ℓ + 3) + t) →
      CyclicGaps.gap (Mesh.residues (prefixSums v (2 * (n + ℓ + 3) + t)) m)
        (Mesh.residues_nonempty _ (prefix_nonempty v _) m)  ≤ 
      CyclicGaps.gap (NodeRepresentations.oldResidues n d old)
        (NodeRepresentations.oldResidues_nonempty n d old) - 1 := by
  obtain ⟨W, hW, hsub, hgap, hspan⟩ := InitialMesh.prefix_initial_mesh n ℓ d v
    first second third p q hfirst hq hqp hpq hcop hpos hS hK ha hb hsix
  dsimp only
  intro t m hm hmv
  have h := permanent_projection v (2 * (n + ℓ + 3)) W hW _ hsub hgap
    (le_trans hnext (le_of_lt hspan)) hfuture hdbl t m hm hmv
  have heq : max 1 (CyclicGaps.gap (NodeRepresentations.oldResidues n d (fun i => v i.val))
      (NodeRepresentations.oldResidues_nonempty n d (fun i => v i.val))) - 1 =
      CyclicGaps.gap (NodeRepresentations.oldResidues n d (fun i => v i.val))
        (NodeRepresentations.oldResidues_nonempty n d (fun i => v i.val)) - 1 := by omega
  rwa [heq] at h

end Dyadic354.PermanentMesh
end

section
namespace Dyadic354.PairReindex

def swapAfter (r j : ℕ) : ℕ :=
  if j < 2 * r then j else if j % 2 = 0 then j + 1 else j - 1

theorem swapAfter_before (r j : ℕ) (hj : j < 2 * r) : swapAfter r j = j := by
  simp [swapAfter, hj]

theorem swapAfter_even (r i : ℕ) :
    swapAfter r (2 * i) = if i < r then 2 * i else 2 * i + 1 := by
  by_cases h : i < r
  · simp [swapAfter, h, show 2 * i < 2 * r by omega]
  · simp [swapAfter, h, show ¬2 * i < 2 * r by omega]

theorem swapAfter_odd (r i : ℕ) :
    swapAfter r (2 * i + 1) = if i < r then 2 * i + 1 else 2 * i := by
  by_cases h : i < r
  · simp [swapAfter, h, show 2 * i + 1 < 2 * r by omega]
  · simp [swapAfter, h, show ¬2 * i + 1 < 2 * r by omega]

theorem index_cases (j : ℕ) : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega

theorem swapAfter_involutive (r : ℕ) : Function.Involutive (swapAfter r) := by
  intro j
  rcases index_cases j with h | h
  · conv_lhs => rw [h]
    rw [swapAfter_even]
    split_ifs with hj
    · rw [swapAfter_even, if_pos hj, ← h]
    · rw [swapAfter_odd, if_neg hj, ← h]
  · conv_lhs => rw [h]
    rw [swapAfter_odd]
    split_ifs with hj
    · rw [swapAfter_odd, if_pos hj, ← h]
    · rw [swapAfter_even, if_neg hj, ← h]

theorem swapAfter_injective (r : ℕ) : Function.Injective (swapAfter r) :=
  (swapAfter_involutive r).injective

theorem swapAfter_lt_iff (r j t : ℕ) : swapAfter r j < 2 * t ↔ j < 2 * t := by
  rcases index_cases j with h | h
  · conv_lhs => rw [h, swapAfter_even]
    split_ifs <;> omega
  · conv_lhs => rw [h, swapAfter_odd]
    split_ifs <;> omega

theorem prefixSums_reindex_subset (v : ℕ → ℤ) (r t : ℕ) :
    PermanentMesh.prefixSums (fun j => v (swapAfter r j)) (2 * t)  ⊆ 
      PermanentMesh.prefixSums v (2 * t) := by
  intro z hz
  obtain ⟨s, hs, he⟩ := (mem_finiteSubsetSums _ _ _).mp hz
  refine (mem_finiteSubsetSums _ _ _).mpr ⟨s.image (swapAfter r), ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr ((swapAfter_lt_iff r i t).mpr (Finset.mem_range.mp (hs hi)))
  · rw [Finset.sum_image (fun i _ j _ hij => swapAfter_injective r hij)]
    exact he

theorem prefixSums_reindex (v : ℕ → ℤ) (r t : ℕ) :
    PermanentMesh.prefixSums (fun j => v (swapAfter r j)) (2 * t) =
      PermanentMesh.prefixSums v (2 * t) := by
  apply Finset.Subset.antisymm (prefixSums_reindex_subset v r t)
  have h := prefixSums_reindex_subset (fun j => v (swapAfter r j)) r t
  have he : (fun j => v (swapAfter r (swapAfter r j))) = v := by
    funext j
    rw [swapAfter_involutive r j]
  rwa [he] at h

noncomputable def sortedTail (α β : ℝ) (r j : ℕ) : ℤ := interleave α β 2 (swapAfter r j)

theorem isSubsetSum_reindex_iff (v : ℕ → ℤ) (r : ℕ) (z : ℤ) :
    IsSubsetSum (fun j => v (swapAfter r j)) z ↔ IsSubsetSum v z := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.image (swapAfter r), ?_⟩
    rw [Finset.sum_image (fun i _ j _ hij => swapAfter_injective r hij)]
    exact hs
  · rintro ⟨s, hs⟩
    refine ⟨s.image (swapAfter r), ?_⟩
    rw [Finset.sum_image (fun i _ j _ hij => swapAfter_injective r hij)]
    have he (i : ℕ) : swapAfter r (swapAfter r i) = i := swapAfter_involutive r i
    simpa only [he] using hs

theorem indexedComplete_reindex_iff (v : ℕ → ℤ) (r : ℕ) :
    IndexedComplete (fun j => v (swapAfter r j)) ↔ IndexedComplete v := by
  simp only [IndexedComplete, isSubsetSum_reindex_iff]

theorem sortedTail_even (α β : ℝ) (r t : ℕ) :
    sortedTail α β r (2 * r + 2 * t) = FloorSequence.term β (r + t) := by
  unfold sortedTail
  rw [show 2 * r + 2 * t = 2 * (r + t) by omega, swapAfter_even,
    if_neg (by omega), FloorSequence.interleave_odd]

theorem sortedTail_odd (α β : ℝ) (r t : ℕ) :
    sortedTail α β r (2 * r + 2 * t + 1) = FloorSequence.term α (r + t) := by
  unfold sortedTail
  rw [show 2 * r + 2 * t + 1 = 2 * (r + t) + 1 by omega, swapAfter_odd,
    if_neg (by omega), FloorSequence.interleave_even]

theorem sortedTail_positive (α β : ℝ) (r : ℕ)
    (hb : 0 < FloorSequence.term β 0)
    (hba : FloorSequence.term β 0 < FloorSequence.term α 0)
    (hab : FloorSequence.term α 0 < 2 * FloorSequence.term β 0) :
    ∀ j, 0 < sortedTail α β r (2 * r + j) := by
  intro j
  have hn := FloorSequence.normalized_bounds α β hb hba hab (r + j / 2)
  rcases index_cases j with h | h
  · rw [h, sortedTail_even]
    exact hn.1
  · rw [h, ← Nat.add_assoc, sortedTail_odd]
    exact lt_trans hn.1 hn.2.1

theorem sortedTail_doubling (α β : ℝ) (r : ℕ)
    (hb : 0 < FloorSequence.term β 0)
    (hba : FloorSequence.term β 0 < FloorSequence.term α 0)
    (hab : FloorSequence.term α 0 < 2 * FloorSequence.term β 0) :
    ∀ j, sortedTail α β r (2 * r + (j + 1))  ≤  2 * sortedTail α β r (2 * r + j) := by
  intro j
  have hn := FloorSequence.normalized_bounds α β hb hba hab (r + j / 2)
  rcases index_cases j with h | h
  · have hleft : 2 * r + (j + 1) = 2 * r + 2 * (j / 2) + 1 := by omega
    have hright : 2 * r + j = 2 * r + 2 * (j / 2) := by omega
    rw [hleft, hright, sortedTail_odd, sortedTail_even]
    exact le_of_lt hn.2.2
  · have hleft : 2 * r + (j + 1) = 2 * r + 2 * (j / 2 + 1) := by omega
    have hright : 2 * r + j = 2 * r + 2 * (j / 2) + 1 := by omega
    rw [hleft, hright, sortedTail_even, sortedTail_odd]
    have hnxt := FloorSequence.next_bounds β (r + j / 2)
    rw [Nat.add_assoc] at hnxt
    omega

end Dyadic354.PairReindex
end

section
namespace Dyadic354.PrefixMesh

open Mesh PermanentMesh

theorem translate_union_mesh (W : Finset ℤ) (lo hi c : ℤ) (k : ℕ)
    (hm : MeshOn W lo hi k) (hc : 0  ≤  c) (hbridge : c  ≤  hi - lo + k) :
    MeshOn (W ∪ translate W c) lo (hi + c) k := by
  refine ⟨⟨Finset.mem_union_left _ hm.1.1, ?_, ?_⟩, ?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨hi, hm.1.2.1, rfl⟩)
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · have := hm.1.2.2 w hw
      constructor <;> omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have := hm.1.2.2 v hv
      constructor <;> omega
  · intro z hlz hzu
    by_cases hzi : z  ≤  hi
    · obtain ⟨w, hw, hzw, hwk⟩ := hm.2 z hlz hzi
      exact ⟨w, Finset.mem_union_left _ hw, hzw, hwk⟩
    · by_cases hzl : lo  ≤  z - c
      · obtain ⟨w, hw, hzw, hwk⟩ := hm.2 (z - c) hzl (by omega)
        exact ⟨w + c, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩),
          by omega, by omega⟩
      · exact ⟨lo + c, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨lo, hm.1.1, rfl⟩),
          by omega, by omega⟩

theorem prefix_zero (v : ℕ → ℤ) : prefixSums v 0 = {0} := by
  simp [prefixSums, finiteSubsetSums]

theorem prefix_step (v : ℕ → ℤ) (n : ℕ) :
    prefixSums v (n + 1) = prefixSums v n ∪ translate (prefixSums v n) (v n) := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨s, hs, he⟩ := (mem_finiteSubsetSums _ _ _).mp hz
    by_cases hn : n ∈ s
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨∑ i ∈ s.erase n, v i, ?_, ?_⟩
      · apply (mem_finiteSubsetSums _ _ _).mpr
        refine ⟨s.erase n, ?_, rfl⟩
        intro i hi
        have hi' := Finset.mem_erase.mp hi
        have hiN := Finset.mem_range.mp (hs hi'.2)
        exact Finset.mem_range.mpr (by omega)
      · rw [he]
        exact Finset.sum_erase_add _ _ hn
    · apply Finset.mem_union_left
      apply (mem_finiteSubsetSums _ _ _).mpr
      refine ⟨s, ?_, he⟩
      intro i hi
      have hiN := Finset.mem_range.mp (hs hi)
      have hne : i ≠ n := by rintro rfl; exact hn hi
      exact Finset.mem_range.mpr (by omega)
  · exact extend_step_subset v n _ (Finset.Subset.refl _)

theorem prefix_encloses (v : ℕ → ℤ) (hp : ∀ i, 0  ≤  v i) (n : ℕ) :
    Encloses (prefixSums v n) 0 (∑ i ∈ Finset.range n, v i) := by
  refine ⟨(mem_finiteSubsetSums _ _ _).mpr ⟨∅, Finset.empty_subset _, by simp⟩,
    (mem_finiteSubsetSums _ _ _).mpr ⟨Finset.range n, Finset.Subset.refl _, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (mem_finiteSubsetSums _ _ _).mp hz
  exact ⟨Finset.sum_nonneg (fun i _ => hp i),
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hp i)⟩

theorem prefix_span (v : ℕ → ℤ) (hp : ∀ i, 0  ≤  v i) (n : ℕ) :
    span (prefixSums v n) (prefix_nonempty v n) = ∑ i ∈ Finset.range n, v i := by
  rw [span_of_encloses _ _ _ _ (prefix_encloses v hp n), sub_zero]

theorem next_weight_bound (v : ℕ → ℤ) (hd : ∀ i, v (i + 1)  ≤  2 * v i) :
    ∀ n, v n  ≤  (∑ i ∈ Finset.range n, v i) + v 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hd n
      omega

theorem prefix_gap_bound (v : ℕ → ℤ) (hp : ∀ i, 0 < v i)
    (hd : ∀ i, v (i + 1)  ≤  2 * v i) (n : ℕ) :
    gap (prefixSums v n)  ≤  (v 0).toNat := by
  have hk : 0 < (v 0).toNat := by have := hp 0; omega
  have hmesh : ∀ t, MeshOn (prefixSums v t) 0 (∑ i ∈ Finset.range t, v i) (v 0).toNat := by
    intro t
    induction t with
    | zero =>
        apply meshOn_of_gap_le
        · exact prefix_encloses v (fun i => le_of_lt (hp i)) 0
        · exact hk
        · rw [prefix_zero, gap_singleton]
          omega
    | succ t ih =>
        rw [prefix_step, Finset.sum_range_succ]
        apply translate_union_mesh _ _ _ _ _ ih (le_of_lt (hp t))
        have := next_weight_bound v hd t
        omega
  exact meshOn_gap_le _ _ _ _ (hmesh n)

theorem internal_run_bound (W : Finset ℤ) (lo hi : ℤ) (k : ℕ) (hm : MeshOn W lo hi k)
    (a : ℤ) (r : ℕ) (ha : lo  ≤  a) (hr : a + (r : ℤ) - 1  ≤  hi)
    (hmiss : ∀ i : ℕ, i < r → a + (i : ℤ) ∉ W) : r  ≤  k - 1 := by
  by_cases hzero : r = 0
  · omega
  obtain ⟨w, hw, haw, hwk⟩ := hm.2 a ha (by omega)
  by_contra hlarge
  have hi : (w - a).toNat < r := by omega
  have he : a + ((w - a).toNat : ℤ) = w := by omega
  exact hmiss (w - a).toNat hi (by rwa [he])

end Dyadic354.PrefixMesh
end

section
namespace Dyadic354.ExactBlock

open FloorSequence

noncomputable def digits (α β : ℝ) (i : ℕ) : Certificate.Digits := (bit α i, bit β i)

def IsEvent (α β : ℝ) (t : ℕ) : Prop := 0 < t ∧ digits α β (t - 1) ≠ (false, false)

theorem no_events_zero_digits (α β : ℝ) (n m : ℕ)
    (hno : ∀ t, n < t → t < m → ¬ IsEvent α β t) :
    ∀ i, i + 1 < m - n → digits α β (n + i) = (false, false) := by
  intro i hi
  by_contra h
  apply hno (n + i + 1) (by omega) (by omega)
  exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using h⟩

theorem exact_block (α : ℝ) (n ℓ : ℕ)
    (hzero : ∀ i, i + 1 < ℓ → bit α (n + i) = false) :
    ∀ i, i < ℓ → term α (n + i) = (2 : ℤ) ^ i * term α n := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Nat.add_succ, recurrence, hzero i hi, Certificate.digit,
        ih (by omega), pow_succ]
      simp
      ring

theorem after_exact_block (α : ℝ) (n ℓ : ℕ) (hℓ : 0 < ℓ)
    (hzero : ∀ i, i + 1 < ℓ → bit α (n + i) = false) :
    term α (n + ℓ) = (2 : ℤ) ^ ℓ * term α n +
      Certificate.digit (bit α (n + ℓ - 1)) := by
  have hr := recurrence α (n + (ℓ - 1))
  have hi : n + (ℓ - 1) + 1 = n + ℓ := by omega
  have hj : n + (ℓ - 1) = n + ℓ - 1 := by omega
  rw [hi, exact_block α n ℓ hzero (ℓ - 1) (by omega), hj] at hr
  have hp : (2 : ℤ) ^ ℓ = 2 * (2 : ℤ) ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  rw [hp]
  nlinarith [hr]

theorem interleave_block (α β : ℝ) (n ℓ : ℕ) (d p q : ℤ)
    (ha : term α n = d * p) (hb : term β n = d * q)
    (hza : ∀ i, i + 1 < ℓ → bit α (n + i) = false)
    (hzb : ∀ i, i + 1 < ℓ → bit β (n + i) = false) :
    (∀ i : Fin ℓ, interleave α β 2 (2 * n + 2 * i.val) = d * p * 2 ^ i.val) ∧
    (∀ i : Fin ℓ, interleave α β 2 (2 * n + 2 * i.val + 1) = d * q * 2 ^ i.val) := by
  constructor
  · intro i
    rw [show 2 * n + 2 * i.val = 2 * (n + i.val) by omega, interleave_even]
    change term α (n + i.val) = _
    rw [exact_block α n ℓ hza i.val i.isLt, ha]
    ring
  · intro i
    rw [show 2 * n + 2 * i.val + 1 = 2 * (n + i.val) + 1 by omega, interleave_odd]
    change term β (n + i.val) = _
    rw [exact_block β n ℓ hzb i.val i.isLt, hb]
    ring

theorem three_pairs (α β : ℝ) (r : ℕ) (d K p q : ℤ) (first : Certificate.Digits)
    (ha : term α r = d * K * p + Certificate.digit first.1)
    (hb : term β r = d * K * q + Certificate.digit first.2) :
    ∀ i : Fin 6, interleave α β 2 (2 * r + i.val) =
      Certificate.weights first (digits α β r) (digits α β (r + 1)) d K p q i := by
  have ha1 := recurrence α r
  have hb1 := recurrence β r
  have ha2 := recurrence α (r + 1)
  have hb2 := recurrence β (r + 1)
  intro i
  rw [Certificate.weights_explicit]
  fin_cases i
  · simp only [Nat.add_zero, interleave_even]
    exact ha
  · simp only [interleave_odd]
    exact hb
  ·
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, interleave_even]
    change term α (r + 1) = _
    dsimp [digits]
    linarith
  ·
    rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, interleave_odd]
    change term β (r + 1) = _
    dsimp [digits]
    linarith
  ·
    rw [show 2 * r + 4 = 2 * ((r + 1) + 1) by omega, interleave_even]
    change term α ((r + 1) + 1) = _
    dsimp [digits]
    linarith
  ·
    rw [show 2 * r + 5 = 2 * ((r + 1) + 1) + 1 by omega, interleave_odd]
    change term β ((r + 1) + 1) = _
    dsimp [digits]
    linarith

theorem six_after_exact_block (α β : ℝ) (n ℓ : ℕ) (d p q : ℤ) (hℓ : 0 < ℓ)
    (ha : term α n = d * p) (hb : term β n = d * q)
    (hza : ∀ i, i + 1 < ℓ → bit α (n + i) = false)
    (hzb : ∀ i, i + 1 < ℓ → bit β (n + i) = false) :
    ∀ i : Fin 6, interleave α β 2 (2 * n + 2 * ℓ + i.val) =
      Certificate.weights (digits α β (n + ℓ - 1)) (digits α β (n + ℓ))
        (digits α β (n + ℓ + 1)) d (2 ^ ℓ) p q i := by
  have hbasea := after_exact_block α n ℓ hℓ hza
  have hbaseb := after_exact_block β n ℓ hℓ hzb
  rw [ha] at hbasea
  rw [hb] at hbaseb
  have h := three_pairs α β (n + ℓ) d (2 ^ ℓ) p q (digits α β (n + ℓ - 1))
    (by dsimp [digits]; nlinarith [hbasea]) (by dsimp [digits]; nlinarith [hbaseb])
  intro i
  simpa only [Nat.mul_add, Nat.add_assoc] using h i

theorem next_small_weight_bound (α : ℝ) (n ℓ : ℕ) (d q : ℤ) (hℓ : 0 < ℓ)
    (hα : term α n = d * q) (hz : ∀ i, i + 1 < ℓ → bit α (n + i) = false) :
    term α (n + ℓ + 3)  ≤  8 * d * (2 : ℤ) ^ ℓ * q + 15 := by
  have hbase := after_exact_block α n ℓ hℓ hz
  rw [hα] at hbase
  have hd := correction_bounds α (n + ℓ - 1)
  rw [← digit_bit] at hd
  have h1 := next_bounds α (n + ℓ)
  have h2 := next_bounds α (n + ℓ + 1)
  have h3 := next_bounds α (n + ℓ + 2)
  nlinarith

end Dyadic354.ExactBlock
end

section
namespace Dyadic354.FloorDescent

open FloorSequence

theorem fin_prefix_iff (v : ℕ → ℤ) (N : ℕ) (z : ℤ) :
    IsSubsetSum (fun i : Fin N => v i.val) z ↔ z ∈ PermanentMesh.prefixSums v N := by
  constructor
  · exact Representations.subsetSum_embed _ v Fin.val Fin.val_injective (fun _ => rfl)
      (Finset.range N) (fun i => Finset.mem_range.mpr i.isLt) z
  · intro hz
    obtain ⟨s, hs, he⟩ := (mem_finiteSubsetSums _ _ _).mp hz
    let e : {i // i ∈ s} → Fin N := fun i => ⟨i.val, Finset.mem_range.mp (hs i.property)⟩
    have hi : Function.Injective e := by
      intro i j hij
      exact Subtype.ext (congrArg Fin.val hij)
    refine ⟨s.attach.image e, ?_⟩
    rw [Finset.sum_image (fun i _ j _ hij => hi hij)]
    change z = ∑ i ∈ s.attach, v i.val
    rwa [Finset.sum_attach]

theorem oldResidues_prefix (v : ℕ → ℤ) (n d : ℕ) :
    NodeRepresentations.oldResidues n d (fun i => v i.val) =
      Mesh.residues (PermanentMesh.prefixSums v (2 * n)) d := by
  have h : finiteSubsetSums (fun i : Fin (2 * n) => v i.val) Finset.univ =
      PermanentMesh.prefixSums v (2 * n) := by
    ext z
    rw [mem_finiteSubsetSums, ← fin_prefix_iff]
    constructor
    · rintro ⟨s, _, he⟩
      exact ⟨s, he⟩
    · rintro ⟨s, he⟩
      exact ⟨s, Finset.subset_univ _, he⟩
  unfold NodeRepresentations.oldResidues Mesh.residues
  rw [h]

noncomputable def modulus (α β : ℝ) (n : ℕ) : ℕ := Int.gcd (term α n) (term β n)
noncomputable def pCoord (α β : ℝ) (n : ℕ) : ℤ := term α n / (modulus α β n : ℤ)
noncomputable def qCoord (α β : ℝ) (n : ℕ) : ℤ := term β n / (modulus α β n : ℤ)

theorem modulus_positive (α β : ℝ) (n : ℕ) (hb : 0 < term β n) : 0 < modulus α β n :=
  Int.gcd_pos_of_ne_zero_right _ (ne_of_gt hb)

theorem gcd_coordinates (α β : ℝ) (n : ℕ)
    (hb : 0 < term β n) (hba : term β n < term α n) (hab : term α n < 2 * term β n) :
    0 < qCoord α β n ∧ qCoord α β n < pCoord α β n ∧
    pCoord α β n < 2 * qCoord α β n ∧ IsCoprime (pCoord α β n) (qCoord α β n) ∧
    term α n = (modulus α β n : ℤ) * pCoord α β n ∧
    term β n = (modulus α β n : ℤ) * qCoord α β n := by
  have hD := modulus_positive α β n hb
  have hd : (0 : ℤ) < modulus α β n := by exact_mod_cast hD
  have ha : term α n = (modulus α β n : ℤ) * pCoord α β n := by
    dsimp [modulus, pCoord]
    rw [mul_comm, Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)]
  have hb' : term β n = (modulus α β n : ℤ) * qCoord α β n := by
    dsimp [modulus, qCoord]
    rw [mul_comm, Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ha, hb'⟩
  exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hD)

noncomputable def gapAt (α β : ℝ) (n : ℕ) (hb : 0 < term β n) : ℕ :=
  letI : NeZero (modulus α β n) := ⟨ne_of_gt (modulus_positive α β n hb)⟩
  CyclicGaps.gap (Mesh.residues (PermanentMesh.prefixSums (interleave α β 2) (2 * n))
    (modulus α β n)) (Mesh.residues_nonempty _ (PermanentMesh.prefix_nonempty _ _) _)

theorem interleave_positive (α β : ℝ)
    (hb : 0 < term β 0) (hba : term β 0 < term α 0) (hab : term α 0 < 2 * term β 0) :
    ∀ j, 0 < interleave α β 2 j := by
  intro j
  have hn := normalized_bounds α β hb hba hab (j / 2)
  rcases PairReindex.index_cases j with h | h
  · rw [h, interleave_even]
    exact lt_trans hn.1 hn.2.1
  · rw [h, interleave_odd]
    exact hn.1

theorem long_block_mesh (α β : ℝ) (n ℓ : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hℓ : 0 < ℓ)
    (hzero : ∀ i, i + 1 < ℓ → ExactBlock.digits α β (n + i) = (false, false))
    (hevent : ExactBlock.IsEvent α β (n + ℓ))
    (hK : InitialMesh.threshold (pCoord α β n) (qCoord α β n)  ≤  (2 : ℤ) ^ ℓ) :
    ∃ W : Finset ℤ, ∃ hW : W.Nonempty,
      W  ⊆  PermanentMesh.prefixSums (interleave α β 2) (2 * (n + ℓ + 3)) ∧
      Mesh.gap W  ≤  max 1 (gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1) ∧
      term β (n + ℓ + 3)  ≤  Mesh.span W hW := by
  let d := modulus α β n
  let p := pCoord α β n
  let q := qCoord α β n
  have hn := normalized_bounds α β hb0 hba0 hab0 n
  letI : NeZero d := ⟨ne_of_gt (modulus_positive α β n hn.1)⟩
  obtain ⟨hq, hqp, hpq, hcop, ha, hb⟩ := gcd_coordinates α β n hn.1 hn.2.1 hn.2.2
  have hza : ∀ i, i + 1 < ℓ → bit α (n + i) = false := by
    intro i hi
    exact congrArg Prod.fst (hzero i hi)
  have hzb : ∀ i, i + 1 < ℓ → bit β (n + i) = false := by
    intro i hi
    exact congrArg Prod.snd (hzero i hi)
  have hsum : (∑ i : Fin (2 * n), interleave α β 2 i.val) < (d : ℤ) * (p + q) := by
    rw [Fin.sum_univ_eq_sum_range]
    have hs := paired_prefix_lt α β (lt_trans hb0 hba0) hb0 n
    rw [ha, hb] at hs
    dsimp [d, p, q]
    nlinarith [hs]
  have hblock := ExactBlock.interleave_block α β n ℓ d p q ha hb hza hzb
  have hsix := ExactBlock.six_after_exact_block α β n ℓ d p q hℓ ha hb hza hzb
  obtain ⟨W, hW, hsub, hgap, hspan⟩ := InitialMesh.prefix_initial_mesh n ℓ d
    (interleave α β 2) (ExactBlock.digits α β (n + ℓ - 1))
    (ExactBlock.digits α β (n + ℓ)) (ExactBlock.digits α β (n + ℓ + 1)) p q
    hevent.2 hq hqp hpq hcop
    (fun i => le_of_lt (interleave_positive α β hb0 hba0 hab0 i.val))
    hsum hK hblock.1 hblock.2 hsix
  simp only [oldResidues_prefix] at hgap
  change Mesh.gap W  ≤  max 1 (gapAt α β n hn.1) at hgap
  have hs := ExactBlock.next_small_weight_bound β n ℓ d q hℓ hb hzb
  exact ⟨W, hW, hsub, hgap, le_trans hs (le_of_lt hspan)⟩

theorem long_block_descent (α β : ℝ) (n ℓ : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hℓ : 0 < ℓ)
    (hzero : ∀ i, i + 1 < ℓ → ExactBlock.digits α β (n + i) = (false, false))
    (hevent : ExactBlock.IsEvent α β (n + ℓ))
    (hK : InitialMesh.threshold (pCoord α β n) (qCoord α β n)  ≤  (2 : ℤ) ^ ℓ) :
    ∀ t, n + ℓ + 3  ≤  t →
      gapAt α β t (normalized_bounds α β hb0 hba0 hab0 t).1  ≤ 
        gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1 - 1 := by
  let r := n + ℓ + 3
  have hn := normalized_bounds α β hb0 hba0 hab0 n
  obtain ⟨W, hW, hsub, hgap, hspan⟩ := long_block_mesh α β n ℓ hb0 hba0 hab0
    hℓ hzero hevent hK
  have hsub' : W  ⊆  PermanentMesh.prefixSums (PairReindex.sortedTail α β r) (2 * r) := by
    change W  ⊆  PermanentMesh.prefixSums (fun j => interleave α β 2 (PairReindex.swapAfter r j)) (2 * r)
    rw [PairReindex.prefixSums_reindex]
    exact hsub
  have hnext : PairReindex.sortedTail α β r (2 * r)  ≤  Mesh.span W hW := by
    have he := PairReindex.sortedTail_even α β r 0
    simp only [Nat.mul_zero, Nat.add_zero] at he
    rw [he]
    exact hspan
  intro t hrt
  have ht := normalized_bounds α β hb0 hba0 hab0 t
  letI : NeZero (modulus α β t) := ⟨ne_of_gt (modulus_positive α β t ht.1)⟩
  have hmt : (modulus α β t : ℤ)  ≤  PairReindex.sortedTail α β r (2 * r + 2 * (t - r)) := by
    rw [PairReindex.sortedTail_even, Nat.add_sub_of_le hrt]
    exact Int.gcd_le_right _ ht.1
  have hp' := PermanentMesh.permanent_projection (PairReindex.sortedTail α β r) (2 * r)
    W hW _ hsub' hgap hnext (PairReindex.sortedTail_positive α β r hb0 hba0 hab0)
    (PairReindex.sortedTail_doubling α β r hb0 hba0 hab0)
    (2 * (t - r)) (modulus α β t) inferInstance hmt
  have hidx : 2 * r + 2 * (t - r) = 2 * t := by omega
  rw [hidx] at hp'
  change CyclicGaps.gap (Mesh.residues
    (PermanentMesh.prefixSums (fun j => interleave α β 2 (PairReindex.swapAfter r j)) (2 * t))
    (modulus α β t)) _  ≤  _ at hp'
  simp only [PairReindex.prefixSums_reindex] at hp'
  change gapAt α β t ht.1  ≤  max 1 (gapAt α β n hn.1) - 1 at hp'
  have heq : max 1 (gapAt α β n hn.1) - 1 = gapAt α β n hn.1 - 1 := by omega
  rwa [heq] at hp'

theorem next_event_descent (α β : ℝ) (n m : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hnm : n < m) (hno : ∀ t, n < t → t < m → ¬ ExactBlock.IsEvent α β t)
    (hm : ExactBlock.IsEvent α β m)
    (hK : InitialMesh.threshold (pCoord α β n) (qCoord α β n)  ≤  (2 : ℤ) ^ (m - n)) :
    ∀ t, m + 3  ≤  t →
      gapAt α β t (normalized_bounds α β hb0 hba0 hab0 t).1  ≤ 
        gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1 - 1 := by
  have he : n + (m - n) = m := Nat.add_sub_of_le (le_of_lt hnm)
  have h := long_block_descent α β n (m - n) hb0 hba0 hab0 (by omega)
    (ExactBlock.no_events_zero_digits α β n m hno) (by rwa [he]) hK
  simpa only [he] using h

end Dyadic354.FloorDescent
end

section
namespace Dyadic354.PrefixBounds

open FloorSequence PermanentMesh

noncomputable def total (α β : ℝ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * n), interleave α β 2 i

noncomputable def period (α β : ℝ) (n : ℕ) : ℤ := term α n + term β n

theorem total_eq (α β : ℝ) (n : ℕ) :
    total α β n = ∑ i ∈ Finset.range n, (term α i + term β i) :=
  paired_prefix_sum α β 2 n

theorem total_step (α β : ℝ) (n : ℕ) :
    total α β (n + 1) = total α β n + period α β n := by
  simp only [total_eq, Finset.sum_range_succ, period]

theorem actual_prefix_encloses (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : Mesh.Encloses (prefixSums (interleave α β 2) (2 * n)) 0 (total α β n) :=
  PrefixMesh.prefix_encloses _
    (fun i => le_of_lt (FloorDescent.interleave_positive α β hb0 hba0 hab0 i)) (2 * n)

theorem actual_prefix_span (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) :
    Mesh.span (prefixSums (interleave α β 2) (2 * n)) (prefix_nonempty _ _) = total α β n :=
  PrefixMesh.prefix_span _
    (fun i => le_of_lt (FloorDescent.interleave_positive α β hb0 hba0 hab0 i)) (2 * n)

theorem actual_prefix_gap (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : Mesh.gap (prefixSums (interleave α β 2) (2 * n))  ≤  (term β 0).toNat := by
  have hp : ∀ i, 0 < PairReindex.sortedTail α β 0 i := by
    simpa only [Nat.mul_zero, Nat.zero_add] using PairReindex.sortedTail_positive α β 0 hb0 hba0 hab0
  have hd : ∀ i, PairReindex.sortedTail α β 0 (i + 1)  ≤  2 * PairReindex.sortedTail α β 0 i := by
    simpa only [Nat.mul_zero, Nat.zero_add] using PairReindex.sortedTail_doubling α β 0 hb0 hba0 hab0
  have hg := PrefixMesh.prefix_gap_bound _ hp hd (2 * n)
  have hfirst : PairReindex.sortedTail α β 0 0 = term β 0 := by
    simpa only [Nat.mul_zero, Nat.zero_add] using PairReindex.sortedTail_even α β 0 0
  rw [hfirst] at hg
  change Mesh.gap (prefixSums (fun j => interleave α β 2 (PairReindex.swapAfter 0 j)) (2 * n))  ≤ 
    (term β 0).toNat at hg
  rwa [PairReindex.prefixSums_reindex] at hg

theorem total_ge_first (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (hn : 2  ≤  n) : term α n  ≤  total α β n := by
  have haux : ∀ k, term α (k + 2)  ≤  total α β (k + 2) := by
    intro k
    induction k with
    | zero =>
        have ha0 := next_bounds α 0
        have hb1 := next_bounds β 0
        have ha1 := next_bounds α 1
        norm_num only [Nat.reduceAdd] at ha0 hb1 ha1
        simp only [total_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        omega
    | succ k ih =>
        have ha := next_bounds α (k + 2)
        have hp := (normalized_bounds α β hb0 hba0 hab0 (k + 2)).1
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, total_step]
        dsimp only [period]
        omega
  simpa only [Nat.sub_add_cancel hn] using haux (n - 2)

theorem uniform_cyclic_gap (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (hn : 2  ≤  n) :
    FloorDescent.gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1  ≤  (term β 0).toNat - 1 := by
  have hnorm := normalized_bounds α β hb0 hba0 hab0 n
  letI : NeZero (FloorDescent.modulus α β n) :=
    ⟨ne_of_gt (FloorDescent.modulus_positive α β n hnorm.1)⟩
  have hspan : (FloorDescent.modulus α β n : ℤ)  ≤ 
      Mesh.span (prefixSums (interleave α β 2) (2 * n)) (prefix_nonempty _ _) := by
    rw [actual_prefix_span α β hb0 hba0 hab0 n]
    exact le_trans (Int.gcd_le_right _ hnorm.1)
      (le_trans (le_of_lt hnorm.2.1) (total_ge_first α β hb0 hba0 hab0 n hn))
  exact Mesh.projection_gap _ (prefix_nonempty _ _) _ _ hspan
    (actual_prefix_gap α β hb0 hba0 hab0 n)

theorem internal_missing_run_bound (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (a : ℤ) (r : ℕ) (ha : 0  ≤  a) (hr : a + (r : ℤ) - 1  ≤  total α β n)
    (hmiss : ∀ i : ℕ, i < r → a + (i : ℤ) ∉ prefixSums (interleave α β 2) (2 * n)) :
    r  ≤  (term β 0).toNat - 1 := by
  have hk : 0 < (term β 0).toNat := by omega
  have hm := Mesh.meshOn_of_gap_le _ _ _ _ (actual_prefix_encloses α β hb0 hba0 hab0 n)
    hk (actual_prefix_gap α β hb0 hba0 hab0 n)
  exact PrefixMesh.internal_run_bound _ _ _ _ hm a r ha hr hmiss

end Dyadic354.PrefixBounds
end

section
namespace Dyadic354.FECounting

open FloorSequence PrefixBounds

noncomputable abbrev values (α β : ℝ) (n : ℕ) : Finset ℤ :=
  PermanentMesh.prefixSums (interleave α β 2) (2 * n)

noncomputable def digitSum (α β : ℝ) (n : ℕ) : ℤ := correction α n + correction β n
noncomputable def padding (α β : ℝ) (n : ℕ) : ℤ := period α β n - total α β n
noncomputable def deficit (α β : ℝ) (n : ℕ) : ℤ := period α β n - (values α β n).card
noncomputable def growth (α β : ℝ) (n : ℕ) : ℤ :=
  (values α β (n + 1)).card - 2 * (values α β n).card

noncomputable def holes (α β : ℝ) (n : ℕ) : Finset ℤ :=
  Finset.Ico 0 (period α β n) \ values α β n

noncomputable def newValues (α β : ℝ) (n : ℕ) : Finset ℤ :=
  values α β (n + 1) \ (values α β n ∪ Mesh.translate (values α β n) (period α β n))

theorem translate_translate (W : Finset ℤ) (a b : ℤ) :
    Mesh.translate (Mesh.translate W a) b = Mesh.translate W (a + b) := by
  simp only [Mesh.translate, Finset.image_image]
  congr 1
  funext w
  simp only [Function.comp_apply, add_assoc]

theorem values_step (α β : ℝ) (n : ℕ) :
    values α β (n + 1) =
      values α β n ∪ Mesh.translate (values α β n) (term α n) ∪
      Mesh.translate (values α β n) (term β n) ∪
      Mesh.translate (values α β n) (period α β n) := by
  change PermanentMesh.prefixSums (interleave α β 2) (2 * (n + 1)) = _
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, PrefixMesh.prefix_step,
    PrefixMesh.prefix_step, interleave_even, interleave_odd]
  change (values α β n ∪ Mesh.translate (values α β n) (term α n)) ∪
    Mesh.translate (values α β n ∪ Mesh.translate (values α β n) (term α n)) (term β n) = _
  have hu (W V : Finset ℤ) (c : ℤ) :
      Mesh.translate (W ∪ V) c = Mesh.translate W c ∪ Mesh.translate V c := Finset.image_union _ _
  rw [hu, translate_translate]
  simp only [Finset.union_assoc, period]

theorem period_step (α β : ℝ) (n : ℕ) :
    period α β (n + 1) = 2 * period α β n + digitSum α β n := by
  dsimp [period, digitSum, correction]
  ring

theorem digitSum_bounds (α β : ℝ) (n : ℕ) : 0  ≤  digitSum α β n ∧ digitSum α β n  ≤  2 := by
  have ha := correction_bounds α n
  have hb := correction_bounds β n
  dsimp [digitSum]
  omega

theorem digitSum_event_iff (α β : ℝ) (n : ℕ) :
    digitSum α β n ≠ 0 ↔ ExactBlock.IsEvent α β (n + 1) := by
  unfold digitSum
  rw [← digit_bit, ← digit_bit]
  simp only [ExactBlock.IsEvent, Nat.add_sub_cancel, ExactBlock.digits]
  cases bit α n <;> cases bit β n <;> simp [Certificate.digit]

theorem total_lt_period (α β : ℝ) (ha0 : 0 < term α 0) (hb0 : 0 < term β 0) (n : ℕ) :
    total α β n < period α β n := paired_prefix_lt α β ha0 hb0 n

theorem basic_copies_subset (α β : ℝ) (n : ℕ) :
    values α β n ∪ Mesh.translate (values α β n) (period α β n)  ⊆  values α β (n + 1) := by
  rw [values_step]
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  · exact Finset.mem_union_right _ hz

theorem basic_copies_disjoint (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : Disjoint (values α β n) (Mesh.translate (values α β n) (period α β n)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hz'
  have hbound := (actual_prefix_encloses α β hb0 hba0 hab0 n).2.2
  have hzb := hbound z hz
  have hwb := hbound w hw
  have hlt := total_lt_period α β (lt_trans hb0 hba0) hb0 n
  omega

theorem card_translate (W : Finset ℤ) (c : ℤ) : (Mesh.translate W c).card = W.card :=
  Finset.card_image_of_injective W (fun _ _ h => add_right_cancel h)

theorem growth_nonneg (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : 0  ≤  growth α β n := by
  have hc := Finset.card_le_card (basic_copies_subset α β n)
  rw [Finset.card_union_of_disjoint (basic_copies_disjoint α β hb0 hba0 hab0 n), card_translate] at hc
  dsimp [growth]
  omega

theorem values_subset_period (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : values α β n  ⊆  Finset.Ico (0 : ℤ) (period α β n) := by
  have hbound := (actual_prefix_encloses α β hb0 hba0 hab0 n).2.2
  have hlt := total_lt_period α β (lt_trans hb0 hba0) hb0 n
  intro z hz
  exact Finset.mem_Ico.mpr ⟨(hbound z hz).1, lt_of_le_of_lt (hbound z hz).2 hlt⟩

theorem deficit_nonneg (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : 0  ≤  deficit α β n := by
  have hc := Finset.card_le_card (values_subset_period α β hb0 hba0 hab0 n)
  rw [Int.card_Ico, sub_zero] at hc
  have hp := normalized_bounds α β hb0 hba0 hab0 n
  dsimp [period] at hc
  dsimp [deficit, period]
  omega

theorem padding_step (α β : ℝ) (n : ℕ) :
    padding α β (n + 1) = padding α β n + digitSum α β n := by
  unfold padding
  rw [period_step, total_step]
  ring

theorem padding_identity (α β : ℝ) (n : ℕ) :
    padding α β n = term α 0 + term β 0 + ∑ i ∈ Finset.range n, digitSum α β i := by
  induction n with
  | zero => simp [padding, period, total_eq]
  | succ n ih => rw [padding_step, Finset.sum_range_succ, ih]; ring

theorem padding_bound (α β : ℝ)
    (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : 0 < padding α β n ∧ padding α β n < 3 * term β 0 + 2 * n := by
  have hlo : 0  ≤  ∑ i ∈ Finset.range n, digitSum α β i :=
    Finset.sum_nonneg (fun i _ => (digitSum_bounds α β i).1)
  have hhi : (∑ i ∈ Finset.range n, digitSum α β i)  ≤  2 * (n : ℤ) := by
    calc
      _  ≤  ∑ _i ∈ Finset.range n, (2 : ℤ) := Finset.sum_le_sum (fun i _ => (digitSum_bounds α β i).2)
      _ = _ := by simp; ring
  rw [padding_identity]
  constructor <;> omega

theorem deficit_step (α β : ℝ) (n : ℕ) :
    deficit α β (n + 1) = 2 * deficit α β n + digitSum α β n - growth α β n := by
  unfold deficit growth
  rw [period_step]
  ring

theorem deficit_zero (α β : ℝ) : deficit α β 0 = term α 0 + term β 0 - 1 := by
  simp [deficit, values, PrefixMesh.prefix_zero, period]

theorem deficit_eq_holes (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : deficit α β n = ((holes α β n).card : ℤ) := by
  have hc := Finset.card_sdiff_add_card_eq_card (values_subset_period α β hb0 hba0 hab0 n)
  rw [Int.card_Ico, sub_zero] at hc
  have hp := normalized_bounds α β hb0 hba0 hab0 n
  change (holes α β n).card + (values α β n).card = (period α β n).toNat at hc
  dsimp [deficit, period] at *
  omega

theorem growth_eq_newValues (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : growth α β n = ((newValues α β n).card : ℤ) := by
  have hc := Finset.card_sdiff_add_card_eq_card (basic_copies_subset α β n)
  change (newValues α β n).card +
    (values α β n ∪ Mesh.translate (values α β n) (period α β n)).card = (values α β (n + 1)).card at hc
  rw [Finset.card_union_of_disjoint (basic_copies_disjoint α β hb0 hba0 hab0 n), card_translate] at hc
  dsimp [growth]
  omega

end Dyadic354.FECounting
end

section
namespace Dyadic354.CyclicBoundary

variable {G : Type*} [AddCommGroup G] [Fintype G]

def missing [DecidableEq G] (S : Finset G) (x : G) : ℤ := if x ∈ S then 0 else 1

def variation (f : G → ℤ) (t : G) : ℤ := ∑ x, |f (x + t) - f x|

def exits [DecidableEq G] (S : Finset G) (t : G) : Finset G :=
  Finset.univ.filter (fun x => x ∈ S ∧ x + t ∉ S)

theorem sum_shift (f : G → ℤ) (t : G) : (∑ x, f (x + t)) = ∑ x, f x := by
  apply Fintype.sum_bijective (fun x => x + t)
    ⟨fun _ _ h => add_right_cancel h, fun y => ⟨y - t, by simp⟩⟩
  intro x
  rfl

theorem variation_nonneg (f : G → ℤ) (t : G) : 0  ≤  variation f t :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem variation_zero (f : G → ℤ) : variation f 0 = 0 := by simp [variation]

theorem variation_neg (f : G → ℤ) (t : G) : variation f (-t) = variation f t := by
  have h := sum_shift (fun x => |f (x + -t) - f x|) t
  unfold variation
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  simp only [add_neg_cancel_right, abs_sub_comm]

theorem variation_add_le (f : G → ℤ) (s t : G) :
    variation f (s + t)  ≤  variation f s + variation f t := by
  calc
    _  ≤  ∑ x, (|f ((x + t) + s) - f (x + t)| + |f (x + t) - f x|) := by
      apply Finset.sum_le_sum
      intro x _
      have he : x + (s + t) = (x + t) + s := by abel
      rw [he]
      exact abs_sub_le _ _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_shift (fun x => |f (x + s) - f x|) t]
      rfl

omit [AddCommGroup G] [Fintype G] in
theorem missing_bounds [DecidableEq G] (S : Finset G) (x : G) : 0  ≤  missing S x ∧ missing S x  ≤  1 := by
  unfold missing
  split_ifs <;> omega

theorem variation_missing [DecidableEq G] (S : Finset G) (t : G) :
    variation (missing S) t = 2 * (exits S t).card := by
  have hp (x : G) : |missing S (x + t) - missing S x| =
      2 * (if x ∈ S ∧ x + t ∉ S then (1 : ℤ) else 0) -
        (missing S (x + t) - missing S x) := by
    by_cases hx : x ∈ S <;> by_cases ht : x + t ∈ S <;> simp [missing, hx, ht]
  unfold variation
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_shift]
  simp only [sub_self, sub_zero]
  congr 1
  simp [exits]

theorem variation_double (f : G → ℤ) (t : G) : variation f (t + t)  ≤  2 * variation f t := by
  have h := variation_add_le f t t
  omega

theorem variation_shift (f : G → ℤ) (s t : G) :
    variation (fun x => f (x + s)) t = variation f t := by
  have h := sum_shift (fun x => |f (x + t) - f x|) s
  calc
    _ = ∑ x, |f ((x + s) + t) - f (x + s)| := by
      apply Finset.sum_congr rfl
      intro x _
      congr 2
      abel
    _ = _ := h

theorem variation_boundary_le (f : G → ℤ) (s t : G) :
    variation (fun x => |f (x + s) - f x|) t  ≤  2 * variation f t := by
  calc
    _  ≤  ∑ x, (|f ((x + s) + t) - f (x + s)| + |f (x + t) - f x|) := by
      apply Finset.sum_le_sum
      intro x _
      have h := abs_abs_sub_abs_le_abs_sub (f ((x + t) + s) - f (x + t)) (f (x + s) - f x)
      have he : (x + t) + s = (x + s) + t := by abel
      rw [he] at h
      change abs (abs (f ((x + t) + s) - f (x + t)) - abs (f (x + s) - f x))  ≤  _
      rw [he]
      apply le_trans h
      have he' : f ((x + s) + t) - f (x + t) - (f (x + s) - f x) =
          (f ((x + s) + t) - f (x + s)) - (f (x + t) - f x) := by ring
      rw [he']
      exact abs_sub _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_shift (fun x => |f (x + t) - f x|) s]
      unfold variation
      ring

end Dyadic354.CyclicBoundary
end

section
namespace Dyadic354.PeriodicWord

def residues (S : Finset ℤ) (L : ℕ) : Finset (ZMod L) := Mesh.residues S L

def word (S : Finset ℤ) (L : ℕ) (x : ℤ) : ℤ := CyclicBoundary.missing (residues S L) (x : ZMod L)

theorem cast_injective (L : ℕ) (x y : ℤ) (hx : x ∈ Finset.Ico 0 (L : ℤ))
    (hy : y ∈ Finset.Ico 0 (L : ℤ)) (he : (x : ZMod L) = (y : ZMod L)) : x = y := by
  have hx' := Finset.mem_Ico.mp hx
  have hy' := Finset.mem_Ico.mp hy
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hx'.1 hx'.2,
    Int.emod_eq_of_lt hy'.1 hy'.2] at he
  exact he

theorem cast_mem_iff (S : Finset ℤ) (L : ℕ) (hS : S  ⊆  Finset.Ico 0 (L : ℤ))
    (x : ℤ) (hx : x ∈ Finset.Ico 0 (L : ℤ)) : (x : ZMod L) ∈ residues S L ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    have heq := cast_injective L y x (hS hy) hx he
    rwa [← heq]
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem word_on_period (S : Finset ℤ) (L : ℕ) (hS : S  ⊆  Finset.Ico 0 (L : ℤ))
    (x : ℤ) (hx : x ∈ Finset.Ico 0 (L : ℤ)) : word S L x = if x ∈ S then 0 else 1 := by
  simp only [word, CyclicBoundary.missing, cast_mem_iff S L hS x hx]

theorem word_add_period (S : Finset ℤ) (L : ℕ) (x : ℤ) : word S L (x + L) = word S L x := by
  simp [word, Int.cast_add]

theorem word_sub_period (S : Finset ℤ) (L : ℕ) (x : ℤ) : word S L (x - L) = word S L x := by
  simp [word, Int.cast_sub]

theorem word_bounds (S : Finset ℤ) (L : ℕ) (x : ℤ) : 0  ≤  word S L x ∧ word S L x  ≤  1 :=
  CyclicBoundary.missing_bounds _ _

theorem sum_period (L : ℕ) [NeZero L] (f : ZMod L → ℤ) :
    (∑ x ∈ Finset.Ico 0 (L : ℤ), f (x : ZMod L)) = ∑ x, f x := by
  apply Finset.sum_bij (fun (x : ℤ) _ => (x : ZMod L))
  · intro _ _
    exact Finset.mem_univ _
  · intro x hx y hy he
    exact cast_injective L x y hx hy he
  · intro x _
    refine ⟨(x.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
    · exact_mod_cast ZMod.val_lt x
    · simp
  · intro _ _
    rfl

theorem variation_eq_sum (S : Finset ℤ) (L : ℕ) [NeZero L] (t : ℤ) :
    CyclicBoundary.variation (CyclicBoundary.missing (residues S L)) (t : ZMod L) =
      ∑ x ∈ Finset.Ico 0 (L : ℤ), |word S L (x + t) - word S L x| := by
  unfold CyclicBoundary.variation
  rw [← sum_period]
  apply Finset.sum_congr rfl
  intro x _
  simp only [word, Int.cast_add]

theorem word_periodic (S : Finset ℤ) (L : ℕ) : Function.Periodic (word S L) (L : ℤ) :=
  word_add_period S L

end Dyadic354.PeriodicWord
end

section
namespace Dyadic354.IntervalSums

theorem split (f : ℤ → ℤ) (a b c : ℤ) (hab : a  ≤  b) (hbc : b  ≤  c) :
    (∑ x ∈ Finset.Ico a b, f x) + (∑ x ∈ Finset.Ico b c, f x) = ∑ x ∈ Finset.Ico a c, f x := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c), Finset.Ico_union_Ico_eq_Ico hab hbc]

theorem mono (f : ℤ → ℤ) (hf : ∀ x, 0  ≤  f x) (a b c d : ℤ) (hca : c  ≤  a) (hbd : b  ≤  d) :
    (∑ x ∈ Finset.Ico a b, f x)  ≤  ∑ x ∈ Finset.Ico c d, f x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    have h := Finset.mem_Ico.mp hx
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro x _ _
    exact hf x

theorem sum_period_start (L : ℕ) [NeZero L] (f : ZMod L → ℤ) (a : ℤ) :
    (∑ x ∈ Finset.Ico a (a + L), f (x : ZMod L)) = ∑ x, f x := by
  rw [add_comm a (L : ℤ)]
  have h := Finset.sum_Ico_add' (fun x : ℤ => f (x : ZMod L)) 0 L a
  simp only [zero_add] at h
  rw [← h]
  simp only [Int.cast_add]
  change (∑ x ∈ Finset.Ico 0 (L : ℤ), (fun y : ZMod L => f (y + (a : ZMod L))) (x : ZMod L)) = _
  rw [PeriodicWord.sum_period L (fun y : ZMod L => f (y + (a : ZMod L)))]
  exact CyclicBoundary.sum_shift f (a : ZMod L)

theorem interval_le_period (L : ℕ) [NeZero L] (f : ZMod L → ℤ) (hf : ∀ x, 0  ≤  f x)
    (a b : ℤ) (hlen : b - a  ≤  L) :
    (∑ x ∈ Finset.Ico a b, f (x : ZMod L))  ≤  ∑ x, f x := by
  have h := mono (fun x : ℤ => f (x : ZMod L)) (fun _ => hf _) a b a (a + L) (le_refl _) (by omega)
  rwa [sum_period_start] at h

theorem two_arcs_cover (L : ℕ) [NeZero L] (f : ZMod L → ℤ) (hf : ∀ x, 0  ≤  f x)
    (b : ℤ) (h2 : 2 * b  ≤  L) (h3 : (L : ℤ)  ≤  3 * b) :
    (∑ x, f x)  ≤  (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, f (x : ZMod L)) +
      (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, f ((x + b : ℤ) : ZMod L)) := by
  have hs := split (fun x : ℤ => f (x : ZMod L)) 0 ((L : ℤ) - 2 * b) L (by omega) (by omega)
  rw [PeriodicWord.sum_period] at hs
  have hleft := mono (fun x : ℤ => f (x : ZMod L)) (fun _ => hf _)
    0 ((L : ℤ) - 2 * b) 0 b (le_refl _) (by omega)
  have hwrap : (∑ x ∈ Finset.Ico 0 b, f (x : ZMod L)) =
      ∑ x ∈ Finset.Ico (L : ℤ) ((L : ℤ) + b), f (x : ZMod L) := by
    have h := Finset.sum_Ico_add' (fun x : ℤ => f (x : ZMod L)) 0 b L
    simpa only [zero_add, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, add_comm b (L : ℤ)] using h
  have hright := mono (fun x : ℤ => f (x : ZMod L)) (fun _ => hf _)
    L ((L : ℤ) + b) ((L : ℤ) - b) ((L : ℤ) + b) (by omega) (le_refl _)
  have hshift := Finset.sum_Ico_add' (fun x : ℤ => f (x : ZMod L)) ((L : ℤ) - 2 * b) L b
  have he : (L : ℤ) - 2 * b + b = (L : ℤ) - b := by omega
  rw [he] at hshift
  rw [hwrap] at hleft
  try dsimp only at hs hleft hright hshift
  rw [hshift]
  omega

theorem replace_variation (f g : ℤ → ℤ) (D : Finset ℤ) (t : ℤ) :
    (∑ x ∈ D, |f (x + t) - f x|)  ≤  (∑ x ∈ D, |g (x + t) - g x|) +
      (∑ x ∈ D, |f (x + t) - g (x + t)|) + (∑ x ∈ D, |f x - g x|) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have h1 := abs_sub_le (f (x + t)) (g (x + t)) (f x)
  have h2 := abs_sub_le (g (x + t)) (g x) (f x)
  rw [abs_sub_comm (g x) (f x)] at h2
  omega

end Dyadic354.IntervalSums
end

section
namespace Dyadic354.FEShift

open CyclicBoundary PeriodicWord FECounting FloorSequence PrefixBounds

theorem exits_le_new_values (S T : Finset ℤ) (L : ℕ) [NeZero L] (a : ℤ)
    (htrans : Mesh.translate S a  ⊆  T) :
    (exits (residues S L) (a : ZMod L)).card  ≤ 
      (T \ (S ∪ Mesh.translate S L)).card := by
  apply Finset.card_le_card_of_surjOn (fun z : ℤ => ((z - a : ℤ) : ZMod L))
  intro r hr
  have hr' := (Finset.mem_filter.mp hr).2
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hr'.1
  refine ⟨x + a, Finset.mem_sdiff.mpr ⟨htrans (Finset.mem_image.mpr ⟨x, hx, rfl⟩), ?_⟩, ?_⟩
  · intro hbad
    apply hr'.2
    have hcast : ((x + a : ℤ) : ZMod L) = r + (a : ZMod L) := by rw [Int.cast_add, he]
    rw [← hcast]
    rcases Finset.mem_union.mp hbad with hbad | hbad
    · exact Finset.mem_image.mpr ⟨x + a, hbad, rfl⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hbad
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      rw [← hyx]
      simp
  · simpa only [add_sub_cancel_right] using he

theorem variation_le_new_values (S T : Finset ℤ) (L : ℕ) [NeZero L] (a : ℤ)
    (htrans : Mesh.translate S a  ⊆  T) :
    variation (missing (residues S L)) (a : ZMod L)  ≤ 
      2 * ((T \ (S ∪ Mesh.translate S L)).card : ℤ) := by
  rw [variation_missing]
  have h := exits_le_new_values S T L a htrans
  omega

noncomputable def length (α β : ℝ) (n : ℕ) : ℕ := (period α β n).toNat
noncomputable def missingWord (α β : ℝ) (n : ℕ) (x : ℤ) : ℤ := word (values α β n) (length α β n) x
noncomputable def boundary (α β : ℝ) (n : ℕ) (t : ℤ) : ℤ :=
  ∑ x ∈ Finset.Ico 0 (period α β n), |missingWord α β n (x + t) - missingWord α β n x|

theorem length_cast (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : (length α β n : ℤ) = period α β n := by
  have h := normalized_bounds α β hb0 hba0 hab0 n
  dsimp [length, period]
  omega

theorem length_positive (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : 0 < length α β n := by
  have h := normalized_bounds α β hb0 hba0 hab0 n
  dsimp [length, period]
  omega

theorem boundary_eq_cyclic (α β : ℝ) (n : ℕ) [NeZero (length α β n)]
    (hL : (length α β n : ℤ) = period α β n) (t : ℤ) :
    boundary α β n t = variation (missing (residues (values α β n) (length α β n)))
      (t : ZMod (length α β n)) := by
  rw [variation_eq_sum, hL]
  rfl

theorem boundary_a_le (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : boundary α β n (term α n)  ≤  2 * growth α β n := by
  letI : NeZero (length α β n) := ⟨ne_of_gt (length_positive α β hb0 hba0 hab0 n)⟩
  have hL := length_cast α β hb0 hba0 hab0 n
  rw [boundary_eq_cyclic α β n hL]
  have htrans : Mesh.translate (values α β n) (term α n)  ⊆  values α β (n + 1) := by
    rw [values_step]
    intro z hz
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have h := variation_le_new_values _ _ (length α β n) _ htrans
  rw [hL] at h
  rw [growth_eq_newValues α β hb0 hba0 hab0 n]
  exact h

theorem boundary_b_eq_a (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : boundary α β n (term β n) = boundary α β n (term α n) := by
  letI : NeZero (length α β n) := ⟨ne_of_gt (length_positive α β hb0 hba0 hab0 n)⟩
  have hL := length_cast α β hb0 hba0 hab0 n
  rw [boundary_eq_cyclic α β n hL, boundary_eq_cyclic α β n hL]
  have he : (term β n : ZMod (length α β n)) = -(term α n : ZMod (length α β n)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Int.cast_add]
    rw [add_comm (term β n) (term α n)]
    change (period α β n : ZMod (length α β n)) = 0
    rw [← hL]
    simp
  rw [he, variation_neg]

theorem boundary_double_a_le (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : boundary α β n (2 * term α n)  ≤  4 * growth α β n := by
  letI : NeZero (length α β n) := ⟨ne_of_gt (length_positive α β hb0 hba0 hab0 n)⟩
  have hL := length_cast α β hb0 hba0 hab0 n
  have h := variation_double (missing (residues (values α β n) (length α β n)))
    (term α n : ZMod (length α β n))
  have ha := boundary_a_le α β hb0 hba0 hab0 n
  rw [boundary_eq_cyclic α β n hL] at ha ⊢
  have he : ((2 * term α n : ℤ) : ZMod (length α β n)) =
      (term α n : ZMod (length α β n)) + (term α n : ZMod (length α β n)) := by push_cast; ring
  rw [he]
  omega

end Dyadic354.FEShift
end

section
namespace Dyadic354.PeriodChange

open PeriodicWord CyclicBoundary

theorem basic_word (S : Finset ℤ) (L : ℕ) (hS : S  ⊆  Finset.Ico 0 (L : ℤ))
    (x : ℤ) (hx : x ∈ Finset.Ico 0 (2 * (L : ℤ))) :
    word S L x = missing (S ∪ Mesh.translate S L) x := by
  have hxb := Finset.mem_Ico.mp hx
  by_cases hxl : x < (L : ℤ)
  · rw [word_on_period S L hS x (Finset.mem_Ico.mpr ⟨hxb.1, hxl⟩)]
    have ht : x ∉ Mesh.translate S L := by
      intro ht
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ht
      have hyb := Finset.mem_Ico.mp (hS hy)
      omega
    simp only [missing, Finset.mem_union, ht, or_false]
  · rw [← word_sub_period S L x, word_on_period S L hS (x - L) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    have hs : x ∉ S := by intro hs; have hb := Finset.mem_Ico.mp (hS hs); omega
    have ht : x ∈ Mesh.translate S L ↔ x - L ∈ S := by
      constructor
      · intro h
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
        have he' : x - L = y := by omega
        rwa [he']
      · intro h
        exact Finset.mem_image.mpr ⟨x - L, h, by omega⟩
    simp only [missing, Finset.mem_union, hs, false_or, ht]

theorem missing_difference (S T : Finset ℤ) (hST : S  ⊆  T) (x : ℤ) :
    |missing T x - missing S x| = if x ∈ T \ S then 1 else 0 := by
  by_cases hs : x ∈ S
  · have ht := hST hs
    simp [missing, hs, ht]
  · by_cases ht : x ∈ T <;> simp [missing, hs, ht]

theorem sum_indicator_le_card (D A : Finset ℤ) :
    (∑ x ∈ D, if x ∈ A then (1 : ℤ) else 0)  ≤  A.card := by
  have hc : (D.filter (fun x => x ∈ A)).card  ≤  A.card :=
    Finset.card_le_card (fun _ hx => (Finset.mem_filter.mp hx).2)
  have he : (∑ x ∈ D, if x ∈ A then (1 : ℤ) else 0) = ((D.filter (fun x => x ∈ A)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [he]
  exact_mod_cast hc

theorem changing_period_bound (S T : Finset ℤ) (L L' : ℕ)
    (hS : S  ⊆  Finset.Ico 0 (L : ℤ)) (hT : T  ⊆  Finset.Ico 0 (L' : ℤ))
    (hbasic : S ∪ Mesh.translate S L  ⊆  T) (hL : 2 * L  ≤  L') :
    (∑ x ∈ Finset.Ico 0 (L' : ℤ), |word T L' x - word S L x|)  ≤ 
      ((T \ (S ∪ Mesh.translate S L)).card : ℤ) + ((L' : ℤ) - 2 * L) := by
  let A := T \ (S ∪ Mesh.translate S L)
  have hp (x : ℤ) (hx : x ∈ Finset.Ico 0 (L' : ℤ)) :
      |word T L' x - word S L x|  ≤ 
        (if x ∈ A then (1 : ℤ) else 0) + (if 2 * (L : ℤ)  ≤  x then 1 else 0) := by
    by_cases hxold : x < 2 * (L : ℤ)
    · have hx0 := (Finset.mem_Ico.mp hx).1
      rw [basic_word S L hS x (Finset.mem_Ico.mpr ⟨hx0, hxold⟩), word_on_period T L' hT x hx]
      change |missing T x - missing (S ∪ Mesh.translate S L) x|  ≤  _
      rw [missing_difference _ _ hbasic]
      simp only [if_neg (by omega : ¬ 2 * (L : ℤ)  ≤  x), add_zero]
      exact le_refl _
    · have hf := word_bounds T L' x
      have hg := word_bounds S L x
      have hi : (0 : ℤ)  ≤  if x ∈ A then 1 else 0 := by split_ifs <;> omega
      rw [if_pos (by omega : 2 * (L : ℤ)  ≤  x)]
      rw [abs_le]
      constructor <;> omega
  have htail : (∑ x ∈ Finset.Ico 0 (L' : ℤ), if 2 * (L : ℤ)  ≤  x then (1 : ℤ) else 0) =
      (L' : ℤ) - 2 * L := by
    have hf : (Finset.Ico (0 : ℤ) (L' : ℤ)).filter (fun x => 2 * (L : ℤ)  ≤  x) =
        Finset.Ico (2 * (L : ℤ)) (L' : ℤ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    have he : (∑ x ∈ Finset.Ico 0 (L' : ℤ), if 2 * (L : ℤ)  ≤  x then (1 : ℤ) else 0) =
        (((Finset.Ico (0 : ℤ) (L' : ℤ)).filter (fun x => 2 * (L : ℤ)  ≤  x)).card : ℤ) := by simp
    rw [he, hf, Int.card_Ico]
    omega
  calc
    _  ≤  ∑ x ∈ Finset.Ico 0 (L' : ℤ),
        ((if x ∈ A then (1 : ℤ) else 0) + (if 2 * (L : ℤ)  ≤  x then 1 else 0)) := Finset.sum_le_sum hp
    _ = (∑ x ∈ Finset.Ico 0 (L' : ℤ), if x ∈ A then (1 : ℤ) else 0) + ((L' : ℤ) - 2 * L) := by
      rw [Finset.sum_add_distrib, htail]
    _  ≤  _ := by
      have h := sum_indicator_le_card (Finset.Ico 0 (L' : ℤ)) A
      change _  ≤  (A.card : ℤ) + _
      omega

theorem actual_changing_period_bound (α β : ℝ)
    (hb0 : 0 < FloorSequence.term β 0)
    (hba0 : FloorSequence.term β 0 < FloorSequence.term α 0)
    (hab0 : FloorSequence.term α 0 < 2 * FloorSequence.term β 0) (n : ℕ) :
    (∑ x ∈ Finset.Ico 0 (PrefixBounds.period α β (n + 1)),
      |FEShift.missingWord α β (n + 1) x - FEShift.missingWord α β n x|)  ≤ 
      FECounting.growth α β n + FECounting.digitSum α β n := by
  have hL := FEShift.length_cast α β hb0 hba0 hab0 n
  have hL' := FEShift.length_cast α β hb0 hba0 hab0 (n + 1)
  have hS := FECounting.values_subset_period α β hb0 hba0 hab0 n
  have hT := FECounting.values_subset_period α β hb0 hba0 hab0 (n + 1)
  have hb := FECounting.basic_copies_subset α β n
  have hstep := FECounting.period_step α β n
  have hw := (FECounting.digitSum_bounds α β n).1
  rw [← hL] at hS hb
  rw [← hL'] at hT
  have h := changing_period_bound _ _ _ _ hS hT hb (by omega)
  rw [hL', hL] at h
  rw [FECounting.growth_eq_newValues α β hb0 hba0 hab0 n]
  change _  ≤  ((FECounting.values α β (n + 1) \
    (FECounting.values α β n ∪ Mesh.translate (FECounting.values α β n) (PrefixBounds.period α β n))).card : ℤ) + _
  change _  ≤  _ at h
  have hd : PrefixBounds.period α β (n + 1) - 2 * PrefixBounds.period α β n = FECounting.digitSum α β n := by omega
  rw [hd] at h
  exact h

end Dyadic354.PeriodChange
end

section
namespace Dyadic354.EventBoundary

open CyclicBoundary

def lift {L : ℕ} (f : ZMod L → ℤ) (x : ℤ) : ℤ := f (x : ZMod L)

theorem segment_variation_le (L : ℕ) [NeZero L] (f : ZMod L → ℤ) (a b t : ℤ)
    (hlen : b - a  ≤  L) :
    (∑ x ∈ Finset.Ico a b, |lift f (x + t) - lift f x|)  ≤  variation f (t : ZMod L) := by
  have h := IntervalSums.interval_le_period L (fun y => |f (y + (t : ZMod L)) - f y|)
    (fun _ => abs_nonneg _) a b hlen
  simpa only [lift, Int.cast_add, variation] using h

theorem compare_segment (L' : ℕ) [NeZero L'] (f : ℤ → ℤ) (g : ZMod L' → ℤ)
    (a b t C : ℤ) (ha : 0  ≤  a) (hb : b  ≤  L') (hat : 0  ≤  a + t) (hbt : b + t  ≤  L')
    (hd : (∑ x ∈ Finset.Ico 0 (L' : ℤ), |f x - lift g x|)  ≤  C) :
    (∑ x ∈ Finset.Ico a b, |f (x + t) - f x|)  ≤  variation g (t : ZMod L') + 2 * C := by
  have h := IntervalSums.replace_variation f (lift g) (Finset.Ico a b) t
  have hg := segment_variation_le L' g a b t (by omega)
  have he0 := IntervalSums.mono (fun x => |f x - lift g x|) (fun _ => abs_nonneg _) a b 0 L' ha hb
  have het := IntervalSums.mono (fun x => |f x - lift g x|) (fun _ => abs_nonneg _)
    (a + t) (b + t) 0 L' hat hbt
  have hshift := Finset.sum_Ico_add' (fun x => |f x - lift g x|) a b t
  try dsimp only at he0 het hshift
  omega

theorem add_shift_cancel (L : ℕ) [NeZero L] (f : ZMod L → ℤ) (a b s t : ℤ)
    (hlen : b - a  ≤  L) :
    (∑ x ∈ Finset.Ico a b, |lift f (x + s + t) - lift f (x + s)|)  ≤ 
      (∑ x ∈ Finset.Ico a b, |lift f (x + (s + t)) - lift f x|) + variation f (s : ZMod L) := by
  have hp : (∑ x ∈ Finset.Ico a b, |lift f (x + s + t) - lift f (x + s)|)  ≤ 
      (∑ x ∈ Finset.Ico a b, |lift f (x + (s + t)) - lift f x|) +
      (∑ x ∈ Finset.Ico a b, |lift f (x + s) - lift f x|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [add_assoc]
    have h := abs_sub_le (lift f (x + (s + t))) (lift f x) (lift f (x + s))
    rwa [abs_sub_comm (lift f x) (lift f (x + s))] at h
  have h := segment_variation_le L f a b s hlen
  omega

theorem first_digit_one (L L' : ℕ) [NeZero L] [NeZero L']
    (f : ZMod L → ℤ) (g : ZMod L' → ℤ) (a b v G G' : ℤ)
    (hba : b < a) (hab : a < 2 * b)
    (hL : (L : ℤ) = a + b) (hL' : (L' : ℤ) = 2 * (a + b) + 1 + v) (hv : 0  ≤  v)
    (haold : variation f (a : ZMod L)  ≤  2 * G)
    (hbold : variation f (b : ZMod L)  ≤  2 * G)
    (hanew : variation g ((2 * a + 1 : ℤ) : ZMod L')  ≤  2 * G')
    (hd : (∑ x ∈ Finset.Ico 0 (L' : ℤ), |lift f x - lift g x|)  ≤  G + 1 + v) :
    variation f 1  ≤  16 * G + 4 * G' + 4 * (1 + v) := by
  let τ := fun x : ZMod L => |f (x + 1) - f x|
  have hcomp := compare_segment L' (lift f) g 0 (2 * b) (2 * a + 1) (G + 1 + v)
    (by omega) (by omega) (by omega) (by omega) hd
  have hdouble := variation_double f (a : ZMod L)
  have hcast : ((2 * a : ℤ) : ZMod L) = (a : ZMod L) + (a : ZMod L) := by push_cast; ring
  have hdouble' : variation f ((2 * a : ℤ) : ZMod L)  ≤  4 * G := by rw [hcast]; omega
  have hcancel := add_shift_cancel L f 0 (2 * b) (2 * a) 1 (by omega)
  have hlocal : (∑ x ∈ Finset.Ico 0 (2 * b), τ ((x + 2 * a : ℤ) : ZMod L))  ≤  2 * G' + 6 * G + 2 * (1 + v) := by
    have he (x : ℤ) : τ ((x + 2 * a : ℤ) : ZMod L) = |lift f (x + 2 * a + 1) - lift f (x + 2 * a)| := by
      simp only [τ, lift, Int.cast_add, Int.cast_one]
    simp only [he]
    omega
  have hemod : ((2 * a : ℤ) : ZMod L) = (((L : ℤ) - 2 * b : ℤ) : ZMod L) := by
    have he : 2 * a = ((L : ℤ) - 2 * b) + L := by omega
    rw [he]
    simp
  have harc : (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, τ (x : ZMod L))  ≤  2 * G' + 6 * G + 2 * (1 + v) := by
    have he := Finset.sum_Ico_add' (fun x : ℤ => τ (x : ZMod L)) 0 (2 * b) ((L : ℤ) - 2 * b)
    have hright : 2 * b + ((L : ℤ) - 2 * b) = L := by omega
    simp only [zero_add, hright] at he
    have hm (x : ℤ) : τ ((x + 2 * a : ℤ) : ZMod L) = τ ((x + ((L : ℤ) - 2 * b) : ℤ) : ZMod L) := by
      simp only [Int.cast_add, hemod]
    simp only [hm] at hlocal
    rw [he] at hlocal
    exact hlocal
  have hcover := IntervalSums.two_arcs_cover L τ (fun _ => abs_nonneg _) b (by omega) (by omega)
  have hvarτ := variation_boundary_le f 1 (b : ZMod L)
  have harcvar := segment_variation_le L τ ((L : ℤ) - 2 * b) L b (by omega)
  have hshift : (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, τ ((x + b : ℤ) : ZMod L))  ≤ 
      (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, τ (x : ZMod L)) + variation τ (b : ZMod L) := by
    have hh : (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, τ ((x + b : ℤ) : ZMod L))  ≤ 
        (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, τ (x : ZMod L)) +
        (∑ x ∈ Finset.Ico ((L : ℤ) - 2 * b) L, |lift τ (x + b) - lift τ x|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      have h := le_abs_self (lift τ (x + b) - lift τ x)
      dsimp only [lift] at h ⊢
      omega
    omega
  change variation f 1  ≤  _ at hcover
  change variation τ (b : ZMod L)  ≤  2 * variation f (b : ZMod L) at hvarτ
  omega

theorem second_digit_one (L L' : ℕ) [NeZero L] [NeZero L']
    (f : ZMod L → ℤ) (g : ZMod L' → ℤ) (a b G G' : ℤ)
    (hb : 0 < b) (hba : b < a)
    (hL : (L : ℤ) = a + b) (hL' : (L' : ℤ) = 2 * (a + b) + 1)
    (haold : variation f (a : ZMod L)  ≤  2 * G)
    (hanew : variation g ((2 * a : ℤ) : ZMod L')  ≤  2 * G')
    (hd : (∑ x ∈ Finset.Ico 0 (L' : ℤ), |lift f x - lift g x|)  ≤  G + 1) :
    variation f 1  ≤  6 * G + 2 * G' + 2 := by
  have hcomp := compare_segment L' (lift f) g (2 * b + 1) (2 * b + 1 + L)
    (2 * a - (L' : ℤ)) (G + 1) (by omega) (by omega) (by omega) (by omega) hd
  have hnew : ((2 * a - (L' : ℤ) : ℤ) : ZMod L') = ((2 * a : ℤ) : ZMod L') := by simp
  rw [hnew] at hcomp
  have hold : ((2 * a - (L' : ℤ) : ℤ) : ZMod L) = ((2 * a - 1 : ℤ) : ZMod L) := by
    have he : 2 * a - (L' : ℤ) = (2 * a - 1) - 2 * (L : ℤ) := by omega
    rw [he]
    simp
  have heq : (∑ x ∈ Finset.Ico (2 * b + 1) (2 * b + 1 + L),
      |lift f (x + (2 * a - (L' : ℤ))) - lift f x|) =
      variation f ((2 * a - 1 : ℤ) : ZMod L) := by
    have he := IntervalSums.sum_period_start L
      (fun y => |f (y + ((2 * a - 1 : ℤ) : ZMod L)) - f y|) (2 * b + 1)
    simpa only [lift, Int.cast_add, hold, variation] using he
  rw [heq] at hcomp
  have hdouble := variation_double f (a : ZMod L)
  have ht : ((2 * a : ℤ) : ZMod L) = (a : ZMod L) + (a : ZMod L) := by push_cast; ring
  rw [← ht] at hdouble
  have hadd := variation_add_le f ((2 * a : ℤ) : ZMod L) (-((2 * a - 1 : ℤ) : ZMod L))
  have hsum : ((2 * a : ℤ) : ZMod L) + -((2 * a - 1 : ℤ) : ZMod L) = 1 := by push_cast; ring
  rw [hsum, variation_neg] at hadd
  omega

theorem actual_nonzero_boundary (α β : ℝ)
    (hb0 : 0 < FloorSequence.term β 0)
    (hba0 : FloorSequence.term β 0 < FloorSequence.term α 0)
    (hab0 : FloorSequence.term α 0 < 2 * FloorSequence.term β 0) (n : ℕ)
    (hevent : ExactBlock.IsEvent α β (n + 1)) :
    FEShift.boundary α β n 1  ≤  16 * FECounting.growth α β n +
      4 * FECounting.growth α β (n + 1) + 4 * FECounting.digitSum α β n := by
  letI : NeZero (FEShift.length α β n) := ⟨ne_of_gt (FEShift.length_positive α β hb0 hba0 hab0 n)⟩
  letI : NeZero (FEShift.length α β (n + 1)) :=
    ⟨ne_of_gt (FEShift.length_positive α β hb0 hba0 hab0 (n + 1))⟩
  let f := missing (PeriodicWord.residues (FECounting.values α β n) (FEShift.length α β n))
  let g := missing (PeriodicWord.residues (FECounting.values α β (n + 1)) (FEShift.length α β (n + 1)))
  have hL := FEShift.length_cast α β hb0 hba0 hab0 n
  have hL' := FEShift.length_cast α β hb0 hba0 hab0 (n + 1)
  have hnorm := FloorSequence.normalized_bounds α β hb0 hba0 hab0 n
  have ha := FEShift.boundary_a_le α β hb0 hba0 hab0 n
  have hb := FEShift.boundary_b_eq_a α β hb0 hba0 hab0 n
  have ha' := FEShift.boundary_a_le α β hb0 hba0 hab0 (n + 1)
  have hd := PeriodChange.actual_changing_period_bound α β hb0 hba0 hab0 n
  have hu := FloorSequence.correction_bounds α n
  have hv := FloorSequence.correction_bounds β n
  have hw := (FECounting.digitSum_event_iff α β n).mpr hevent
  have hstep := FECounting.period_step α β n
  have har : FloorSequence.term α (n + 1) = 2 * FloorSequence.term α n + FloorSequence.correction α n := by
    unfold FloorSequence.correction
    ring
  rw [FEShift.boundary_eq_cyclic α β n hL] at ha hb ⊢
  simp only [Int.cast_one]
  change variation f 1  ≤  _
  rw [FEShift.boundary_eq_cyclic α β n hL] at hb
  rw [FEShift.boundary_eq_cyclic α β (n + 1) hL', har] at ha'
  have hbd : variation f (FloorSequence.term β n : ZMod (FEShift.length α β n))  ≤  2 * FECounting.growth α β n := by
    rw [hb]
    exact ha
  have hdiff : (∑ x ∈ Finset.Ico 0 (FEShift.length α β (n + 1) : ℤ), |lift f x - lift g x|)  ≤ 
      FECounting.growth α β n + FECounting.digitSum α β n := by
    rw [hL']
    have he (x : ℤ) : |lift f x - lift g x| =
        |FEShift.missingWord α β (n + 1) x - FEShift.missingWord α β n x| := abs_sub_comm _ _
    simp only [he]
    exact hd
  dsimp only [FECounting.digitSum] at hw hstep hdiff ⊢
  by_cases hu1 : FloorSequence.correction α n = 1
  · rw [hu1] at ha' hdiff ⊢
    have hl : (FEShift.length α β (n + 1) : ℤ) =
        2 * (FloorSequence.term α n + FloorSequence.term β n) + 1 + FloorSequence.correction β n := by
      dsimp only [PrefixBounds.period] at hL hL' hstep
      omega
    exact first_digit_one _ _ f g _ _ _ _ _ hnorm.2.1 hnorm.2.2 hL hl hv.1 ha hbd ha'
      (by simpa only [add_assoc] using hdiff)
  · have hu0 : FloorSequence.correction α n = 0 := by omega
    have hv1 : FloorSequence.correction β n = 1 := by omega
    rw [hu0, hv1] at hdiff ⊢
    rw [hu0, add_zero] at ha'
    have hl : (FEShift.length α β (n + 1) : ℤ) = 2 * (FloorSequence.term α n + FloorSequence.term β n) + 1 := by
      dsimp only [PrefixBounds.period] at hL hL' hstep
      omega
    have h := second_digit_one _ _ f g _ _ _ _ hnorm.1 hnorm.2.1 hL hl ha ha' hdiff
    have hG := FECounting.growth_nonneg α β hb0 hba0 hab0 n
    have hG' := FECounting.growth_nonneg α β hb0 hba0 hab0 (n + 1)
    omega

end Dyadic354.EventBoundary
end

section
namespace Dyadic354.FEMissingRuns

open CyclicBoundary PeriodicWord

theorem successor_after_hole (S : Finset ℤ) (u : ℤ) (k : ℕ)
    (hm : Mesh.MeshOn S 0 u k) (x : ℤ) (hx0 : 0  ≤  x) (hxu : x  ≤  u) (hx : x ∉ S) :
    ∃ y ∈ S, x < y ∧ y < x + k ∧ y - 1 ∉ S := by
  let A := S.filter (fun y => x  ≤  y)
  have hA : A.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hm.1.2.1, hxu⟩⟩
  let y := A.min' hA
  have hy := Finset.mem_filter.mp (A.min'_mem hA)
  have hxy : x < y := by
    by_contra h
    have he : x = y := by omega
    exact hx (he ▸ hy.1)
  obtain ⟨w, hw, hxw, hwk⟩ := hm.2 x hx0 hxu
  have hyw := A.min'_le w (Finset.mem_filter.mpr ⟨hw, hxw⟩)
  refine ⟨y, hy.1, hxy, by omega, ?_⟩
  intro hy1
  have hh := A.min'_le (y - 1) (Finset.mem_filter.mpr ⟨hy1, by omega⟩)
  omega

theorem internal_holes_card (S : Finset ℤ) (L k : ℕ) [NeZero L] (u : ℤ)
    (hS : S  ⊆  Finset.Ico 0 (L : ℤ)) (hm : Mesh.MeshOn S 0 u k) :
    (Finset.Icc 0 u \ S).card  ≤  (exits (residues S L) (-1)).card * k := by
  classical
  let H := Finset.Icc 0 u \ S
  have hh (x : {z // z ∈ H}) : ∃ y ∈ S, x.val < y ∧ y < x.val + k ∧ y - 1 ∉ S := by
    have hx := Finset.mem_sdiff.mp x.property
    have hb := Finset.mem_Icc.mp hx.1
    exact successor_after_hole S u k hm x.val hb.1 hb.2 hx.2
  let next := fun x : {z // z ∈ H} => Classical.choose (hh x)
  have hn (x : {z // z ∈ H}) : next x ∈ S ∧ x.val < next x ∧ next x < x.val + k ∧ next x - 1 ∉ S :=
    Classical.choose_spec (hh x)
  let D := (exits (residues S L) (-1)).product (Finset.range k)
  have hmem (x : {z // z ∈ H}) : ((next x : ZMod L), (next x - x.val).toNat) ∈ D := by
    have hp := hn x
    have hx0 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp x.property).1).1
    have hyb := Finset.mem_Ico.mp (hS hp.1)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_range.mpr (by omega)⟩
    refine ⟨Finset.mem_image.mpr ⟨next x, hp.1, rfl⟩, ?_⟩
    intro hbad
    have hc : ((next x : ZMod L) + -1) = ((next x - 1 : ℤ) : ZMod L) := by push_cast; ring
    rw [hc] at hbad
    exact hp.2.2.2 ((cast_mem_iff S L hS _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).mp hbad)
  let f : {z // z ∈ H} → {p // p ∈ D} := fun x => ⟨((next x : ZMod L), (next x - x.val).toNat), hmem x⟩
  have hinj : Function.Injective f := by
    intro x y he
    have he' := congrArg Subtype.val he
    have h1 : (next x : ZMod L) = (next y : ZMod L) := congrArg Prod.fst he'
    have h2 : (next x - x.val).toNat = (next y - y.val).toNat := congrArg Prod.snd he'
    have hx := hn x
    have hy := hn y
    have hnxy := cast_injective L (next x) (next y) (hS hx.1) (hS hy.1) h1
    apply Subtype.ext
    omega
  have hc := Finset.card_le_card_of_injective hinj
  change H.card  ≤  D.card at hc
  dsimp only [D] at hc
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range] at hc
  exact hc

theorem holes_split_bound (S : Finset ℤ) (L : ℕ) (u : ℤ) (huL : u < L) :
    ((Finset.Ico 0 (L : ℤ) \ S).card : ℤ)  ≤  (Finset.Icc 0 u \ S).card + ((L : ℤ) - u) := by
  have hsub : Finset.Ico 0 (L : ℤ) \ S  ⊆  (Finset.Icc 0 u \ S) ∪ Finset.Ico (u + 1) (L : ℤ) := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hxb := Finset.mem_Ico.mp hx'.1
    by_cases hxu : x  ≤  u
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hxb.1, hxu⟩, hx'.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hxb.2⟩)
  have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  rw [Int.card_Ico] at hc
  omega

theorem holes_boundary_bound (S : Finset ℤ) (L k : ℕ) [NeZero L] (u : ℤ)
    (hS : S  ⊆  Finset.Ico 0 (L : ℤ)) (hm : Mesh.MeshOn S 0 u k) :
    2 * ((Finset.Ico 0 (L : ℤ) \ S).card : ℤ)  ≤ 
      (k : ℤ) * variation (missing (residues S L)) 1 + 2 * ((L : ℤ) - u) := by
  have hu := Finset.mem_Ico.mp (hS hm.1.2.1)
  have hc := holes_split_bound S L u hu.2
  have hi : ((Finset.Icc 0 u \ S).card : ℤ)  ≤ 
      ((exits (residues S L) (-1)).card : ℤ) * (k : ℤ) := by
    exact_mod_cast internal_holes_card S L k u hS hm
  have hj := variation_missing (residues S L) (-1)
  rw [variation_neg] at hj
  nlinarith

set_option maxHeartbeats 1000000 in
theorem actual_holes_boundary_bound (α β : ℝ)
    (hb0 : 0 < FloorSequence.term β 0)
    (hba0 : FloorSequence.term β 0 < FloorSequence.term α 0)
    (hab0 : FloorSequence.term α 0 < 2 * FloorSequence.term β 0) (n : ℕ) :
    2 * FECounting.deficit α β n  ≤ 
      FloorSequence.term β 0 * FEShift.boundary α β n 1 + 2 * FECounting.padding α β n := by
  letI : NeZero (FEShift.length α β n) := ⟨ne_of_gt (FEShift.length_positive α β hb0 hba0 hab0 n)⟩
  have hL := FEShift.length_cast α β hb0 hba0 hab0 n
  have hs := FECounting.values_subset_period α β hb0 hba0 hab0 n
  rw [← hL] at hs
  have hk : 0 < (FloorSequence.term β 0).toNat := by omega
  have hm := Mesh.meshOn_of_gap_le _ _ _ _ (PrefixBounds.actual_prefix_encloses α β hb0 hba0 hab0 n)
    hk (PrefixBounds.actual_prefix_gap α β hb0 hba0 hab0 n)
  have h := holes_boundary_bound (FECounting.values α β n) (FEShift.length α β n)
    (FloorSequence.term β 0).toNat (PrefixBounds.total α β n) hs hm
  rw [hL, Int.toNat_of_nonneg (le_of_lt hb0)] at h
  rw [FECounting.deficit_eq_holes α β hb0 hba0 hab0 n,
    FEShift.boundary_eq_cyclic α β n hL]
  simpa only [Int.cast_one, FECounting.holes, FECounting.padding] using h

end Dyadic354.FEMissingRuns
end

section
namespace Dyadic354.UnitMesh

theorem mem_extend (W : Finset ℤ) (c : ℕ → ℤ) (w : ℤ) (hw : w ∈ W) :
    ∀ t, w ∈ Mesh.extend W c t := by
  intro t
  induction t with
  | zero => exact hw
  | succ t ih => exact Finset.mem_union_left _ ih

theorem add_sum_mem_extend (W : Finset ℤ) (c : ℕ → ℤ) (w : ℤ) (hw : w ∈ W) :
    ∀ t, w + (∑ i ∈ Finset.range t, c i) ∈ Mesh.extend W c t := by
  intro t
  induction t with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using (show w ∈ Mesh.extend W c 0 from hw)
  | succ t ih =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨w + (∑ i ∈ Finset.range t, c i), ih, ?_⟩
      rw [Finset.sum_range_succ]
      ring

theorem positive_sum_ge_length (c : ℕ → ℤ) (hc : ∀ i, 0 < c i) (t : ℕ) :
    (t : ℤ)  ≤  ∑ i ∈ Finset.range t, c i := by
  calc
    (t : ℤ) = ∑ _i ∈ Finset.range t, (1 : ℤ) := by simp
    _  ≤  ∑ i ∈ Finset.range t, c i := Finset.sum_le_sum (fun i _ => by have := hc i; omega)

theorem unit_mesh_half_line (v : ℕ → ℤ) (N : ℕ) (W : Finset ℤ) (hW : W.Nonempty)
    (hsub : W  ⊆  PermanentMesh.prefixSums v N) (hg : Mesh.gap W  ≤  1)
    (hs : v N  ≤  Mesh.span W hW) (hpos : ∀ t, 0 < v (N + t))
    (hdbl : ∀ t, v (N + (t + 1))  ≤  2 * v (N + t)) :
    ∀ z : ℤ, W.min' hW  ≤  z → IsSubsetSum v z := by
  intro z hz
  let c := fun i => v (N + i)
  let t := (z - W.max' hW).toNat
  let V := Mesh.extend W c t
  have hV : V.Nonempty := Mesh.extend_nonempty W hW c t
  have hprop := Mesh.propagate_iterate W hW c 1 hpos hdbl
    (show c 0  ≤  Mesh.span W hW from hs) hg t
  have hleft := V.min'_le (W.min' hW) (mem_extend W c _ (W.min'_mem hW) t)
  have hright := V.le_max' (W.max' hW + ∑ i ∈ Finset.range t, c i)
    (add_sum_mem_extend W c _ (W.max'_mem hW) t)
  have hsum := positive_sum_ge_length c hpos t
  have ht : z  ≤  W.max' hW + (t : ℤ) := by dsimp [t]; omega
  have hmesh := Mesh.meshOn_of_gap_le V (V.min' hV) (V.max' hV) 1
    (Mesh.encloses_min_max V hV) (by decide) hprop.1
  obtain ⟨w, hw, hzw, hwz⟩ := hmesh.2 z (by omega) (by omega)
  have heq : w = z := by norm_num at hwz; omega
  have hzV : z ∈ V := heq ▸ hw
  have hzP := PermanentMesh.extend_subset_prefix v N W hsub t hzV
  obtain ⟨s, _, he⟩ := (mem_finiteSubsetSums _ _ _).mp hzP
  exact ⟨s, he⟩

theorem unit_mesh_complete (v : ℕ → ℤ) (N : ℕ) (W : Finset ℤ) (hW : W.Nonempty)
    (hsub : W  ⊆  PermanentMesh.prefixSums v N) (hg : Mesh.gap W  ≤  1)
    (hs : v N  ≤  Mesh.span W hW) (hpos : ∀ t, 0 < v (N + t))
    (hdbl : ∀ t, v (N + (t + 1))  ≤  2 * v (N + t)) : IndexedComplete v := by
  apply (indexedComplete_iff v).mpr
  exact ⟨W.min' hW, unit_mesh_half_line v N W hW hsub hg hs hpos hdbl⟩

end Dyadic354.UnitMesh
end

section
namespace Dyadic354.BlockLength

open FloorSequence FloorDescent

theorem threshold_le_square (p q : ℤ) (hqp : q < p) (hpq : p < 2 * q) :
    InitialMesh.threshold p q  ≤  16 * p ^ 2 := by
  have hp : 3  ≤  p := by omega
  have hm := mul_le_mul_of_nonneg_left (show q  ≤  p - 1 by omega) (show 0  ≤  p by omega)
  have hs := mul_nonneg (show 0  ≤  p - 3 by omega) (show 0  ≤  p by omega)
  unfold InitialMesh.threshold
  nlinarith

theorem floor_upper (α : ℝ) (n : ℕ) :
    term α n < (term α 0 + 1) * (2 : ℤ) ^ n := by
  have h0 : α < (term α 0 : ℝ) + 1 := by
    simp [floorMultiples]
  have hn : (term α n : ℝ)  ≤  (2 : ℝ) ^ n * α := Int.floor_le _
  have hm := mul_lt_mul_of_pos_left h0 (pow_pos (show (0 : ℝ) < 2 by norm_num) n)
  have hr : (term α n : ℝ) < (((term α 0 + 1) * (2 : ℤ) ^ n : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hr

theorem coordinate_upper (α β : ℝ) (n : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0) :
    0 < pCoord α β n ∧ pCoord α β n  ≤  term α n ∧
      pCoord α β n < (term α 0 + 1) * (2 : ℤ) ^ n := by
  have hn := normalized_bounds α β hb0 hba0 hab0 n
  obtain ⟨hq, hqp, _, _, ha, _⟩ := gcd_coordinates α β n hn.1 hn.2.1 hn.2.2
  have hp : 0 < pCoord α β n := lt_trans hq hqp
  have hd : (1 : ℤ)  ≤  modulus α β n := by
    have h := modulus_positive α β n hn.1
    omega
  have hle : pCoord α β n  ≤  term α n := by nlinarith
  exact ⟨hp, hle, lt_of_le_of_lt hle (floor_upper α n)⟩

noncomputable def growthConstant (α : ℝ) : ℕ := (16 * (term α 0 + 1) ^ 2).toNat

theorem growthConstant_bound (α : ℝ) :
    16 * (term α 0 + 1) ^ 2  ≤  (2 : ℤ) ^ growthConstant α := by
  have hz : 0  ≤  16 * (term α 0 + 1) ^ 2 := by positivity
  have hN : (16 * (term α 0 + 1) ^ 2).toNat <
      2 ^ (16 * (term α 0 + 1) ^ 2).toNat := Nat.lt_two_pow_self
  have hZ : ((16 * (term α 0 + 1) ^ 2).toNat : ℤ) <
      (2 : ℤ) ^ (16 * (term α 0 + 1) ^ 2).toNat := by exact_mod_cast hN
  rw [Int.toNat_of_nonneg hz] at hZ
  exact le_of_lt hZ

theorem threshold_of_length (α β : ℝ) (n ℓ : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hℓ : 2 * n + growthConstant α  ≤  ℓ) :
    InitialMesh.threshold (pCoord α β n) (qCoord α β n)  ≤  (2 : ℤ) ^ ℓ := by
  have hn := normalized_bounds α β hb0 hba0 hab0 n
  obtain ⟨_, hqp, hpq, _, _, _⟩ := gcd_coordinates α β n hn.1 hn.2.1 hn.2.2
  have hp := coordinate_upper α β n hb0 hba0 hab0
  have hA : 0  ≤  (term α 0 + 1) * (2 : ℤ) ^ n :=
    mul_nonneg (by omega) (by positivity)
  have hs : (pCoord α β n) ^ 2  ≤  ((term α 0 + 1) * (2 : ℤ) ^ n) ^ 2 := by nlinarith
  have hexp : ((2 : ℤ) ^ n) ^ 2 = (2 : ℤ) ^ (2 * n) := by
    rw [← pow_mul, Nat.mul_comm]
  calc
    InitialMesh.threshold (pCoord α β n) (qCoord α β n)  ≤  16 * (pCoord α β n) ^ 2 :=
      threshold_le_square _ _ hqp hpq
    _  ≤  16 * (term α 0 + 1) ^ 2 * ((2 : ℤ) ^ n) ^ 2 := by nlinarith [hs]
    _ = 16 * (term α 0 + 1) ^ 2 * (2 : ℤ) ^ (2 * n) := by rw [hexp]
    _  ≤  (2 : ℤ) ^ growthConstant α * (2 : ℤ) ^ (2 * n) :=
      mul_le_mul_of_nonneg_right (growthConstant_bound α) (by positivity)
    _ = (2 : ℤ) ^ (2 * n + growthConstant α) := by rw [← pow_add, Nat.add_comm]
    _  ≤  (2 : ℤ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ

theorem next_event_length_descent (α β : ℝ) (n m : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hnm : n < m) (hno : ∀ t, n < t → t < m → ¬ ExactBlock.IsEvent α β t)
    (hm : ExactBlock.IsEvent α β m) (hlen : 2 * n + growthConstant α  ≤  m - n) :
    ∀ t, m + 3  ≤  t →
      gapAt α β t (normalized_bounds α β hb0 hba0 hab0 t).1  ≤ 
        gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1 - 1 := by
  exact next_event_descent α β n m hb0 hba0 hab0 hnm hno hm
    (threshold_of_length α β n (m - n) hb0 hba0 hab0 hlen)

end Dyadic354.BlockLength
end

section
namespace Dyadic354.LowGap

open FloorSequence FloorDescent

theorem long_block_complete (α β : ℝ) (n ℓ : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hℓ : 0 < ℓ)
    (hzero : ∀ i, i + 1 < ℓ → ExactBlock.digits α β (n + i) = (false, false))
    (hevent : ExactBlock.IsEvent α β (n + ℓ))
    (hK : InitialMesh.threshold (pCoord α β n) (qCoord α β n)  ≤  (2 : ℤ) ^ ℓ)
    (hlow : gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1  ≤  1) :
    IndexedComplete (interleave α β 2) := by
  let r := n + ℓ + 3
  obtain ⟨W, hW, hsub, hgap, hspan⟩ := long_block_mesh α β n ℓ hb0 hba0 hab0
    hℓ hzero hevent hK
  have hsub' : W  ⊆  PermanentMesh.prefixSums (PairReindex.sortedTail α β r) (2 * r) := by
    change W  ⊆  PermanentMesh.prefixSums (fun j => interleave α β 2 (PairReindex.swapAfter r j)) (2 * r)
    rw [PairReindex.prefixSums_reindex]
    exact hsub
  have hnext : PairReindex.sortedTail α β r (2 * r)  ≤  Mesh.span W hW := by
    have he := PairReindex.sortedTail_even α β r 0
    simp only [Nat.mul_zero, Nat.add_zero] at he
    rw [he]
    exact hspan
  have hcomplete := UnitMesh.unit_mesh_complete (PairReindex.sortedTail α β r) (2 * r)
    W hW hsub' (by omega) hnext
    (PairReindex.sortedTail_positive α β r hb0 hba0 hab0)
    (PairReindex.sortedTail_doubling α β r hb0 hba0 hab0)
  exact (PairReindex.indexedComplete_reindex_iff (interleave α β 2) r).mp hcomplete

theorem next_event_length_complete (α β : ℝ) (n m : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hnm : n < m) (hno : ∀ t, n < t → t < m → ¬ ExactBlock.IsEvent α β t)
    (hm : ExactBlock.IsEvent α β m) (hlen : 2 * n + BlockLength.growthConstant α  ≤  m - n)
    (hlow : gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1  ≤  1) :
    IndexedComplete (interleave α β 2) := by
  have he : n + (m - n) = m := Nat.add_sub_of_le (le_of_lt hnm)
  exact long_block_complete α β n (m - n) hb0 hba0 hab0 (by omega)
    (ExactBlock.no_events_zero_digits α β n m hno) (by rwa [he])
    (BlockLength.threshold_of_length α β n (m - n) hb0 hba0 hab0 hlen) hlow

end Dyadic354.LowGap
end

section
namespace Dyadic354.EventGaps

open FloorSequence FloorDescent

theorem eventually_not_of_eventual_descent (g : ℕ → ℕ) (Q : ℕ → Prop)
    (hd : ∀ n, Q n → ∃ B, ∀ t, B  ≤  t → Q t → g t < g n) :
    ∃ N, ∀ n, N  ≤  n → ¬ Q n := by
  classical
  by_contra hn
  push_neg at hn
  have impossible : ∀ k, ∀ n, g n = k → Q n → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro n he hQ
        obtain ⟨B, hB⟩ := hd n hQ
        obtain ⟨t, ht, htQ⟩ := hn B
        have hlt : g t < k := by rw [← he]; exact hB t ht htQ
        exact ih (g t) hlt t rfl htQ
  obtain ⟨n, _, hQ⟩ := hn 0
  exact impossible (g n) n rfl hQ

def QualifyingGap (α β : ℝ) (n m : ℕ) : Prop :=
  n < m ∧ (∀ t, n < t → t < m → ¬ ExactBlock.IsEvent α β t) ∧
    ExactBlock.IsEvent α β m ∧ 2 * n + BlockLength.growthConstant α  ≤  m - n

theorem incomplete_eventually_no_qualifying (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hinc : ¬ IndexedComplete (interleave α β 2)) :
    ∃ N, ∀ n, N  ≤  n → ¬ ∃ m, QualifyingGap α β n m := by
  apply eventually_not_of_eventual_descent
    (fun n => gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1)
    (fun n => ∃ m, QualifyingGap α β n m)
  intro n hQ
  obtain ⟨m, hnm, hno, hm, hlen⟩ := hQ
  have hlarge : 1 < gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1 := by
    by_contra hlow
    exact hinc (LowGap.next_event_length_complete α β n m hb0 hba0 hab0 hnm hno hm hlen (by omega))
  refine ⟨m + 3, ?_⟩
  intro t ht _hQt
  have hd := BlockLength.next_event_length_descent α β n m hb0 hba0 hab0 hnm hno hm hlen t ht
  omega

theorem unbounded_qualifying_complete (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hQ : ∀ N, ∃ n m, N  ≤  n ∧ QualifyingGap α β n m) :
    IndexedComplete (interleave α β 2) := by
  by_contra hinc
  obtain ⟨N, hN⟩ := incomplete_eventually_no_qualifying α β hb0 hba0 hab0 hinc
  obtain ⟨n, m, hn, hnm⟩ := hQ N
  exact hN n hn ⟨m, hnm⟩

theorem incomplete_event_step_bound (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hinc : ¬ IndexedComplete (interleave α β 2)) :
    ∃ N, ∀ n, N  ≤  n → ∀ m, n < m →
      (∀ t, n < t → t < m → ¬ ExactBlock.IsEvent α β t) →
      ExactBlock.IsEvent α β m → m < 3 * n + BlockLength.growthConstant α := by
  obtain ⟨N, hN⟩ := incomplete_eventually_no_qualifying α β hb0 hba0 hab0 hinc
  refine ⟨N, ?_⟩
  intro n hn m hnm hno hm
  by_contra hge
  exact hN n hn ⟨m, hnm, hno, hm, by omega⟩

theorem incomplete_event_factor_four (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hinc : ¬ IndexedComplete (interleave α β 2)) :
    ∃ N, ∀ n, N  ≤  n → ∀ m, n < m →
      (∀ t, n < t → t < m → ¬ ExactBlock.IsEvent α β t) →
      ExactBlock.IsEvent α β m → m  ≤  4 * n := by
  obtain ⟨N, hN⟩ := incomplete_event_step_bound α β hb0 hba0 hab0 hinc
  refine ⟨max N (BlockLength.growthConstant α), ?_⟩
  intro n hn m hnm hno hm
  have h := hN n (by omega) m hnm hno hm
  omega

end Dyadic354.EventGaps
end

section
namespace Dyadic354.EventInfinitude

open FloorSequence ExactBlock

theorem zero_tail_dyadic (α : ℝ) (N : ℕ)
    (hz : ∀ i, bit α (N + i) = false) :
    α = (term α N : ℝ) / (2 : ℝ) ^ N := by
  have hg (i : ℕ) : term α (N + i) = (2 : ℤ) ^ i * term α N :=
    exact_block α N (i + 1) (fun j _ => hz j) i (by omega)
  have hlo : (term α N : ℝ)  ≤  (2 : ℝ) ^ N * α :=
    Int.floor_le ((2 : ℝ) ^ N * α)
  have heq : (2 : ℝ) ^ N * α = (term α N : ℝ) := by
    by_contra hne
    have hδ : 0 < (2 : ℝ) ^ N * α - (term α N : ℝ) := by
      exact sub_pos.mpr (lt_of_le_of_ne hlo (Ne.symm hne))
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt
      (1 / ((2 : ℝ) ^ N * α - (term α N : ℝ))) (by norm_num : (1 : ℝ) < 2)
    have hi' := (div_lt_iff₀ hδ).mp hi
    have hu := Int.lt_floor_add_one ((2 : ℝ) ^ (N + i) * α)
    change (2 : ℝ) ^ (N + i) * α < (term α (N + i) : ℝ) + 1 at hu
    rw [hg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add] at hu
    nlinarith
  apply (eq_div_iff (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0))).mpr
  simpa only [mul_comm] using heq

theorem no_events_tail_digits (α β : ℝ) (N : ℕ)
    (hno : ∀ t, N < t → ¬ IsEvent α β t) :
    ∀ i, digits α β (N + i) = (false, false) := by
  intro i
  by_contra h
  apply hno (N + i + 1) (by omega)
  exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using h⟩

theorem events_unbounded (α β : ℝ) (hirr : Irrational (α / β)) :
    ∀ N, ∃ t, N < t ∧ IsEvent α β t := by
  intro N
  by_contra h
  push_neg at h
  have hz := no_events_tail_digits α β N h
  have ha := zero_tail_dyadic α N (fun i => congrArg Prod.fst (hz i))
  have hb := zero_tail_dyadic β N (fun i => congrArg Prod.snd (hz i))
  apply hirr.ne_rational (term α N) (term β N)
  conv_lhs => rw [ha, hb]
  exact div_div_div_cancel_right₀ (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0)) _ _

noncomputable def nextEvent (α β : ℝ) (hirr : Irrational (α / β)) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (events_unbounded α β hirr n)

theorem nextEvent_spec (α β : ℝ) (hirr : Irrational (α / β)) (n : ℕ) :
    n < nextEvent α β hirr n ∧ IsEvent α β (nextEvent α β hirr n) := by
  classical
  exact Nat.find_spec (events_unbounded α β hirr n)

theorem no_event_before_next (α β : ℝ) (hirr : Irrational (α / β)) (n t : ℕ)
    (hnt : n < t) (ht : t < nextEvent α β hirr n) : ¬ IsEvent α β t := by
  classical
  intro he
  have hle : nextEvent α β hirr n  ≤  t := Nat.find_min' (events_unbounded α β hirr n) ⟨hnt, he⟩
  omega

theorem incomplete_nextEvent_factor_four (α β : ℝ) (hirr : Irrational (α / β))
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hinc : ¬ IndexedComplete (interleave α β 2)) :
    ∃ N, ∀ n, N  ≤  n → nextEvent α β hirr n  ≤  4 * n := by
  obtain ⟨N, hN⟩ := EventGaps.incomplete_event_factor_four α β hb0 hba0 hab0 hinc
  refine ⟨N, ?_⟩
  intro n hn
  exact hN n hn _ (nextEvent_spec α β hirr n).1
    (fun t hnt ht => no_event_before_next α β hirr n t hnt ht)
    (nextEvent_spec α β hirr n).2

end Dyadic354.EventInfinitude
end

section
namespace Dyadic354.FERecurrence

open FloorSequence FECounting

open scoped Classical

noncomputable def eventCount (α β : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if digitSum α β i = 0 then 0 else 1

theorem eventCount_card (α β : ℝ) (n : ℕ) :
    eventCount α β n = ((Finset.range n).filter (fun i => ExactBlock.IsEvent α β (i + 1))).card := by
  rw [Finset.card_filter]
  unfold eventCount
  apply Finset.sum_congr rfl
  intro i _
  rw [← digitSum_event_iff]
  by_cases h : digitSum α β i = 0 <;> simp [h]

theorem eventCount_step (α β : ℝ) (n : ℕ) :
    eventCount α β (n + 1) = eventCount α β n + if digitSum α β n = 0 then 0 else 1 := by
  exact Finset.sum_range_succ _ n

theorem eventCount_step_bounds (α β : ℝ) (n : ℕ) :
    eventCount α β n  ≤  eventCount α β (n + 1) ∧ eventCount α β (n + 1)  ≤  eventCount α β n + 1 := by
  rw [eventCount_step]
  split_ifs <;> omega

theorem eventCount_mono (α β : ℝ) : Monotone (eventCount α β) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (eventCount_step_bounds α β n).1

theorem eventCount_le (α β : ℝ) (n : ℕ) : eventCount α β n  ≤  n := by
  induction n with
  | zero => simp [eventCount]
  | succ n ih => have h := eventCount_step_bounds α β n; omega

theorem eventCount_unbounded (α β : ℝ) (hi : Irrational (α / β)) :
    ∀ k, ∃ n, k  ≤  eventCount α β n := by
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨t, ht, he⟩ := EventInfinitude.events_unbounded α β hi n
      have hh := eventCount_mono α β (show n  ≤  t - 1 by omega)
      have he' : ExactBlock.IsEvent α β ((t - 1) + 1) := by simpa only [Nat.sub_add_cancel (by omega : 1  ≤  t)] using he
      have hw := (digitSum_event_iff α β (t - 1)).mpr he'
      have hstep := eventCount_step α β (t - 1)
      rw [if_neg hw, Nat.sub_add_cancel (by omega : 1  ≤  t)] at hstep
      exact ⟨t, by omega⟩

theorem initial_second_ge_two (α β : ℝ)
    (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0) : 2  ≤  term β 0 := by omega

theorem two_step_scaled (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (he : ExactBlock.IsEvent α β (n + 1)) :
    8 * term β 0 * deficit α β (n + 2)  ≤ 
      (32 * term β 0 - 1) * deficit α β n + padding α β n + 52 * term β 0 := by
  have hb := FEMissingRuns.actual_holes_boundary_bound α β hb0 hba0 hab0 n
  have hj := EventBoundary.actual_nonzero_boundary α β hb0 hba0 hab0 n he
  have hg := growth_nonneg α β hb0 hba0 hab0 n
  have hg' := growth_nonneg α β hb0 hba0 hab0 (n + 1)
  have hw := digitSum_bounds α β n
  have hw' := digitSum_bounds α β (n + 1)
  have h0 := deficit_step α β n
  have h1 := deficit_step α β (n + 1)
  have hcost : deficit α β n - padding α β n - 4 * term β 0  ≤ 
      8 * term β 0 * (growth α β n + growth α β (n + 1)) := by
    nlinarith
  have hq : deficit α β (n + 2)  ≤  4 * deficit α β n + 6 - (growth α β n + growth α β (n + 1)) := by
    change deficit α β (n + 2) = _ at h1
    omega
  nlinarith

noncomputable def rho (β : ℝ) : ℝ := 1 - 1 / (32 * (term β 0 : ℝ))
noncomputable def sigma (β : ℝ) : ℝ := 1 - 1 / (64 * (term β 0 : ℝ))
noncomputable def normalized (α β : ℝ) (n : ℕ) : ℝ := (deficit α β n : ℝ) / (2 : ℝ) ^ n

noncomputable def potential (α β : ℝ) (n : ℕ) : ℝ :=
  normalized α β n + 9 * ((n : ℝ) + 1) / (2 : ℝ) ^ n

theorem normalized_nonneg (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : 0  ≤  normalized α β n := by
  apply div_nonneg
  · exact_mod_cast deficit_nonneg α β hb0 hba0 hab0 n
  · positivity

theorem normalized_zero_step (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (hw : digitSum α β n = 0) : normalized α β (n + 1)  ≤  normalized α β n := by
  have h := deficit_step α β n
  have hg := growth_nonneg α β hb0 hba0 hab0 n
  rw [hw] at h
  have hr : (deficit α β (n + 1) : ℝ)  ≤  2 * (deficit α β n : ℝ) := by exact_mod_cast (show deficit α β (n + 1)  ≤  2 * deficit α β n by omega)
  unfold normalized
  rw [pow_succ]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n * 2)).mpr
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  nlinarith

theorem rho_bounds (β : ℝ) (hN : 2  ≤  term β 0) :
    (63 : ℝ) / 64  ≤  rho β ∧ rho β  ≤  1 := by
  have h : (2 : ℝ)  ≤  term β 0 := by exact_mod_cast hN
  unfold rho
  constructor
  · have hdiv : 1 / (32 * (term β 0 : ℝ))  ≤  (1 : ℝ) / 64 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith
    linarith
  · have : 0  ≤  1 / (32 * (term β 0 : ℝ)) := by positivity
    linarith

theorem sigma_bounds (β : ℝ) (hN : 2  ≤  term β 0) :
    (1 : ℝ) / 2  ≤  sigma β ∧ sigma β  ≤  1 ∧ rho β  ≤  (sigma β) ^ 2 := by
  have h : (2 : ℝ)  ≤  term β 0 := by exact_mod_cast hN
  have he : 0  ≤  1 / (64 * (term β 0 : ℝ)) := by positivity
  have he' : 1 / (64 * (term β 0 : ℝ))  ≤  (1 : ℝ) / 2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  have hr : rho β = 1 - 2 * (1 / (64 * (term β 0 : ℝ))) := by
    unfold rho
    ring
  rw [hr]
  unfold sigma
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith [sq_nonneg (1 / (64 * (term β 0 : ℝ)))]

theorem normalized_step (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : normalized α β (n + 1)  ≤  normalized α β n + 1 / (2 : ℝ) ^ n := by
  have h := deficit_step α β n
  have hg := growth_nonneg α β hb0 hba0 hab0 n
  have hw := digitSum_bounds α β n
  have hr : (deficit α β (n + 1) : ℝ)  ≤  2 * (deficit α β n : ℝ) + 2 := by
    exact_mod_cast (show deficit α β (n + 1)  ≤  2 * deficit α β n + 2 by omega)
  unfold normalized
  rw [pow_succ]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n * 2)).mpr
  field_simp
  nlinarith

theorem normalized_two_step (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (he : ExactBlock.IsEvent α β (n + 1)) :
    normalized α β (n + 2)  ≤  rho β * normalized α β n +
      2 * ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
  have hN : (2 : ℝ)  ≤  term β 0 := by exact_mod_cast initial_second_ge_two α β hba0 hab0
  have hs : 8 * (term β 0 : ℝ) * (deficit α β (n + 2) : ℝ)  ≤ 
      (32 * (term β 0 : ℝ) - 1) * (deficit α β n : ℝ) +
        (padding α β n : ℝ) + 52 * (term β 0 : ℝ) := by
    exact_mod_cast two_step_scaled α β hb0 hba0 hab0 n he
  have hb : (padding α β n : ℝ) < 3 * (term β 0 : ℝ) + 2 * (n : ℝ) := by
    exact_mod_cast (padding_bound α β hba0 hab0 n).2
  have hn : (0 : ℝ)  ≤  n := by positivity
  have hq : (deficit α β (n + 2) : ℝ) / 4  ≤ 
      rho β * (deficit α β n : ℝ) + 2 * ((n : ℝ) + 1) := by
    unfold rho
    apply (mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 32 * (term β 0 : ℝ))).mp
    field_simp
    nlinarith
  unfold normalized
  rw [pow_add]
  norm_num
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n * 4)).mpr
  field_simp
  nlinarith

theorem potential_nonneg (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : 0  ≤  potential α β n := by
  have h := normalized_nonneg α β hb0 hba0 hab0 n
  unfold potential
  positivity

theorem normalized_le_potential (α β : ℝ) (n : ℕ) :
    normalized α β n  ≤  potential α β n := by
  unfold potential
  have : 0  ≤  9 * ((n : ℝ) + 1) / (2 : ℝ) ^ n := by positivity
  linarith

theorem potential_zero_step (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (hw : digitSum α β n = 0) : potential α β (n + 1)  ≤  potential α β n := by
  have h := normalized_zero_step α β hb0 hba0 hab0 n hw
  have herr : 9 * ((n : ℝ) + 1 + 1) / (2 : ℝ) ^ (n + 1)  ≤ 
      9 * ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
    rw [pow_succ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n * 2)).mpr
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  unfold potential
  push_cast
  linarith

theorem potential_two_step (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (he : ExactBlock.IsEvent α β (n + 1)) :
    potential α β (n + 2)  ≤  (sigma β) ^ 2 * potential α β n := by
  have hz := normalized_two_step α β hb0 hba0 hab0 n he
  have hr := rho_bounds β (initial_second_ge_two α β hba0 hab0)
  have hs := sigma_bounds β (initial_second_ge_two α β hba0 hab0)
  have hv := potential_nonneg α β hb0 hba0 hab0 n
  have herr : 2 * ((n : ℝ) + 1) / (2 : ℝ) ^ n +
      9 * ((n : ℝ) + 2 + 1) / (2 : ℝ) ^ (n + 2)  ≤ 
      rho β * (9 * ((n : ℝ) + 1) / (2 : ℝ) ^ n) := by
    rw [pow_add]
    norm_num
    apply (mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ n)).mp
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmain : potential α β (n + 2)  ≤  rho β * potential α β n := by
    unfold potential
    push_cast
    nlinarith
  exact hmain.trans (mul_le_mul_of_nonneg_right hs.2.2 hv)

theorem normalized_step_le_potential (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : normalized α β (n + 1)  ≤  potential α β n := by
  have h := normalized_step α β hb0 hba0 hab0 n
  have hc : 1 / (2 : ℝ) ^ n  ≤  9 * ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  unfold potential
  linarith

end Dyadic354.FERecurrence
end

section
namespace Dyadic354.DBDigits

open FloorSequence FECounting FERecurrence

noncomputable def residual (γ : ℝ) (i : ℕ) : ℝ := (2 : ℝ) ^ i * γ - (term γ i : ℝ)
noncomputable def error (α β : ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (residual α (n + i) + residual β (n + i))

theorem residual_bounds (γ : ℝ) (i : ℕ) : 0  ≤  residual γ i ∧ residual γ i < 1 := by
  have hlo := Int.floor_le ((2 : ℝ) ^ i * γ)
  have hhi := Int.lt_floor_add_one ((2 : ℝ) ^ i * γ)
  change 0  ≤  (2 : ℝ) ^ i * γ - (⌊(2 : ℝ) ^ i * γ⌋ : ℝ) ∧
    (2 : ℝ) ^ i * γ - (⌊(2 : ℝ) ^ i * γ⌋ : ℝ) < 1
  constructor <;> linarith

theorem residual_step (γ : ℝ) (i : ℕ) :
    residual γ (i + 1) = 2 * residual γ i - (correction γ i : ℝ) := by
  unfold residual correction
  push_cast
  rw [pow_succ]
  ring

theorem residual_telescope (γ : ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range k, residual γ (n + i)) =
      (∑ i ∈ Finset.range k, (correction γ (n + i) : ℝ)) - residual γ n + residual γ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [show n + (k + 1) = (n + k) + 1 by omega, residual_step]
    ring

theorem digit_budget (α β : ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range k, digitSum α β (n + i))  ≤ 
      2 * ((eventCount α β (n + k) : ℤ) - (eventCount α β n : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show n + (k + 1) = (n + k) + 1 by omega, eventCount_step]
    have hw := digitSum_bounds α β (n + k)
    split_ifs <;> push_cast <;> omega

theorem error_nonneg (α β : ℝ) (n k : ℕ) : 0  ≤  error α β n k :=
  Finset.sum_nonneg (fun i _ => add_nonneg (residual_bounds α (n + i)).1 (residual_bounds β (n + i)).1)

theorem error_lt_budget (α β : ℝ) (n k : ℕ) :
    error α β n k < 2 * ((eventCount α β (n + k) : ℝ) - (eventCount α β n : ℝ)) + 2 := by
  have h := digit_budget α β n k
  have hr : (∑ i ∈ Finset.range k, (digitSum α β (n + i) : ℝ))  ≤ 
      2 * ((eventCount α β (n + k) : ℝ) - (eventCount α β n : ℝ)) := by exact_mod_cast h
  have ha0 := residual_bounds α n
  have hb0 := residual_bounds β n
  have ha1 := residual_bounds α (n + k)
  have hb1 := residual_bounds β (n + k)
  unfold error
  rw [Finset.sum_add_distrib, residual_telescope, residual_telescope]
  simp only [digitSum, Int.cast_add, Finset.sum_add_distrib] at hr
  linarith

theorem error_le_length (α β : ℝ) (n k : ℕ) : error α β n k  ≤  2 * (k : ℝ) := by
  calc
    _  ≤  ∑ _i ∈ Finset.range k, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have ha := residual_bounds α (n + i)
      have hb := residual_bounds β (n + i)
      linarith
    _ = _ := by simp; ring

theorem column_suffix (γ : ℝ) (n k x : ℕ) (hx : x < 2 ^ k) :
    ∃ s : Finset ℕ, s  ⊆  Finset.range k ∧
      (2 : ℝ) ^ n * γ * x - (∑ i ∈ s, (term γ (n + i) : ℝ)) =
        ∑ i ∈ s, residual γ (n + i) := by
  obtain ⟨s, hs, he⟩ := CoefficientInterval.binary_sum_exists k x hx
  refine ⟨s, hs, ?_⟩
  have he' : (x : ℝ) = ∑ i ∈ s, (2 : ℝ) ^ i := by exact_mod_cast he
  rw [he', Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold residual
  rw [pow_add]
  ring

theorem subset_error_bound (α β : ℝ) (n k : ℕ) (s t : Finset ℕ)
    (hs : s  ⊆  Finset.range k) (ht : t  ⊆  Finset.range k) :
    0  ≤  (∑ i ∈ s, residual α (n + i)) + (∑ i ∈ t, residual β (n + i)) ∧
    (∑ i ∈ s, residual α (n + i)) + (∑ i ∈ t, residual β (n + i))  ≤  error α β n k := by
  constructor
  · exact add_nonneg (Finset.sum_nonneg (fun i _ => (residual_bounds α (n + i)).1))
      (Finset.sum_nonneg (fun i _ => (residual_bounds β (n + i)).1))
  · unfold error
    rw [Finset.sum_add_distrib]
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (residual_bounds α (n + i)).1))
      (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => (residual_bounds β (n + i)).1))

theorem suffix_legality (α β : ℝ) (n k : ℕ) (s t : Finset ℕ)
    (hs : s  ⊆  Finset.range k) (ht : t  ⊆  Finset.range k) :
    (∑ i ∈ s, term α (n + i)) + (∑ i ∈ t, term β (n + i)) ∈
      finiteSubsetSums (interleave α β 2) (Finset.Ico (2 * n) (2 * (n + k))) := by
  let a := s.image (fun i => 2 * (n + i))
  let b := t.image (fun i => 2 * (n + i) + 1)
  have hd : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
    omega
  apply (mem_finiteSubsetSums _ _ _).mpr
  refine ⟨a ∪ b, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hb := Finset.mem_range.mp (hs hi)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hb := Finset.mem_range.mp (ht hi)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · rw [Finset.sum_union hd]
    dsimp [a, b]
    rw [Finset.sum_image (fun i _ j _ he => by omega),
      Finset.sum_image (fun i _ j _ he => by omega)]
    simp only [interleave_even, interleave_odd]

theorem suffix_approximation (α β : ℝ) (n k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    ∃ z ∈ finiteSubsetSums (interleave α β 2) (Finset.Ico (2 * n) (2 * (n + k))),
      0  ≤  (2 : ℝ) ^ n * (α * x + β * y) - (z : ℝ) ∧
      (2 : ℝ) ^ n * (α * x + β * y) - (z : ℝ)  ≤  error α β n k := by
  obtain ⟨s, hs, he⟩ := column_suffix α n k x hx
  obtain ⟨t, ht, he'⟩ := column_suffix β n k y hy
  refine ⟨(∑ i ∈ s, term α (n + i)) + (∑ i ∈ t, term β (n + i)),
    suffix_legality α β n k s t hs ht, ?_⟩
  have h := subset_error_bound α β n k s t hs ht
  push_cast
  constructor <;> nlinarith

theorem prefix_suffix_add (α β : ℝ) (n k : ℕ) (x y : ℤ)
    (hx : x ∈ values α β n)
    (hy : y ∈ finiteSubsetSums (interleave α β 2) (Finset.Ico (2 * n) (2 * (n + k)))) :
    x + y ∈ values α β (n + k) := by
  obtain ⟨s, hs, he⟩ := (mem_finiteSubsetSums _ _ _).mp hx
  obtain ⟨t, ht, he'⟩ := (mem_finiteSubsetSums _ _ _).mp hy
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    have h1 := Finset.mem_range.mp (hs hi)
    have h2 := Finset.mem_Ico.mp (ht hi')
    omega
  apply (mem_finiteSubsetSums _ _ _).mpr
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have h := Finset.mem_range.mp (hs hi)
      exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (ht hi)).2
  · rw [Finset.sum_union hd, ← he, ← he']

end Dyadic354.DBDigits
end

section
namespace Dyadic354.EventDecay

open scoped Classical

theorem block_bound (z V : ℕ → ℝ) (K : ℕ → ℕ) (e : ℕ → Prop)
    (s : ℝ) (hs : 1 / 2  ≤  s) (hs1 : s  ≤  1)
    (hV : ∀ n, 0  ≤  V n) (hz : ∀ n, z n  ≤  V n)
    (hstep : ∀ n, z (n + 1)  ≤  V n)
    (hK : ∀ n, K (n + 1) = K n + if e n then 1 else 0)
    (hzero : ∀ n, ¬ e n → V (n + 1)  ≤  V n)
    (htwo : ∀ n, e n → V (n + 2)  ≤  s ^ 2 * V n)
    (m d : ℕ) : z (m + d)  ≤  2 * V m * s ^ (K (m + d) - K m) := by
  classical
  have hs0 : 0  ≤  s := by linarith
  have hmono : Monotone K := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hK]
    split_ifs <;> omega
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d
      simpa using (hz m).trans (show V m  ≤  2 * V m by linarith [hV m])
    by_cases he : e m
    · have hk1 : K (m + 1) = K m + 1 := by simpa [he] using hK m
      by_cases hd1 : d = 1
      · subst d
        rw [hk1]
        simp only [Nat.add_sub_cancel_left, pow_one]
        exact (hstep m).trans (by nlinarith [hV m])
      have hd2 : 2  ≤  d := by omega
      have hsmall : d - 2 < d := by omega
      have hrec := ih (d - 2) hsmall (m + 2)
      have hind : m + 2 + (d - 2) = m + d := by omega
      rw [hind] at hrec
      have h2 : K (m + 2)  ≤  K m + 2 := by
        have hh := hK (m + 1)
        change K (m + 2) = _ at hh
        split_ifs at hh <;> omega
      have hkn : K (m + 2)  ≤  K (m + d) := hmono (by omega)
      have hkm : K m  ≤  K (m + d) := hmono (by omega)
      have hpow : s ^ (2 + (K (m + d) - K (m + 2)))  ≤  s ^ (K (m + d) - K m) :=
        pow_le_pow_of_le_one hs0 hs1 (by omega)
      calc
        z (m + d)  ≤  2 * V (m + 2) * s ^ (K (m + d) - K (m + 2)) := hrec
        _  ≤  2 * (s ^ 2 * V m) * s ^ (K (m + d) - K (m + 2)) := by
          gcongr
          exact htwo m he
        _ = 2 * V m * s ^ (2 + (K (m + d) - K (m + 2))) := by rw [pow_add]; ring
        _  ≤  2 * V m * s ^ (K (m + d) - K m) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (hV m))
    · have hk1 : K (m + 1) = K m := by simpa [he] using hK m
      have hsmall : d - 1 < d := by omega
      have hrec := ih (d - 1) hsmall (m + 1)
      have hind : m + 1 + (d - 1) = m + d := by omega
      rw [hind, hk1] at hrec
      exact hrec.trans (by gcongr; exact hzero m he)

theorem power_le_exp (a : ℝ) (ha : 0  ≤  1 - a) (k : ℕ) :
    (1 - a) ^ k  ≤  Real.exp (-a * k) := by
  have h : 1 - a  ≤  Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have hp := pow_le_pow_left₀ ha h k
  simpa only [← Real.exp_nat_mul, mul_comm (k : ℝ) (-a)] using hp

end Dyadic354.EventDecay
end

section
namespace Dyadic354.FE

open FloorSequence FECounting FERecurrence

noncomputable def decayRate (β : ℝ) : ℝ := 1 / (64 * (term β 0 : ℝ))
noncomputable def constant (α β : ℝ) : ℝ := 2 * ((term α 0 : ℝ) + (term β 0 : ℝ) + 10)

theorem potential_zero (α β : ℝ) :
    potential α β 0 = (term α 0 : ℝ) + (term β 0 : ℝ) + 8 := by
  simp [potential, normalized, deficit_zero]
  ring

theorem normalized_power_bound (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : normalized α β n  ≤ 
      2 * potential α β 0 * (sigma β) ^ eventCount α β n := by
  have hs := sigma_bounds β (initial_second_ge_two α β hba0 hab0)
  have h := EventDecay.block_bound (normalized α β) (potential α β) (eventCount α β)
    (fun i => digitSum α β i ≠ 0) (sigma β) hs.1 hs.2.1
    (potential_nonneg α β hb0 hba0 hab0) (normalized_le_potential α β)
    (normalized_step_le_potential α β hb0 hba0 hab0)
    (fun i => by
      rw [eventCount_step]
      by_cases he : digitSum α β i = 0 <;> simp [he])
    (fun i he => potential_zero_step α β hb0 hba0 hab0 i (by simpa using he))
    (fun i he => potential_two_step α β hb0 hba0 hab0 i ((digitSum_event_iff α β i).mp he)) 0 n
  simpa [eventCount, Finset.sum_range_zero] using h

theorem rate_positive (β : ℝ) (hb0 : 0 < term β 0) : 0 < decayRate β := by
  have : (0 : ℝ) < term β 0 := by exact_mod_cast hb0
  unfold decayRate
  positivity

theorem constant_positive (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) : 0 < constant α β := by
  have hN : (0 : ℝ) < term β 0 := by exact_mod_cast hb0
  have hM : (term β 0 : ℝ) < term α 0 := by exact_mod_cast hba0
  unfold constant
  linarith

theorem deficit_exponential_bound (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : (deficit α β n : ℝ)  ≤  constant α β * (2 : ℝ) ^ n *
      Real.exp (-decayRate β * eventCount α β n) := by
  have h := normalized_power_bound α β hb0 hba0 hab0 n
  have hv := potential_nonneg α β hb0 hba0 hab0 0
  have hs := sigma_bounds β (initial_second_ge_two α β hba0 hab0)
  have he : (sigma β) ^ eventCount α β n  ≤  Real.exp (-decayRate β * eventCount α β n) := by
    exact EventDecay.power_le_exp (decayRate β) (by change 0  ≤  sigma β; linarith [hs.1]) _
  have hc : 2 * potential α β 0  ≤  constant α β := by
    rw [potential_zero]
    unfold constant
    linarith
  have hnorm : normalized α β n  ≤  constant α β * Real.exp (-decayRate β * eventCount α β n) :=
    h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans
      (mul_le_mul_of_nonneg_right hc (le_of_lt (Real.exp_pos _))))
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hout := (div_le_iff₀ hp).mp hnorm
  nlinarith

end Dyadic354.FE
end

section
namespace Dyadic354.ContiguousSeed

open scoped Classical

noncomputable def width (S : Finset ℤ) : ℕ :=
  S.sup fun x => S.sup fun y => if Finset.Icc x y  ⊆  S then (y - x).toNat else 0

theorem interval_width_le (S : Finset ℤ) (x y : ℤ) (hxy : x  ≤  y)
    (h : Finset.Icc x y  ⊆  S) : (y - x).toNat  ≤  width S := by
  have hx := h (Finset.mem_Icc.mpr ⟨le_rfl, hxy⟩)
  have hy := h (Finset.mem_Icc.mpr ⟨hxy, le_rfl⟩)
  unfold width
  apply Finset.le_sup_of_le hx
  apply Finset.le_sup_of_le hy
  simp [h]

theorem width_attained (S : Finset ℤ) (hne : S.Nonempty) :
    ∃ x y : ℤ, x  ≤  y ∧ Finset.Icc x y  ⊆  S ∧ y - x = (width S : ℤ) := by
  by_cases h0 : width S = 0
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, x, le_rfl, by simpa using hx, by simp [h0]⟩
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup S hne
    (fun x => S.sup fun y => if Finset.Icc x y  ⊆  S then (y - x).toNat else 0)
  obtain ⟨y, hy, he'⟩ := Finset.exists_mem_eq_sup S hne
    (fun y => if Finset.Icc x y  ⊆  S then (y - x).toNat else 0)
  change width S = _ at he
  rw [he'] at he
  split_ifs at he with hh
  · exact ⟨x, y, by omega, hh, by omega⟩
  · exact (h0 he).elim

theorem next_hole (S : Finset ℤ) (u x : ℤ) (hS : S  ⊆  Finset.Icc 0 u) (hx : x ∈ S) :
    ∃ y ∈ insert (u + 1) (Finset.Icc 0 u \ S),
      0 < y - x ∧ y - x  ≤  (width S : ℤ) + 1 := by
  let D := insert (u + 1) (Finset.Icc 0 u \ S)
  let T := D.filter (fun y => x  ≤  y)
  have hxb := Finset.mem_Icc.mp (hS hx)
  have hne : T.Nonempty := ⟨u + 1, by simp [T, D]; omega⟩
  let y := T.min' hne
  have hym := T.min'_mem hne
  obtain ⟨hyD, hxy⟩ := Finset.mem_filter.mp hym
  have hynot : y ∉ S := by
    intro hyS
    rcases Finset.mem_insert.mp hyD with hy | hy
    · have h := Finset.mem_Icc.mp (hS hyS); omega
    · exact (Finset.mem_sdiff.mp hy).2 hyS
  have hyu : y  ≤  u + 1 := T.min'_le (u + 1) (by simp [T, D]; omega)
  have hlt : x < y := lt_of_le_of_ne hxy (by intro hh; exact hynot (hh ▸ hx))
  have hi : Finset.Icc x (y - 1)  ⊆  S := by
    intro z hz
    have hz' := Finset.mem_Icc.mp hz
    by_contra hn
    have hzT : z ∈ T := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨?_, hn⟩), hz'.1⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hh := T.min'_le z hzT
    omega
  have hw := interval_width_le S x (y - 1) (by omega) hi
  exact ⟨y, hyD, by omega, by omega⟩

theorem represented_card_bound (S : Finset ℤ) (u : ℤ) (hS : S  ⊆  Finset.Icc 0 u) :
    S.card  ≤  ((Finset.Icc 0 u \ S).card + 1) * (width S + 1) := by
  let D := insert (u + 1) (Finset.Icc 0 u \ S)
  have hn (x : S) := next_hole S u x hS x.property
  choose y hy hp hw using hn
  let f (x : S) : ℤ × ℕ := (y x, (y x - x - 1).toNat)
  have hf (x : S) : f x ∈ D.product (Finset.range (width S + 1)) := by
    apply Finset.mem_product.mpr
    exact ⟨hy x, Finset.mem_range.mpr (by have h := hw x; have h' := hp x; dsimp [f]; omega)⟩
  have hi : Function.Injective f := by
    intro x z he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    have hx := hp x
    have hz := hp z
    apply Subtype.ext
    omega
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) f (by intro x _; exact hf x)
    (by intro x _ z _ he; exact hi he)
  simp only [Finset.card_univ, Fintype.card_coe] at hc
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range] at hc
  have hD : D.card  ≤  (Finset.Icc 0 u \ S).card + 1 := Finset.card_insert_le _ _
  exact hc.trans (Nat.mul_le_mul_right _ hD)

theorem width_count_bound (S : Finset ℤ) (u : ℤ) (hu : 0  ≤  u) (hS : S  ⊆  Finset.Icc 0 u) :
    u + 2  ≤  (((Finset.Icc 0 u \ S).card : ℤ) + 1) * ((width S : ℤ) + 2) := by
  have hc := represented_card_bound S u hS
  have he := Finset.card_sdiff_add_card_eq_card hS
  rw [Int.card_Icc] at he
  have hc' : (S.card : ℤ)  ≤  (((Finset.Icc 0 u \ S).card : ℤ) + 1) * ((width S : ℤ) + 1) := by
    exact_mod_cast hc
  have he' : ((Finset.Icc 0 u \ S).card : ℤ) + S.card = u + 1 := by omega
  nlinarith

end Dyadic354.ContiguousSeed
end

section
namespace Dyadic354.FER

open FloorSequence PrefixBounds FECounting FERecurrence FE

noncomputable def seedWidth (α β : ℝ) (n : ℕ) : ℕ := ContiguousSeed.width (values α β n)
noncomputable def seedConstant (α β : ℝ) : ℝ :=
  ((term α 0 : ℝ) + (term β 0 : ℝ)) / (2 * (constant α β + 1))

theorem term_lower (α : ℝ) (n : ℕ) : (2 : ℤ) ^ n * term α 0  ≤  term α n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (next_bounds α n).1
    rw [pow_succ]
    nlinarith

theorem total_lower (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (hn : 1  ≤  n) :
    ((term α 0 : ℝ) + (term β 0 : ℝ)) * (2 : ℝ) ^ n / 2  ≤  (total α β n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he := actual_prefix_encloses α β hb0 hba0 hab0 m
  have ht : 0  ≤  total α β m := (he.2.2 _ he.1).2
  have ha := term_lower α m
  have hb := term_lower β m
  have hsum : ((term α 0 + term β 0) * (2 : ℤ) ^ m)  ≤  total α β (m + 1) := by
    rw [total_step, period]
    nlinarith
  have hr : ((term α 0 : ℝ) + (term β 0 : ℝ)) * (2 : ℝ) ^ m  ≤  (total α β (m + 1) : ℝ) := by
    exact_mod_cast hsum
  rw [pow_succ]
  nlinarith

theorem exp_count_le_pow (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) : Real.exp (decayRate β * eventCount α β n)  ≤  (2 : ℝ) ^ n := by
  have hs := sigma_bounds β (initial_second_ge_two α β hba0 hab0)
  have hr := rate_positive β hb0
  have he : (1 : ℝ) / 2  ≤  Real.exp (-decayRate β) := by
    have hex := Real.add_one_le_exp (-decayRate β)
    have hsame : sigma β = 1 - decayRate β := rfl
    rw [hsame] at hs
    linarith
  have hprod : Real.exp (decayRate β) * Real.exp (-decayRate β) = 1 := by
    rw [← Real.exp_add]; simp
  have htwo : Real.exp (decayRate β)  ≤  2 := by
    nlinarith [Real.exp_pos (decayRate β)]
  have hcount : (eventCount α β n : ℝ)  ≤  n := by exact_mod_cast eventCount_le α β n
  calc
    Real.exp (decayRate β * eventCount α β n)  ≤  Real.exp (decayRate β * n) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hcount hr.le
    _ = Real.exp (decayRate β) ^ n := by rw [mul_comm, Real.exp_nat_mul]
    _  ≤  (2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le htwo n

theorem seed_constant_positive (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) : 0 < seedConstant α β := by
  have hN : (0 : ℝ) < term β 0 := by exact_mod_cast hb0
  have hM : (term β 0 : ℝ) < term α 0 := by exact_mod_cast hba0
  have hc := constant_positive α β hb0 hba0
  unfold seedConstant
  apply div_pos <;> linarith

theorem seed_exponential_bound (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (hn : 1  ≤  n) :
    seedConstant α β * Real.exp (decayRate β * eventCount α β n)  ≤  (seedWidth α β n : ℝ) + 2 := by
  let e := (Finset.Icc 0 (total α β n) \ values α β n).card
  let E := Real.exp (decayRate β * eventCount α β n)
  have hE : 0 < E := Real.exp_pos _
  have he := actual_prefix_encloses α β hb0 hba0 hab0 n
  have ht : 0  ≤  total α β n := (he.2.2 _ he.1).2
  have hS : values α β n  ⊆  Finset.Icc 0 (total α β n) := by
    intro x hx
    exact Finset.mem_Icc.mpr (he.2.2 x hx)
  have hr := ContiguousSeed.width_count_bound (values α β n) (total α β n) ht hS
  have hr' : (total α β n : ℝ) + 2  ≤  ((e : ℝ) + 1) * ((seedWidth α β n : ℝ) + 2) := by
    exact_mod_cast hr
  have hsubset : Finset.Icc 0 (total α β n) \ values α β n  ⊆  holes α β n := by
    intro x hx
    obtain ⟨hx, hxnot⟩ := Finset.mem_sdiff.mp hx
    have hx' := Finset.mem_Icc.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hx'.1,
      lt_of_le_of_lt hx'.2 (total_lt_period α β (lt_trans hb0 hba0) hb0 n)⟩, hxnot⟩
  have heq : (e : ℝ)  ≤  (deficit α β n : ℝ) := by
    rw [deficit_eq_holes α β hb0 hba0 hab0 n]
    exact_mod_cast Finset.card_le_card hsubset
  have hQ := deficit_exponential_bound α β hb0 hba0 hab0 n
  have hcancel : Real.exp (-decayRate β * eventCount α β n) * E = 1 := by
    dsimp [E]
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have hQ' : (deficit α β n : ℝ) * E  ≤  constant α β * (2 : ℝ) ^ n := by
    have h := mul_le_mul_of_nonneg_right hQ hE.le
    simpa only [mul_assoc, hcancel, mul_one] using h
  have hEP := exp_count_le_pow α β hb0 hba0 hab0 n
  change E  ≤  (2 : ℝ) ^ n at hEP
  have heE : ((e : ℝ) + 1) * E  ≤  (constant α β + 1) * (2 : ℝ) ^ n := by
    have h := mul_le_mul_of_nonneg_right heq hE.le
    nlinarith
  have hwidth : 0  ≤  (seedWidth α β n : ℝ) + 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hr' hE.le
  have hmul' := mul_le_mul_of_nonneg_right heE hwidth
  have htotal := total_lower α β hb0 hba0 hab0 n hn
  have htotal' := mul_le_mul_of_nonneg_right htotal hE.le
  have hscaled : (((term α 0 : ℝ) + (term β 0 : ℝ)) * E) * (2 : ℝ) ^ n  ≤ 
      (2 * (constant α β + 1) * ((seedWidth α β n : ℝ) + 2)) * (2 : ℝ) ^ n := by
    nlinarith
  have hc := constant_positive α β hb0 hba0
  have hfinal := (mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ n)).mp hscaled
  unfold seedConstant
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith : 0 < 2 * (constant α β + 1))).mpr
  nlinarith

theorem seed_interval_exists (α β : ℝ) (n : ℕ) :
    ∃ x y : ℤ, x  ≤  y ∧ Finset.Icc x y  ⊆  values α β n ∧ y - x = (seedWidth α β n : ℤ) :=
  ContiguousSeed.width_attained _ (PermanentMesh.prefix_nonempty _ _)

end Dyadic354.FER
end

section
namespace Dyadic354.DBCover

open FloorSequence FECounting

theorem real_normalization (α β : ℝ)
    (hba : term β 0 < term α 0) (hab : term α 0 < 2 * term β 0) :
    2  ≤  β ∧ 1 < α / β ∧ α / β < 2 := by
  have hN := FERecurrence.initial_second_ge_two α β hba hab
  have hb0 := Int.floor_le β
  have hb1 := Int.lt_floor_add_one β
  have ha0 := Int.floor_le α
  have ha1 := Int.lt_floor_add_one α
  have ht (γ : ℝ) : term γ 0 = ⌊γ⌋ := by simp [floorMultiples]
  rw [ht, ht] at hba hab
  rw [ht] at hN
  have hN' : (2 : ℝ)  ≤  (⌊β⌋ : ℝ) := by exact_mod_cast hN
  have hba' : (⌊β⌋ : ℝ) + 1  ≤  (⌊α⌋ : ℝ) := by exact_mod_cast hba
  have hab' : (⌊α⌋ : ℝ) + 1  ≤  2 * (⌊β⌋ : ℝ) := by exact_mod_cast hab
  have hβ : 0 < β := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · apply (lt_div_iff₀ hβ).mpr
    linarith
  · apply (div_lt_iff₀ hβ).mpr
    linarith

theorem coefficient_approximation (α β : ℝ) (hβ : β ≠ 0) (n k : ℕ) (x y : ℤ)
    (hx0 : 0  ≤  x) (hx : x < (2 : ℤ) ^ k) (hy0 : 0  ≤  y) (hy : y < (2 : ℤ) ^ k) :
    ∃ z ∈ finiteSubsetSums (interleave α β 2) (Finset.Ico (2 * n) (2 * (n + k))),
      (2 : ℝ) ^ n * β * (α / β * x + y) - DBDigits.error α β n k  ≤  (z : ℝ) ∧
      (z : ℝ)  ≤  (2 : ℝ) ^ n * β * (α / β * x + y) := by
  have hx' : x.toNat < 2 ^ k := by exact_mod_cast (show (x.toNat : ℤ) < (2 : ℤ) ^ k by simpa using hx)
  have hy' : y.toNat < 2 ^ k := by exact_mod_cast (show (y.toNat : ℤ) < (2 : ℤ) ^ k by simpa using hy)
  obtain ⟨z, hz, hlo, hhi⟩ := DBDigits.suffix_approximation α β n k x.toNat y.toNat hx' hy'
  have hxc : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx0
  have hyc : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy0
  rw [hxc, hyc] at hlo hhi
  have hid : (2 : ℝ) ^ n * β * (α / β * x + y) = (2 : ℝ) ^ n * (α * x + β * y) := by
    field_simp
  rw [hid]
  exact ⟨z, hz, by linarith, by linarith⟩

theorem propagated_interval (α β : ℝ)
    (hba : term β 0 < term α 0) (hab : term α 0 < 2 * term β 0)
    (n k : ℕ) (p q : ℤ) (hq : 2  ≤  q) (hK : 8 * q  ≤  (2 : ℤ) ^ k)
    (hc : IsCoprime p q) (happrox : |α / β - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2)
    (a b : ℤ) (hseed : Finset.Icc a b  ⊆  values α β n)
    (hwidth : 3 * ((2 : ℝ) ^ n * β) / q + DBDigits.error α β n k  ≤  (b - a : ℤ)) :
    ∃ c d : ℤ, c  ≤  d ∧ Finset.Icc c d  ⊆  values α β (n + k) ∧ term β (n + k) < d - c := by
  let θ := α / β
  let K : ℤ := 2 ^ k
  let scale := (2 : ℝ) ^ n * β
  let E := DBDigits.error α β n k
  have hnorm := real_normalization α β hba hab
  have hβ : 0 < β := by linarith [hnorm.1]
  have hp : (1 : ℝ)  ≤  2 ^ n := one_le_pow₀ (by norm_num)
  have hscale : 2  ≤  scale := by dsimp [scale]; nlinarith [hnorm.1]
  have hscale_pos : 0 < scale := by linarith
  let A : ℝ := scale * DBWindows.start θ q + b - E
  let B : ℝ := scale * DBWindows.finish θ q K + b - E
  let c : ℤ := ⌈A⌉
  let d : ℤ := ⌊B⌋
  have hspan := DBWindows.span_large θ q K hnorm.2.1 hnorm.2.2 hq hK
  have hc0 : A  ≤  (c : ℝ) := Int.le_ceil A
  have hc1 : (c : ℝ) < A + 1 := Int.ceil_lt_add_one A
  have hd0 : (d : ℝ)  ≤  B := Int.floor_le B
  have hd1 : B < (d : ℝ) + 1 := Int.lt_floor_add_one B
  have hgap : scale * (K : ℝ) < (d : ℝ) - c := by
    have hmul := mul_lt_mul_of_pos_left hspan hscale_pos
    dsimp [A, B] at hc1 hd1
    nlinarith
  have hKpos : (0 : ℝ) < K := by dsimp [K]; positivity
  have hcd : c  ≤  d := by
    have : (c : ℝ) < d := by nlinarith
    exact_mod_cast this.le
  refine ⟨c, d, hcd, ?_, ?_⟩
  · intro z hz
    obtain ⟨hcz, hzd⟩ := Finset.mem_Icc.mp hz
    have hczR : (c : ℝ)  ≤  z := by exact_mod_cast hcz
    have hzdR : (z : ℝ)  ≤  d := by exact_mod_cast hzd
    let t : ℝ := ((z : ℝ) - b + E) / scale
    have htlo : (DBWindows.start θ q : ℝ)  ≤  t := by
      apply (le_div_iff₀ hscale_pos).mpr
      dsimp [A] at hc0
      nlinarith
    have hthi : t  ≤  DBWindows.finish θ q K := by
      apply (div_le_iff₀ hscale_pos).mpr
      dsimp [B] at hd0
      nlinarith
    obtain ⟨x, y, hx0, hx, hy0, hy, hlo, hhi⟩ :=
      DBWindows.global_at_or_after θ p q K hnorm.2.1 hnorm.2.2 hq hK hc happrox t htlo hthi
    obtain ⟨v, hv, hvlo, hvhi⟩ := coefficient_approximation α β hβ.ne' n k x y hx0 hx hy0 hy
    change scale * (θ * x + y) - E  ≤  (v : ℝ) at hvlo
    change (v : ℝ)  ≤  scale * (θ * x + y) at hvhi
    have ht : t * scale = (z : ℝ) - b + E := div_mul_cancel₀ _ hscale_pos.ne'
    have hlo' := mul_le_mul_of_nonneg_right hlo hscale_pos.le
    have hhi' := mul_lt_mul_of_pos_right hhi hscale_pos
    have hw : 3 * scale / q + E  ≤  (b : ℝ) - a := by simpa only [Int.cast_sub] using hwidth
    have hident : (3 / (q : ℝ)) * scale = 3 * scale / q := by ring
    have ha : (a : ℝ)  ≤  (z : ℝ) - v := by nlinarith
    have hb : (z : ℝ) - v  ≤  (b : ℝ) := by nlinarith
    have habZ : a  ≤  z - v ∧ z - v  ≤  b := by exact_mod_cast (show (a : ℝ)  ≤  (z : ℝ) - v ∧ (z : ℝ) - v  ≤  (b : ℝ) from ⟨ha, hb⟩)
    have h := DBDigits.prefix_suffix_add α β n k (z - v) v (hseed (Finset.mem_Icc.mpr habZ)) hv
    simpa only [sub_add_cancel] using h
  · have hf := Int.floor_le ((2 : ℝ) ^ (n + k) * β)
    have hid : (2 : ℝ) ^ (n + k) * β = scale * (K : ℝ) := by
      dsimp [scale, K]
      push_cast
      rw [pow_add]
      ring
    rw [hid] at hf
    have hh : (term β (n + k) : ℝ) < (d : ℝ) - c := by
      change (⌊(2 : ℝ) ^ (n + k) * β⌋ : ℝ) < _
      rw [hid]
      exact hf.trans_lt hgap
    exact_mod_cast hh

end Dyadic354.DBCover
end

section
namespace Dyadic354.DB

open FloorSequence FECounting FERecurrence FER

theorem interval_complete (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (n : ℕ) (a b : ℤ) (hab : a  ≤  b) (hsub : Finset.Icc a b  ⊆  values α β n)
    (hwidth : term β n  ≤  b - a) : IndexedComplete (interleave α β 2) := by
  let W := Finset.Icc a b
  have hW : W.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have he : Mesh.Encloses W a b := by
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, ?_⟩
    intro z hz
    exact Finset.mem_Icc.mp hz
  have hm : Mesh.MeshOn W a b 1 := by
    refine ⟨he, ?_⟩
    intro z hz hz'
    exact ⟨z, Finset.mem_Icc.mpr ⟨hz, hz'⟩, le_rfl, by norm_num⟩
  have hsub' : W  ⊆  PermanentMesh.prefixSums (PairReindex.sortedTail α β n) (2 * n) := by
    change W  ⊆  PermanentMesh.prefixSums (fun j => interleave α β 2 (PairReindex.swapAfter n j)) (2 * n)
    rw [PairReindex.prefixSums_reindex]
    exact hsub
  have hfirst : PairReindex.sortedTail α β n (2 * n) = term β n := by
    simpa using PairReindex.sortedTail_even α β n 0
  have hs : PairReindex.sortedTail α β n (2 * n)  ≤  Mesh.span W hW := by
    rw [hfirst, Mesh.span_of_encloses W hW a b he]
    exact hwidth
  have h := UnitMesh.unit_mesh_complete (PairReindex.sortedTail α β n) (2 * n) W hW hsub'
    (Mesh.meshOn_gap_le W a b 1 hm) hs
    (PairReindex.sortedTail_positive α β n hb0 hba0 hab0)
    (PairReindex.sortedTail_doubling α β n hb0 hba0 hab0)
  exact (PairReindex.indexedComplete_reindex_iff (interleave α β 2) n).mp h

theorem incomplete_seed_lt_error (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hi : ¬ IndexedComplete (interleave α β 2))
    (n k : ℕ) (p q : ℤ) (hq : 2  ≤  q) (hK : 8 * q  ≤  (2 : ℤ) ^ k)
    (hc : IsCoprime p q) (happrox : |α / β - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2) :
    (seedWidth α β n : ℝ) < 3 * ((2 : ℝ) ^ n * β) / q + DBDigits.error α β n k := by
  by_contra hh
  have hh' := le_of_not_gt hh
  obtain ⟨a, b, _, hseed, hwidth⟩ := seed_interval_exists α β n
  have hw : 3 * ((2 : ℝ) ^ n * β) / q + DBDigits.error α β n k  ≤  (b - a : ℤ) := by
    rw [hwidth]
    exact_mod_cast hh'
  obtain ⟨c, d, hcd, hsub, hspan⟩ := DBCover.propagated_interval α β hba0 hab0 n k p q hq hK hc happrox a b hseed hw
  exact hi (interval_complete α β hb0 hba0 hab0 (n + k) c d hcd hsub hspan.le)

theorem incomplete_seed_budget (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hi : ¬ IndexedComplete (interleave α β 2))
    (n k : ℕ) (p q : ℤ) (hq : 2  ≤  q) (hK : 8 * q  ≤  (2 : ℤ) ^ k)
    (hc : IsCoprime p q) (happrox : |α / β - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2)
    (hscale : (2 : ℝ) ^ n * β  ≤  q) :
    seedWidth α β n  ≤  2 * (eventCount α β (n + k) - eventCount α β n) + 4 := by
  have hs := incomplete_seed_lt_error α β hb0 hba0 hab0 hi n k p q hq hK hc happrox
  have he := DBDigits.error_lt_budget α β n k
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hdelta : 3 * ((2 : ℝ) ^ n * β) / q  ≤  3 := by
    apply (div_le_iff₀ hqR).mpr
    linarith
  have hr : (seedWidth α β n : ℝ) < 2 * ((eventCount α β (n + k) : ℝ) - (eventCount α β n : ℝ)) + 5 := by
    linarith
  have hz : (seedWidth α β n : ℤ) < 2 * ((eventCount α β (n + k) : ℤ) - (eventCount α β n : ℤ)) + 5 := by exact_mod_cast hr
  have hmono := eventCount_mono α β (show n  ≤  n + k by omega)
  omega

theorem digit_propagation (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hi : ¬ IndexedComplete (interleave α β 2))
    (n k : ℕ) (hn : 1  ≤  n) (p q : ℤ) (hq : 2  ≤  q) (hK : 8 * q  ≤  (2 : ℤ) ^ k)
    (hc : IsCoprime p q) (happrox : |α / β - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2)
    (hscale : (2 : ℝ) ^ n * β  ≤  q) :
    (eventCount α β n : ℝ) + seedConstant α β / 2 * Real.exp (FE.decayRate β * eventCount α β n) - 3  ≤ 
      (eventCount α β (n + k) : ℝ) := by
  have h := incomplete_seed_budget α β hb0 hba0 hab0 hi n k p q hq hK hc happrox hscale
  have hmono := eventCount_mono α β (show n  ≤  n + k by omega)
  have hr : (seedWidth α β n : ℝ)  ≤ 
      2 * ((eventCount α β (n + k) : ℝ) - (eventCount α β n : ℝ)) + 4 := by
    exact_mod_cast (show (seedWidth α β n : ℤ)  ≤  2 * ((eventCount α β (n + k) : ℤ) - (eventCount α β n : ℤ)) + 4 by omega)
  have hf := seed_exponential_bound α β hb0 hba0 hab0 n hn
  linarith

end Dyadic354.DB
end

section
namespace Dyadic354.RationalWindows

open Set
open scoped Classical

def Good (θ : ℝ) (r : ℚ) : Prop := |θ - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2

theorem cast_mul_den (r : ℚ) : (r : ℝ) * r.den = (r.num : ℝ) := by
  rw [Rat.cast_def]
  exact div_mul_cancel₀ _ (by exact_mod_cast r.den_nz)

theorem good_distance_lt_one (θ : ℝ) (r : ℚ) (hr : Good θ r) : |θ - (r : ℝ)| < 1 := by
  have hd : (1 : ℝ)  ≤  r.den := by exact_mod_cast r.pos
  have hh : 1 / (r.den : ℝ) ^ 2  ≤  (1 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (r.den : ℝ) ^ 2)).mpr
    nlinarith
  exact hr.trans_le hh

theorem bounded_good_finite (θ : ℝ) (D : ℕ) : {r : ℚ | Good θ r ∧ r.den  ≤  D}.Finite := by
  let f : ℚ → ℤ × ℕ := fun r => (r.num, r.den)
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk_inj] at hab
    rw [← Rat.num_div_den a, ← Rat.num_div_den b, hab.1, hab.2]
  have hsub : f '' {r : ℚ | Good θ r ∧ r.den  ≤  D}  ⊆ 
      ⋃ (d : ℕ) (_ : d ∈ Set.Ioc 0 D),
        Set.Icc ⌈(θ - 1) * d⌉ ⌊(θ + 1) * d⌋ ×ˢ {d} := by
    rintro _ ⟨r, ⟨hr, hd⟩, rfl⟩
    have h := abs_lt.mp (good_distance_lt_one θ r hr)
    have hdpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have he := cast_mul_den r
    have hlo : (θ - 1) * r.den  ≤  (r.num : ℝ) := by nlinarith
    have hhi : (r.num : ℝ)  ≤  (θ + 1) * r.den := by nlinarith
    simp only [Set.mem_iUnion]
    exact ⟨r.den, ⟨r.pos, hd⟩, ⟨⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩, rfl⟩⟩
  refine (Set.Finite.subset ?_ hsub).of_finite_image hinj.injOn
  exact Set.Finite.biUnion (Set.finite_Ioc _ _) (fun d _ =>
    (Set.finite_Icc _ _).prod (Set.finite_singleton d))

theorem good_den_unbounded (θ : ℝ) (hθ : Irrational θ) (D : ℕ) :
    ∃ r : ℚ, Good θ r ∧ D < r.den := by
  have hi := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hθ
  by_contra hh
  push_neg at hh
  apply hi
  exact (bounded_good_finite θ D).subset (fun r hr => ⟨hr, by have h := hh r hr; omega⟩)

theorem crossing_exists (θ : ℝ) (hθ : Irrational θ) (b : ℕ) :
    ∃ d : ℕ, b  ≤  d ∧ ∃ r : ℚ, r.den = d ∧ Good θ r := by
  obtain ⟨r, hr, hb⟩ := good_den_unbounded θ hθ b
  exact ⟨r.den, by omega, r, rfl, hr⟩

noncomputable def crossingDen (θ : ℝ) (hθ : Irrational θ) (b : ℕ) : ℕ :=
  Nat.find (crossing_exists θ hθ b)

theorem crossing_spec (θ : ℝ) (hθ : Irrational θ) (b : ℕ) :
    b  ≤  crossingDen θ hθ b ∧ ∃ r : ℚ, r.den = crossingDen θ hθ b ∧ Good θ r :=
  Nat.find_spec (crossing_exists θ hθ b)

noncomputable def crossingRat (θ : ℝ) (hθ : Irrational θ) (b : ℕ) : ℚ :=
  Classical.choose (crossing_spec θ hθ b).2

theorem crossingRat_spec (θ : ℝ) (hθ : Irrational θ) (b : ℕ) :
    (crossingRat θ hθ b).den = crossingDen θ hθ b ∧ Good θ (crossingRat θ hθ b) :=
  Classical.choose_spec (crossing_spec θ hθ b).2

theorem crossing_minimal (θ : ℝ) (hθ : Irrational θ) (b : ℕ) (r : ℚ)
    (hr : Good θ r) (hb : b  ≤  r.den) : crossingDen θ hθ b  ≤  r.den :=
  Nat.find_min' (crossing_exists θ hθ b) ⟨hb, r, rfl, hr⟩

theorem before_crossing (θ : ℝ) (hθ : Irrational θ) (b : ℕ) (hb : 2  ≤  b) :
    ∃ r : ℚ, r.den < b ∧ Good θ r ∧
      |θ - (r : ℝ)|  ≤  1 / ((crossingDen θ hθ b : ℝ) * r.den) := by
  let D := crossingDen θ hθ b
  have hD : 2  ≤  D := hb.trans (crossing_spec θ hθ b).1
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (show 0 < D - 1 by omega)
  have hDE : (D - 1 : ℕ) + 1 = D := by omega
  have hDC : ((D - 1 : ℕ) : ℝ) + 1 = D := by exact_mod_cast hDE
  rw [hDC] at hr
  have hrpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hDr : (r.den : ℝ) < D := by exact_mod_cast (show r.den < D by omega)
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hgood : Good θ r := by
    apply hr.trans_lt
    apply (div_lt_div_iff₀ (mul_pos hDR hrpos) (pow_pos hrpos 2)).mpr
    nlinarith
  have hsmall : r.den < b := by
    by_contra hh
    have hc := crossing_minimal θ hθ b r hgood (by omega)
    change D  ≤  r.den at hc
    omega
  exact ⟨r, hsmall, hgood, hr⟩

end Dyadic354.RationalWindows
end

section
namespace Dyadic354.CubicGrowth

open Filter

theorem no_eventual_quartic (K : ℕ → ℕ) (hmono : Monotone K)
    (hupper : ∀ n, K n  ≤  n) (hunbounded : ∀ k, ∃ n, k  ≤  K n) :
    ¬ ∃ N, ∀ n, N  ≤  n → (K n) ^ 4  ≤  K (n ^ 3) := by
  rintro ⟨N, hN⟩
  obtain ⟨i, hi⟩ := hunbounded 2
  let n := max N (max 2 i)
  have hnN : N  ≤  n := le_max_left _ _
  have hn2 : 2  ≤  n := (le_max_left _ _).trans (le_max_right _ _)
  have hni : i  ≤  n := (le_max_right _ _).trans (le_max_right _ _)
  have hKn : 2  ≤  K n := hi.trans (hmono hni)
  have hiter : ∀ r : ℕ, (K n) ^ (4 ^ r)  ≤  K (n ^ (3 ^ r)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hsmall : n  ≤  n ^ (3 ^ r) := le_self_pow₀ (by omega) (by positivity)
      have hstep := hN (n ^ (3 ^ r)) (hnN.trans hsmall)
      calc
        (K n) ^ (4 ^ (r + 1)) = ((K n) ^ (4 ^ r)) ^ 4 := by rw [pow_succ, pow_mul]
        _  ≤  (K (n ^ (3 ^ r))) ^ 4 := Nat.pow_le_pow_left ih 4
        _  ≤  K ((n ^ (3 ^ r)) ^ 3) := hstep
        _ = K (n ^ (3 ^ (r + 1))) := by rw [pow_succ (3 : ℕ) r, pow_mul]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbound (r : ℕ) : (4 / 3 : ℝ) ^ r  ≤  Real.log (n : ℝ) / Real.log 2 := by
    have hnat : (2 : ℕ) ^ (4 ^ r)  ≤  n ^ (3 ^ r) :=
      (Nat.pow_le_pow_left hKn (4 ^ r)).trans ((hiter r).trans (hupper _))
    have hreal : (2 : ℝ) ^ (4 ^ r)  ≤  (n : ℝ) ^ (3 ^ r) := by exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    apply (le_div_iff₀ hlog2).mpr
    rw [div_pow]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ r)).mpr
    nlinarith
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (Real.log (n : ℝ) / Real.log 2)
    (by norm_num : (1 : ℝ) < 4 / 3)
  exact (not_lt_of_ge (hbound r)) hr

theorem exponential_eventually_dominates (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ 4  ≤  x + c * Real.exp (a * x) - 3 := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 4 ha).bound (show 0 < c / 2 by positivity)
  filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0  ≤  x ^ 4),
    abs_of_pos (Real.exp_pos _)] at hx
  have he : 0 < Real.exp (a * x) := Real.exp_pos _
  nlinarith

theorem no_eventual_cubic_advance (K f : ℕ → ℕ) (hmono : Monotone K)
    (hupper : ∀ n, K n  ≤  n) (hunbounded : ∀ k, ∃ n, k  ≤  K n)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hinc : ∀ᶠ n in atTop, (K n : ℝ) + c * Real.exp (a * K n) - 3  ≤  (K (f n) : ℝ)) :
    ∀ N, ∃ n, N  ≤  n ∧ n ^ 3 < f n := by
  have htK : Tendsto K atTop atTop := hmono.tendsto_atTop_atTop hunbounded
  have htR : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp htK
  have hdom := htR.eventually (exponential_eventually_dominates a c ha hc)
  intro N
  by_contra hh
  push_neg at hh
  have hsmall : ∀ᶠ n in atTop, f n  ≤  n ^ 3 :=
    (eventually_ge_atTop N).mono (fun n hn => hh n hn)
  have hquart : ∀ᶠ n in atTop, (K n) ^ 4  ≤  K (n ^ 3) := by
    filter_upwards [hinc, hdom, hsmall] with n hn hd hs
    have hm : (K (f n) : ℝ)  ≤  K (n ^ 3) := by exact_mod_cast hmono hs
    have h : (K n : ℝ) ^ 4  ≤  (K (n ^ 3) : ℝ) := hd.trans (hn.trans hm)
    exact_mod_cast h
  exact no_eventual_quartic K hmono hupper hunbounded (eventually_atTop.mp hquart)

end Dyadic354.CubicGrowth
end

section
namespace Dyadic354.DBScale

open FloorSequence FECounting FERecurrence FER RationalWindows

noncomputable def matching (β : ℝ) (q : ℕ) : ℕ := ⌊Real.logb 2 ((q : ℝ) / β)⌋₊
def blockLength (q : ℕ) : ℕ := Nat.clog 2 (8 * q)
noncomputable def scaleConstant (β : ℝ) : ℕ := Nat.clog 2 ⌈16 * β⌉₊
noncomputable def threshold (β : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ n * β⌉₊

theorem block_sufficient (q : ℕ) : 8 * (q : ℤ)  ≤  (2 : ℤ) ^ blockLength q := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (8 * q)

theorem matching_bounds (β : ℝ) (hβ : 0 < β) (q : ℕ) (hq : β  ≤  q) :
    (2 : ℝ) ^ matching β q * β  ≤  q ∧ (q : ℝ) < (2 : ℝ) ^ (matching β q + 1) * β := by
  have hr : 1  ≤  (q : ℝ) / β := (le_div_iff₀ hβ).mpr (by simpa using hq)
  have hpos : 0 < (q : ℝ) / β := by linarith
  have hl : 0  ≤  Real.logb 2 ((q : ℝ) / β) := Real.logb_nonneg (by norm_num) hr
  have hlow := Nat.floor_le hl
  have hhigh := Nat.lt_floor_add_one (Real.logb 2 ((q : ℝ) / β))
  change (matching β q : ℝ)  ≤  _ at hlow
  change Real.logb 2 ((q : ℝ) / β) < (matching β q : ℝ) + 1 at hhigh
  have hlo := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos).mp hlow
  have hhi := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos).mp hhigh
  rw [Real.rpow_natCast] at hlo
  have hp : (2 : ℝ) ^ ((matching β q : ℝ) + 1) = (2 : ℝ) ^ (matching β q + 1) := by
    rw [← Real.rpow_natCast]
    norm_cast
  rw [hp] at hhi
  exact ⟨(le_div_iff₀ hβ).mp hlo, (div_lt_iff₀ hβ).mp hhi⟩

theorem block_matching_bound (β : ℝ) (hβ : 0 < β) (q : ℕ) (hq : β  ≤  q) :
    blockLength q  ≤  matching β q + scaleConstant β := by
  have hb := (matching_bounds β hβ q hq).2
  have hc : 16 * β  ≤  (2 : ℝ) ^ scaleConstant β := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) ⌈16 * β⌉₊
    have h' : (⌈16 * β⌉₊ : ℝ)  ≤  (2 : ℝ) ^ scaleConstant β := by exact_mod_cast h
    exact (Nat.le_ceil _).trans h'
  have hp : 0 < (2 : ℝ) ^ matching β q := by positivity
  have hbound : 8 * (q : ℝ)  ≤  (2 : ℝ) ^ (matching β q + scaleConstant β) := by
    rw [pow_add]
    rw [pow_succ] at hb
    nlinarith
  exact Nat.clog_le_of_le_pow (by exact_mod_cast hbound)

theorem threshold_bounds (β : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n * β  ≤  (threshold β n : ℝ) ∧ threshold β n  ≤  2 ^ n * ⌈β⌉₊ := by
  refine ⟨Nat.le_ceil _, ?_⟩
  apply Nat.ceil_le.mpr
  have hβ := Nat.le_ceil β
  have h := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ)  ≤  2 ^ n)
  exact_mod_cast h

theorem threshold_ge_two (β : ℝ) (hβ : 2  ≤  β) (n : ℕ) : 2  ≤  threshold β n := by
  have hp : (1 : ℝ)  ≤  2 ^ n := one_le_pow₀ (by norm_num)
  have h := (threshold_bounds β n).1
  have hh : (2 : ℝ)  ≤  threshold β n := by nlinarith
  exact_mod_cast hh

noncomputable def advance (α β : ℝ) (hirr : Irrational (α / β)) (n : ℕ) : ℕ :=
  n + blockLength (crossingDen (α / β) hirr (threshold β n))

theorem advance_increment (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hi : ¬ IndexedComplete (interleave α β 2)) (hirr : Irrational (α / β))
    (n : ℕ) (hn : 1  ≤  n) :
    (eventCount α β n : ℝ) + seedConstant α β / 2 * Real.exp (FE.decayRate β * eventCount α β n) - 3  ≤ 
      (eventCount α β (advance α β hirr n) : ℝ) := by
  let q := crossingDen (α / β) hirr (threshold β n)
  let r := crossingRat (α / β) hirr (threshold β n)
  have hr := crossingRat_spec (α / β) hirr (threshold β n)
  change r.den = q ∧ Good (α / β) r at hr
  have hq := crossing_spec (α / β) hirr (threshold β n)
  have h2 := threshold_ge_two β (DBCover.real_normalization α β hba0 hab0).1 n
  have hq2 : 2  ≤  q := h2.trans hq.1
  have hscale : (2 : ℝ) ^ n * β  ≤  (q : ℝ) :=
    (threshold_bounds β n).1.trans (by exact_mod_cast hq.1)
  have hc := r.isCoprime_num_den
  rw [hr.1] at hc
  have hratio : (r.num : ℝ) / (q : ℝ) = (r : ℝ) := by rw [← hr.1, Rat.cast_def]
  exact DB.digit_propagation α β hb0 hba0 hab0 hi n (blockLength q) hn r.num q
    (by exact_mod_cast hq2) (block_sufficient q) hc (by
      simp only [Int.cast_natCast, hratio]
      simpa only [Good, hr.1] using hr.2) hscale

theorem matching_exp_bound (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hi : ¬ IndexedComplete (interleave α β 2)) (r : ℚ) (hr : Good (α / β) r)
    (hq : β  ≤  (r.den : ℝ)) (hn : 1  ≤  matching β r.den) :
    seedConstant α β * Real.exp (FE.decayRate β * eventCount α β (matching β r.den))  ≤ 
      2 * (matching β r.den : ℝ) + 2 * (scaleConstant β : ℝ) + 5 := by
  have hnorm := DBCover.real_normalization α β hba0 hab0
  have hβ : 0 < β := by linarith [hnorm.1]
  have hq2 : 2  ≤  r.den := by exact_mod_cast hnorm.1.trans hq
  have hratio : (r.num : ℝ) / (r.den : ℝ) = (r : ℝ) := by rw [Rat.cast_def]
  have hs := DB.incomplete_seed_lt_error α β hb0 hba0 hab0 hi (matching β r.den) (blockLength r.den)
    r.num r.den (by exact_mod_cast hq2) (block_sufficient r.den) r.isCoprime_num_den (by
      simp only [Int.cast_natCast, hratio]
      exact hr)
  simp only [Int.cast_natCast] at hs
  have hscale := (matching_bounds β hβ r.den hq).1
  have hqpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hfrac : 3 * ((2 : ℝ) ^ matching β r.den * β) / r.den  ≤  3 := by
    apply (div_le_iff₀ hqpos).mpr
    linarith
  have he := DBDigits.error_le_length α β (matching β r.den) (blockLength r.den)
  have hk := block_matching_bound β hβ r.den hq
  have hkR : (blockLength r.den : ℝ)  ≤  (matching β r.den : ℝ) + scaleConstant β := by exact_mod_cast hk
  have hf := seed_exponential_bound α β hb0 hba0 hab0 (matching β r.den) hn
  nlinarith

theorem arbitrarily_large_advance (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hi : ¬ IndexedComplete (interleave α β 2)) (hirr : Irrational (α / β)) :
    ∀ N, ∃ n, N  ≤  n ∧ n ^ 3 < advance α β hirr n := by
  apply CubicGrowth.no_eventual_cubic_advance (eventCount α β) (advance α β hirr)
    (eventCount_mono α β) (eventCount_le α β) (eventCount_unbounded α β hirr)
    (FE.decayRate β) (seedConstant α β / 2) (FE.rate_positive β hb0)
    (by have h := seed_constant_positive α β hb0 hba0; positivity)
  exact (Filter.eventually_ge_atTop 1).mono (fun n hn => advance_increment α β hb0 hba0 hab0 hi hirr n hn)

theorem large_advance_matching (α β : ℝ)
    (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hirr : Irrational (α / β)) (n : ℕ)
    (hn : scaleConstant β + 4  ≤  n) (hlarge : n ^ 3 < advance α β hirr n) :
    n ^ 2  ≤  matching β (crossingDen (α / β) hirr (threshold β n)) - 1 := by
  let q := crossingDen (α / β) hirr (threshold β n)
  have hnorm := DBCover.real_normalization α β hba0 hab0
  have hβ : 0 < β := by linarith [hnorm.1]
  have hp : (1 : ℝ)  ≤  2 ^ n := one_le_pow₀ (by norm_num)
  have hscale := (threshold_bounds β n).1
  have hq := (crossing_spec (α / β) hirr (threshold β n)).1
  have hqR : (threshold β n : ℝ)  ≤  q := by exact_mod_cast hq
  have hβq : β  ≤  (q : ℝ) := by nlinarith
  have hk := block_matching_bound β hβ q hβq
  change n ^ 3 < n + blockLength q at hlarge
  have hpoly : n ^ 2 + n + scaleConstant β + 1  ≤  n ^ 3 := by
    have hprod : 0  ≤  (n - 2 : ℕ) * (n - 2) * n := Nat.zero_le _
    have hn2 : 2  ≤  n := by omega
    have he : (n - 2 : ℕ) + 2 = n := by omega
    nlinarith
  change n ^ 2  ≤  matching β q - 1
  omega

end Dyadic354.DBScale
end

section
namespace Dyadic354.BGSparseCompact

open Set Filter
open scoped Topology

noncomputable def atoms : Set ℝ := insert 0 (Set.range (fun n : ℕ => (1 / 2 : ℝ) ^ n))

noncomputable def sums : ℕ → Set ℝ
  | 0 => {0}
  | k + 1 => (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (sums k ×ˢ atoms)

theorem atoms_compact : IsCompact atoms := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)  ≤  1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).isCompact_insert_range

theorem atom_rational (x : ℝ) (hx : x ∈ atoms) : ∃ r : ℚ, (r : ℝ) = x := by
  rcases hx with rfl | ⟨n, rfl⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(1 / 2 : ℚ) ^ n, by push_cast; rfl⟩

theorem sums_compact (k : ℕ) : IsCompact (sums k) := by
  induction k with
  | zero => exact isCompact_singleton
  | succ k ih => exact (ih.prod atoms_compact).image (continuous_fst.add continuous_snd)

theorem sum_rational (k : ℕ) (x : ℝ) (hx : x ∈ sums k) : ∃ r : ℚ, (r : ℝ) = x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := hx
    exact ⟨0, by simpa using this.symm⟩
  | succ k ih =>
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
    obtain ⟨r, hr⟩ := ih a ha
    obtain ⟨s, hs⟩ := atom_rational b hb
    exact ⟨r + s, by simp [hr, hs]⟩

theorem zero_mem_sums (k : ℕ) : (0 : ℝ) ∈ sums k := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨(0, 0), ⟨ih, Set.mem_insert _ _⟩, by simp⟩

theorem sums_mono : Monotone sums := by
  apply monotone_nat_of_le_succ
  intro k x hx
  exact ⟨(x, 0), ⟨hx, Set.mem_insert _ _⟩, by simp⟩

theorem finset_sum_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) (k : ℕ)
    (hf : ∀ i ∈ s, f i ∈ atoms) (hk : s.card  ≤  k) : (∑ i ∈ s, f i) ∈ sums k := by
  classical
  suffices h : (∑ i ∈ s, f i) ∈ sums s.card from sums_mono hk h
  clear hk
  induction s using Finset.induction_on with
  | empty => simp [sums]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    exact ⟨(∑ j ∈ s, f j, f i),
      ⟨ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), hf i (Finset.mem_insert_self _ _)⟩, by simp [add_comm]⟩

noncomputable def ratios (k : ℕ) : Set ℝ :=
  (fun xy : ℝ × ℝ => xy.1 / xy.2) ''
    ((sums k ×ˢ sums k) ∩ {xy : ℝ × ℝ | (1 / 2 : ℝ)  ≤  xy.2})

theorem ratios_compact (k : ℕ) : IsCompact (ratios k) := by
  have hc := (sums_compact k).prod (sums_compact k)
  have hd : IsClosed {xy : ℝ × ℝ | (1 / 2 : ℝ)  ≤  xy.2} :=
    isClosed_le continuous_const continuous_snd
  apply (hc.inter_right hd).image_of_continuousOn
  apply continuousOn_fst.div continuousOn_snd
  intro xy hxy
  have h := hxy.2
  change (1 / 2 : ℝ)  ≤  xy.2 at h
  linarith

theorem ratio_rational (k : ℕ) (x : ℝ) (hx : x ∈ ratios k) : ∃ r : ℚ, (r : ℝ) = x := by
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, _⟩, rfl⟩ := hx
  obtain ⟨r, hr⟩ := sum_rational k a ha
  obtain ⟨s, hs⟩ := sum_rational k b hb
  exact ⟨r / s, by simp [hr, hs]⟩

theorem irrational_not_mem_ratios (θ : ℝ) (hθ : Irrational θ) (k : ℕ) : θ ∉ ratios k := by
  intro h
  obtain ⟨r, hr⟩ := ratio_rational k θ h
  exact hθ.ne_rat r hr.symm

theorem irrational_separation (θ : ℝ) (hθ : Irrational θ) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ ratios k, ε  ≤  |θ - x| := by
  have hopen := (ratios_compact k).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen θ (irrational_not_mem_ratios θ hθ k)
  refine ⟨ε, hε, ?_⟩
  intro x hx
  by_contra hn
  have hd : dist x θ < ε := by simpa [Real.dist_eq, abs_sub_comm] using lt_of_not_ge hn
  exact hball (Metric.mem_ball.mpr hd) hx

theorem eventually_not_bounded (θ : ℝ) (hθ : Irrational θ) (k : ℕ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 θ)) : ∀ᶠ j in atTop, r j ∉ ratios k := by
  exact hr ((ratios_compact k).isClosed.isOpen_compl.mem_nhds (irrational_not_mem_ratios θ hθ k))

end Dyadic354.BGSparseCompact
end

section
namespace Dyadic354.BGBinaryRatio

open BGSparseCompact

theorem normalize_power (h m j : ℕ) (hmj : m  ≤  j) (hj : j < h) :
    (2 : ℝ) ^ (h - 1 - j) = (2 : ℝ) ^ (h - 1 - m) * (1 / 2 : ℝ) ^ (j - m) := by
  have he : (h - 1 - j) + (j - m) = h - 1 - m := by omega
  rw [one_div_pow, ← he, pow_add]
  field_simp

theorem ratio_mem (S : Finset ℕ) (hS : S.Nonempty) (h k : ℕ)
    (hbound : ∀ j ∈ S, j < h) (hcard : S.card  ≤  k)
    (a b : ℕ → ℝ) (ha : ∀ j ∈ S, a j = 0 ∨ a j = 1)
    (hb : ∀ j ∈ S, b j = 0 ∨ b j = 1)
    (hab : ∀ j ∈ S, a j = 1 ∨ b j = 1)
    (r : ℝ) (hr1 : 1 < r) (hr2 : r < 2)
    (he : (∑ j ∈ S, (2 : ℝ) ^ (h - 1 - j) * a j) =
      r * (∑ j ∈ S, (2 : ℝ) ^ (h - 1 - j) * b j)) : r ∈ ratios k := by
  classical
  let m := S.min' hS
  let A := ∑ j ∈ S, (1 / 2 : ℝ) ^ (j - m) * a j
  let B := ∑ j ∈ S, (1 / 2 : ℝ) ^ (j - m) * b j
  have ha0 (j : ℕ) (hj : j ∈ S) : 0  ≤  a j := by rcases ha j hj with h | h <;> simp [h]
  have hb0 (j : ℕ) (hj : j ∈ S) : 0  ≤  b j := by rcases hb j hj with h | h <;> simp [h]
  have hAmem : A ∈ sums k := by
    apply finset_sum_mem S _ k _ hcard
    intro j hj
    rcases ha j hj with hz | ho
    · simp [hz, atoms]
    · simp only [ho, mul_one]
      exact Set.mem_insert_of_mem _ ⟨j - m, rfl⟩
  have hBmem : B ∈ sums k := by
    apply finset_sum_mem S _ k _ hcard
    intro j hj
    rcases hb j hj with hz | ho
    · simp [hz, atoms]
    · simp only [ho, mul_one]
      exact Set.mem_insert_of_mem _ ⟨j - m, rfl⟩
  have hAp : (∑ j ∈ S, (2 : ℝ) ^ (h - 1 - j) * a j) = (2 : ℝ) ^ (h - 1 - m) * A := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [normalize_power h m j (S.min'_le j hj) (hbound j hj)]
    ring
  have hBp : (∑ j ∈ S, (2 : ℝ) ^ (h - 1 - j) * b j) = (2 : ℝ) ^ (h - 1 - m) * B := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [normalize_power h m j (S.min'_le j hj) (hbound j hj)]
    ring
  have hp : (0 : ℝ) < 2 ^ (h - 1 - m) := by positivity
  have hAB : A = r * B := by rw [hAp, hBp] at he; nlinarith
  have hma : a m  ≤  A := by
    have h := Finset.single_le_sum (f := fun j => (1 / 2 : ℝ) ^ (j - m) * a j)
      (fun j hj => mul_nonneg (by positivity) (ha0 j hj)) (S.min'_mem hS)
    simpa [A, m] using h
  have hmb : b m  ≤  B := by
    have h := Finset.single_le_sum (f := fun j => (1 / 2 : ℝ) ^ (j - m) * b j)
      (fun j hj => mul_nonneg (by positivity) (hb0 j hj)) (S.min'_mem hS)
    simpa [B, m] using h
  have hden : (1 / 2 : ℝ)  ≤  B := by
    rcases hab m (S.min'_mem hS) with hm | hm
    · rw [hm] at hma
      nlinarith
    · rw [hm] at hmb
      linarith
  refine ⟨(A, B), ⟨⟨hAmem, hBmem⟩, hden⟩, ?_⟩
  dsimp
  exact (div_eq_iff (by linarith : B ≠ 0)).mpr hAB

end Dyadic354.BGBinaryRatio
end

section
namespace Dyadic354.BGExactLayers

open FloorSequence FECounting FERecurrence
open scoped Classical

noncomputable def delta (α β : ℝ) (p q : ℤ) (i : ℕ) : ℤ := q * term α i - p * term β i

theorem delta_error_bound (α β : ℝ) (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (T i : ℕ) (hi : i  ≤  T) (he : (2 : ℝ) ^ T * |(q : ℝ) * α - (p : ℝ) * β| < 1) :
    |delta α β p q i| < p + q + 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : (2 : ℝ) ^ i  ≤  (2 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) hi
  have he' : (2 : ℝ) ^ i * |(q : ℝ) * α - (p : ℝ) * β| < 1 :=
    (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans_lt he
  have ha := DBDigits.residual_bounds α i
  have hb := DBDigits.residual_bounds β i
  have hid : (delta α β p q i : ℝ) = (2 : ℝ) ^ i * ((q : ℝ) * α - (p : ℝ) * β) -
      (q : ℝ) * DBDigits.residual α i + (p : ℝ) * DBDigits.residual β i := by
    unfold delta DBDigits.residual
    push_cast
    ring
  have heabs : |(2 : ℝ) ^ i * ((q : ℝ) * α - (p : ℝ) * β)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i)]
    exact he'
  have hbds := abs_lt.mp heabs
  have hout : |(delta α β p q i : ℝ)| < (p : ℝ) + q + 1 := by
    rw [hid, abs_lt]
    constructor <;> nlinarith
  exact_mod_cast hout

theorem quiet_scaling (α β : ℝ) (p q : ℤ) (i h : ℕ)
    (hz : ∀ j, j < h → digitSum α β (i + j) = 0) :
    delta α β p q (i + h) = (2 : ℤ) ^ h * delta α β p q i := by
  have hzero (j : ℕ) (hj : j + 1 < h + 1) :
      bit α (i + j) = false ∧ bit β (i + j) = false := by
    have hw := hz j (by omega)
    have ha := correction_bounds α (i + j)
    have hb := correction_bounds β (i + j)
    have hza : correction α (i + j) = 0 := by dsimp [digitSum] at hw; omega
    have hzb : correction β (i + j) = 0 := by dsimp [digitSum] at hw; omega
    simp [bit, hza, hzb]
  have ha := ExactBlock.exact_block α i (h + 1) (fun j hj => (hzero j hj).1) h (by omega)
  have hb := ExactBlock.exact_block β i (h + 1) (fun j hj => (hzero j hj).2) h (by omega)
  unfold delta
  rw [ha, hb]
  ring

theorem exact_of_quiet (α β : ℝ) (p q : ℤ) (i h : ℕ)
    (hz : ∀ j, j < h → digitSum α β (i + j) = 0)
    (hb : |delta α β p q (i + h)| < (2 : ℤ) ^ h) : delta α β p q i = 0 := by
  rw [quiet_scaling α β p q i h hz, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ h)] at hb
  have hd : |delta α β p q i| < 1 := by nlinarith [show (0 : ℤ) < 2 ^ h by positivity]
  have hh := abs_lt.mp hd
  omega

theorem nonexact_sees_event (α β : ℝ) (p q : ℤ) (T h i : ℕ)
    (hi : i + h  ≤  T) (hb : ∀ j, j  ≤  T → |delta α β p q j| < (2 : ℤ) ^ h)
    (hne : delta α β p q i ≠ 0) :
    ∃ j, i  ≤  j ∧ j < i + h ∧ digitSum α β j ≠ 0 := by
  by_contra hh
  push_neg at hh
  apply hne
  exact exact_of_quiet α β p q i h (fun j hj => hh (i + j) (by omega) (by omega)) (hb (i + h) hi)

theorem window_count_bound (D : ℕ → ℤ) (events : Finset ℕ) (T h : ℕ)
    (hwindow : ∀ i, i + h  ≤  T → D i ≠ 0 → ∃ j ∈ events, i  ≤  j ∧ j < i + h) :
    ((Finset.range (T + 1)).filter (fun i => D i ≠ 0)).card  ≤  h * events.card + h := by
  let S := (Finset.range (T + 1 - h)).filter (fun i => D i ≠ 0)
  have hchoose (i : S) : ∃ j ∈ events, i.val  ≤  j ∧ j < i.val + h := by
    have hi := Finset.mem_filter.mp i.property
    exact hwindow i (by have hh := Finset.mem_range.mp hi.1; omega) hi.2
  choose j hj hlo hhi using hchoose
  let f (i : S) : ℕ × ℕ := (j i, j i - i.val)
  have hm (i : S) : f i ∈ events.product (Finset.range h) := by
    refine Finset.mem_product.mpr ⟨hj i, Finset.mem_range.mpr ?_⟩
    have hi := hhi i
    have hi' := hlo i
    dsimp [f]
    omega
  have hinj : Function.Injective f := by
    intro i k he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    have hi := hlo i
    have hk := hlo k
    apply Subtype.ext
    omega
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) f (by intro i _; exact hm i)
    (by intro i _ k _ he; exact hinj he)
  simp only [Finset.card_univ, Fintype.card_coe, Finset.product_eq_sprod, Finset.card_product, Finset.card_range] at hc
  have hsub : (Finset.range (T + 1)).filter (fun i => D i ≠ 0)  ⊆ 
      S ∪ Finset.Ico (T + 1 - h) (T + 1) := by
    intro i hi
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
    by_cases hh : i < T + 1 - h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hi⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico] at hcard
  have ht : T + 1 - (T + 1 - h)  ≤  h := by omega
  nlinarith

theorem nonexact_count (α β : ℝ) (p q : ℤ) (T h : ℕ)
    (hb : ∀ j, j  ≤  T → |delta α β p q j| < (2 : ℤ) ^ h) :
    ((Finset.range (T + 1)).filter (fun i => delta α β p q i ≠ 0)).card  ≤ 
      h * eventCount α β T + h := by
  let events := (Finset.range T).filter (fun j => ExactBlock.IsEvent α β (j + 1))
  have hc : events.card = eventCount α β T := (eventCount_card α β T).symm
  rw [← hc]
  apply window_count_bound
  intro i hi hn
  obtain ⟨j, hij, hj, he⟩ := nonexact_sees_event α β p q T h i hi hb hn
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (digitSum_event_iff α β j).mp he⟩, hij, hj⟩

end Dyadic354.BGExactLayers
end

section
namespace Dyadic354.BGReturns

open FloorSequence FECounting FERecurrence BGExactLayers
open scoped Classical

noncomputable def word (γ : ℝ) (n h : ℕ) : ℤ := term γ (n + h) - (2 : ℤ) ^ h * term γ n
noncomputable def support (α β : ℝ) (n h : ℕ) : Finset ℕ :=
  (Finset.range h).filter (fun j => digitSum α β (n + j) ≠ 0)

theorem word_step (γ : ℝ) (n h : ℕ) :
    word γ n (h + 1) = 2 * word γ n h + correction γ (n + h) := by
  unfold word correction
  rw [pow_succ]
  simp only [Nat.add_assoc]
  ring

theorem word_polynomial (γ : ℝ) (n h : ℕ) :
    word γ n h = ∑ j ∈ Finset.range h, (2 : ℤ) ^ (h - 1 - j) * correction γ (n + j) := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    rw [word_step, ih, Finset.sum_range_succ]
    have he : (h + 1 - 1 - h) = 0 := by omega
    rw [he, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show h + 1 - 1 - j = (h - 1 - j) + 1 by omega, pow_succ]
    ring

theorem support_card (α β : ℝ) (n h : ℕ) :
    (support α β n h).card = eventCount α β (n + h) - eventCount α β n := by
  have hcount : eventCount α β (n + h) = eventCount α β n + (support α β n h).card := by
    induction h with
    | zero => simp [support]
    | succ h ih =>
      rw [show n + (h + 1) = (n + h) + 1 by omega, eventCount_step, ih]
      simp only [support, Finset.range_add_one, Finset.filter_insert]
      by_cases hz : digitSum α β (n + h) = 0
      · simp [hz]
      · simp [hz, Finset.mem_filter, Nat.add_assoc]
  omega

theorem support_polynomials (α β : ℝ) (n h : ℕ) :
    word α n h = ∑ j ∈ support α β n h, (2 : ℤ) ^ (h - 1 - j) * correction α (n + j) ∧
    word β n h = ∑ j ∈ support α β n h, (2 : ℤ) ^ (h - 1 - j) * correction β (n + j) := by
  have hsub : support α β n h  ⊆  Finset.range h := Finset.filter_subset _ _
  have hz (j : ℕ) (hj : j ∈ Finset.range h) (hn : j ∉ support α β n h) :
      correction α (n + j) = 0 ∧ correction β (n + j) = 0 := by
    have hw : digitSum α β (n + j) = 0 := by simpa [support, hj] using hn
    have ha := correction_bounds α (n + j)
    have hb := correction_bounds β (n + j)
    unfold digitSum at hw
    omega
  constructor
  · rw [word_polynomial]
    exact (Finset.sum_subset hsub (fun j hj hn => by rw [(hz j hj hn).1, mul_zero])).symm
  · rw [word_polynomial]
    exact (Finset.sum_subset hsub (fun j hj hn => by rw [(hz j hj hn).2, mul_zero])).symm

theorem exact_word_relation (α β : ℝ) (p q : ℤ) (n h : ℕ)
    (hn : delta α β p q n = 0) (hh : delta α β p q (n + h) = 0) :
    q * word α n h = p * word β n h := by
  unfold delta at hn hh
  unfold word
  linear_combination hh - (2 : ℤ) ^ h * hn

theorem return_ratio_mem (α β : ℝ) (p q : ℤ) (hq : 0 < q) (n h k : ℕ)
    (hn : delta α β p q n = 0) (hh : delta α β p q (n + h) = 0)
    (he : (support α β n h).Nonempty)
    (hk : eventCount α β (n + h) - eventCount α β n  ≤  k)
    (hr1 : (1 : ℝ) < (p : ℝ) / q) (hr2 : (p : ℝ) / q < 2) :
    (p : ℝ) / q ∈ BGSparseCompact.ratios k := by
  have ha (j : ℕ) (_hj : j ∈ support α β n h) :
      (correction α (n + j) : ℝ) = 0 ∨ (correction α (n + j) : ℝ) = 1 := by
    have hb := correction_bounds α (n + j)
    have hh : correction α (n + j) = 0 ∨ correction α (n + j) = 1 := by omega
    exact_mod_cast hh
  have hb (j : ℕ) (_hj : j ∈ support α β n h) :
      (correction β (n + j) : ℝ) = 0 ∨ (correction β (n + j) : ℝ) = 1 := by
    have hb := correction_bounds β (n + j)
    have hh : correction β (n + j) = 0 ∨ correction β (n + j) = 1 := by omega
    exact_mod_cast hh
  have hab (j : ℕ) (hj : j ∈ support α β n h) :
      (correction α (n + j) : ℝ) = 1 ∨ (correction β (n + j) : ℝ) = 1 := by
    have hw := (Finset.mem_filter.mp hj).2
    have ha := correction_bounds α (n + j)
    have hb := correction_bounds β (n + j)
    have hh : correction α (n + j) = 1 ∨ correction β (n + j) = 1 := by unfold digitSum at hw; omega
    exact_mod_cast hh
  apply BGBinaryRatio.ratio_mem (support α β n h) he h k
    (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    (by rwa [support_card]) (fun j => (correction α (n + j) : ℝ)) (fun j => (correction β (n + j) : ℝ))
    ha hb hab ((p : ℝ) / q) hr1 hr2
  have hw := exact_word_relation α β p q n h hn hh
  rw [(support_polynomials α β n h).1, (support_polynomials α β n h).2] at hw
  have hwR : (q : ℝ) * (∑ j ∈ support α β n h, (2 : ℝ) ^ (h - 1 - j) * (correction α (n + j) : ℝ)) =
      (p : ℝ) * (∑ j ∈ support α β n h, (2 : ℝ) ^ (h - 1 - j) * (correction β (n + j) : ℝ)) := by exact_mod_cast hw
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  apply (mul_right_cancel₀ hqR)
  field_simp
  nlinarith

theorem return_cost_unbounded (α β : ℝ) (hirr : Irrational (α / β)) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : ℤ, 0 < q →
      (1 : ℝ) < (p : ℝ) / q → (p : ℝ) / q < 2 →
      |α / β - (p : ℝ) / q| < ε →
      ∀ n h : ℕ, delta α β p q n = 0 → delta α β p q (n + h) = 0 →
        (support α β n h).Nonempty → k < eventCount α β (n + h) - eventCount α β n := by
  obtain ⟨ε, hε, hsep⟩ := BGSparseCompact.irrational_separation (α / β) hirr k
  refine ⟨ε, hε, ?_⟩
  intro p q hq hr1 hr2 hnear n h hn hh he
  by_contra hbad
  have hmem := return_ratio_mem α β p q hq n h k hn hh he (by omega) hr1 hr2
  have hfar := hsep _ hmem
  linarith

end Dyadic354.BGReturns
end

section
namespace Dyadic354.BGWindowBounds

open FloorSequence FERecurrence FER DBScale RationalWindows BGExactLayers

noncomputable def heightConstant (β : ℝ) : ℕ := Nat.clog 2 (3 * ⌈β⌉₊)
def height (r : ℚ) : ℕ := Nat.clog 2 (r.num.natAbs + r.den + 1)

theorem height_bound (β : ℝ) (n : ℕ) (r : ℚ) (hr1 : (1 : ℝ) < r) (hr2 : (r : ℝ) < 2)
    (hq : r.den < threshold β n) : height r  ≤  n + heightConstant β := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have he := cast_mul_den r
  have hn0 : 0 < r.num := by
    have : (0 : ℝ) < r.num := by nlinarith
    exact_mod_cast this
  have hn2 : r.num < 2 * (r.den : ℤ) := by
    have : (r.num : ℝ) < 2 * (r.den : ℝ) := by nlinarith
    exact_mod_cast this
  have habs : (r.num.natAbs : ℤ) = r.num := by omega
  have hsize : r.num.natAbs + r.den + 1  ≤  3 * r.den := by omega
  have hb := (threshold_bounds β n).2
  have hc := Nat.le_pow_clog (by decide : 1 < 2) (3 * ⌈β⌉₊)
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have hh := Nat.mul_le_mul_left (2 ^ n) hc
  change 2 ^ n * (3 * ⌈β⌉₊)  ≤  2 ^ n * 2 ^ heightConstant β at hh
  nlinarith

theorem precision_to_delta (α β : ℝ) (hβ : 0 < β) (D : ℕ) (hD : 0 < D)
    (r : ℚ) (hr1 : (1 : ℝ) < r) (hr2 : (r : ℝ) < 2)
    (happrox : |α / β - (r : ℝ)|  ≤  1 / ((D : ℝ) * r.den))
    (m : ℕ) (hm : 1  ≤  m) (hscale : (2 : ℝ) ^ m * β  ≤  D) :
    ∀ i, i  ≤  m - 1 → |delta α β r.num r.den i| < (2 : ℤ) ^ height r := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hp : 0 < r.num := by
    have he := cast_mul_den r
    have hh : (0 : ℝ) < r.num := by nlinarith
    exact_mod_cast hh
  have herr : |(r.den : ℝ) * α - (r.num : ℝ) * β|  ≤  β / D := by
    have hid : (r.den : ℝ) * α - (r.num : ℝ) * β = β * r.den * (α / β - (r : ℝ)) := by
      have he := cast_mul_den r
      field_simp
      nlinarith
    rw [hid, abs_mul, abs_of_pos (mul_pos hβ hq)]
    have hh := mul_le_mul_of_nonneg_left happrox (mul_pos hβ hq).le
    convert hh using 1
    field_simp
  have hprec : (2 : ℝ) ^ (m - 1) * |(r.den : ℝ) * α - (r.num : ℝ) * β| < 1 := by
    have hh := mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ)  ≤  2 ^ (m - 1))
    have he : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [he] at hscale
    have hhalf : (2 : ℝ) ^ (m - 1) * (β / D)  ≤  1 / 2 := by
      apply (mul_le_mul_iff_of_pos_right hDR).mp
      field_simp
      nlinarith
    linarith
  have hheight : r.num + (r.den : ℤ) + 1  ≤  (2 : ℤ) ^ height r := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (r.num.natAbs + r.den + 1)
    have hz : (r.num.natAbs : ℤ) = r.num := by omega
    rw [← hz]
    exact_mod_cast h
  intro i hi
  exact (delta_error_bound α β r.num r.den hp (by exact_mod_cast r.pos) (m - 1) i hi hprec).trans_le hheight

theorem crossing_close (α β : ℝ) (hβ : 2  ≤  β) (hirr : Irrational (α / β)) (n : ℕ) :
    ∃ r : ℚ, r.den < threshold β n ∧
      |α / β - (r : ℝ)|  ≤  1 / ((crossingDen (α / β) hirr (threshold β n) : ℝ) * r.den) ∧
      |α / β - (r : ℝ)|  ≤  1 / ((2 : ℝ) ^ n * β) := by
  obtain ⟨r, hr, _, he⟩ := before_crossing (α / β) hirr (threshold β n) (threshold_ge_two β hβ n)
  let D := crossingDen (α / β) hirr (threshold β n)
  have hD : (2 : ℝ) ^ n * β  ≤  D :=
    (threshold_bounds β n).1.trans (by exact_mod_cast (crossing_spec (α / β) hirr (threshold β n)).1)
  have hs : 0 < (2 : ℝ) ^ n * β := by
    have : 0 < β := by linarith
    positivity
  have hq : (1 : ℝ)  ≤  r.den := by exact_mod_cast r.pos
  have hh : (2 : ℝ) ^ n * β  ≤  (D : ℝ) * r.den := by nlinarith
  exact ⟨r, hr, he, he.trans (one_div_le_one_div_of_le hs hh)⟩

end Dyadic354.BGWindowBounds
end

section
namespace Dyadic354.BGWindows

open FloorSequence FERecurrence FER DBScale RationalWindows BGExactLayers BGWindowBounds

theorem inverse_scale_small (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n, N  ≤  n → 1 / ((2 : ℝ) ^ n * β) < δ := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / (β * δ)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, ?_⟩
  intro n hn
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  2) hn
  have hm := (div_lt_iff₀ (mul_pos hβ hδ)).mp hN
  have hmp := mul_le_mul_of_nonneg_right hp (mul_pos hβ hδ).le
  apply (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ n * β)).mpr
  nlinarith

theorem arbitrarily_large_windows (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hi : ¬ IndexedComplete (interleave α β 2)) (hirr : Irrational (α / β))
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ T : ℕ, ∃ r : ℚ, N  ≤  T ∧ (height r) ^ 2  ≤  4 * T ∧
      (1 : ℝ) < r ∧ (r : ℝ) < 2 ∧ |α / β - (r : ℝ)| < ε ∧
      (∀ i, i  ≤  T → |delta α β r.num r.den i| < (2 : ℤ) ^ height r) ∧
      seedConstant α β * Real.exp (FE.decayRate β * eventCount α β T)  ≤ 
        2 * (T : ℝ) + 2 * (scaleConstant β : ℝ) + 7 := by
  have hnorm := DBCover.real_normalization α β hba0 hab0
  have hβ : 0 < β := by linarith [hnorm.1]
  let δ := min ε (min (α / β - 1) (2 - α / β))
  have hδ : 0 < δ := lt_min hε (lt_min (by linarith [hnorm.2.1]) (by linarith [hnorm.2.2]))
  obtain ⟨n0, hn0⟩ := inverse_scale_small β δ hβ hδ
  obtain ⟨n, hn, hlarge⟩ := arbitrarily_large_advance α β hb0 hba0 hab0 hi hirr
    (max N (max n0 (max (heightConstant β) (scaleConstant β + 4))))
  have hnN : N  ≤  n := (le_max_left _ _).trans hn
  have hnn0 : n0  ≤  n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnh : heightConstant β  ≤  n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hns : scaleConstant β + 4  ≤  n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let D := crossingDen (α / β) hirr (threshold β n)
  let m := matching β D
  let T := m - 1
  have hnT : n ^ 2  ≤  T := large_advance_matching α β hba0 hab0 hirr n hns hlarge
  have hm : 1  ≤  m := by
    have hnsq : 1  ≤  n ^ 2 := by nlinarith
    dsimp [T] at hnT
    omega
  have hTplus : T + 1 = m := by dsimp [T]; omega
  obtain ⟨r, hrden, hrprec, hrnear⟩ := crossing_close α β hnorm.1 hirr n
  have hnear := hrnear.trans_lt (hn0 n hnn0)
  have heps : |α / β - (r : ℝ)| < ε := hnear.trans_le (min_le_left _ _)
  have hleft : |α / β - (r : ℝ)| < α / β - 1 :=
    hnear.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hright : |α / β - (r : ℝ)| < 2 - α / β :=
    hnear.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr1 : (1 : ℝ) < r := by have h := (abs_lt.mp hleft).2; linarith
  have hr2 : (r : ℝ) < 2 := by have h := (abs_lt.mp hright).1; linarith
  have hheight := height_bound β n r hr1 hr2 hrden
  have hheight' : (height r) ^ 2  ≤  4 * T := by nlinarith
  have hD := (crossing_spec (α / β) hirr (threshold β n)).1
  have hD2 := (threshold_ge_two β hnorm.1 n).trans hD
  have hDR : (threshold β n : ℝ)  ≤  D := by exact_mod_cast hD
  have hp : (1 : ℝ)  ≤  2 ^ n := one_le_pow₀ (by norm_num)
  have hscale0 := (threshold_bounds β n).1
  have hβD : β  ≤  (D : ℝ) := by nlinarith
  have hscale := (matching_bounds β hβ D hβD).1
  have hdelta := precision_to_delta α β hβ D (by omega) r hr1 hr2 hrprec m hm hscale
  have hcross := crossingRat_spec (α / β) hirr (threshold β n)
  let s := crossingRat (α / β) hirr (threshold β n)
  change s.den = D ∧ Good (α / β) s at hcross
  have hsexp := matching_exp_bound α β hb0 hba0 hab0 hi s hcross.2 (by simpa [hcross.1] using hβD)
    (by simpa [hcross.1] using hm)
  rw [hcross.1] at hsexp
  change seedConstant α β * Real.exp (FE.decayRate β * eventCount α β m)  ≤ 
    2 * (m : ℝ) + 2 * (scaleConstant β : ℝ) + 5 at hsexp
  have hK : (eventCount α β T : ℝ)  ≤  eventCount α β m := by
    exact_mod_cast eventCount_mono α β (show T  ≤  m by omega)
  have ha := FE.rate_positive β hb0
  have hc := seed_constant_positive α β hb0 hba0
  have he := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hK ha.le)) hc.le
  have hfinal := he.trans hsexp
  have hmR : (m : ℝ) = (T : ℝ) + 1 := by exact_mod_cast hTplus.symm
  refine ⟨T, r, by nlinarith, hheight', hr1, hr2, heps, hdelta, ?_⟩
  rw [hmR] at hfinal
  linarith

end Dyadic354.BGWindows
end

section
namespace Dyadic354.BGGeometric

open scoped Classical

theorem exact_in_interval (D : ℕ → ℤ) (T E a b : ℕ) (hab : a  ≤  b) (hbT : b  ≤  T)
    (hE : ((Finset.range (T + 1)).filter (fun i => D i ≠ 0)).card  ≤  E)
    (hlength : E  ≤  b - a) : ∃ z, a  ≤  z ∧ z  ≤  b ∧ D z = 0 := by
  by_contra hh
  push_neg at hh
  have hsub : Finset.Icc a b  ⊆  (Finset.range (T + 1)).filter (fun i => D i ≠ 0) := by
    intro i hi
    obtain ⟨hai, hib⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh i hai hib⟩
  have hc := (Finset.card_le_card hsub).trans hE
  rw [Nat.card_Icc] at hc
  omega

theorem cost_bound (D : ℕ → ℤ) (K : ℕ → ℕ) (hmono : Monotone K)
    (T E x R r k : ℕ) (hR : 1  ≤  R) (hx : 0 < x) (hEx : E  ≤  x)
    (hE : ((Finset.range (T + 1)).filter (fun i => D i ≠ 0)).card  ≤  E)
    (hT : 2 * (2 * R + 1) ^ r * x  ≤  T)
    (hcost : ∀ a b, x  ≤  a → b  ≤  T → D a = 0 → D b = 0 → R * a < b → K a + k  ≤  K b) :
    r * k  ≤  K T := by
  let B := 2 * R + 1
  have hB : 1  ≤  B := by dsimp [B]; omega
  have hpoint (i : ℕ) : ∃ z : ℕ, i  ≤  r → B ^ i * x  ≤  z ∧ z  ≤  2 * B ^ i * x ∧ D z = 0 := by
    by_cases hi : i  ≤  r
    · have hpow : B ^ i  ≤  B ^ r := Nat.pow_le_pow_right hB hi
      have htop : 2 * B ^ i * x  ≤  T := by change 2 * B ^ r * x  ≤  T at hT; nlinarith
      have hpow1 : 1  ≤  B ^ i := one_le_pow₀ hB
      have heq : 2 * B ^ i * x = B ^ i * x + B ^ i * x := by ring
      have he : E  ≤  2 * B ^ i * x - B ^ i * x := by rw [heq, Nat.add_sub_cancel_left]; nlinarith
      obtain ⟨z, hz⟩ := exact_in_interval D T E (B ^ i * x) (2 * B ^ i * x) (by nlinarith) htop hE he
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hh => (hi hh).elim⟩
  choose z hz using hpoint
  have hbounds (i : ℕ) (hi : i  ≤  r) : x  ≤  z i ∧ z i  ≤  T ∧ D (z i) = 0 := by
    have hh := hz i hi
    have hp := one_le_pow₀ (n := i) hB
    have hpow := Nat.pow_le_pow_right hB hi
    change 2 * B ^ r * x  ≤  T at hT
    exact ⟨by nlinarith, by nlinarith, hh.2.2⟩
  have hstep (i : ℕ) (hi : i + 1  ≤  r) : K (z i) + k  ≤  K (z (i + 1)) := by
    have hlo := hz i (by omega)
    have hhi := hz (i + 1) hi
    have hb0 := hbounds i (by omega)
    have hb1 := hbounds (i + 1) hi
    apply hcost _ _ hb0.1 hb1.2.1 hb0.2.2 hb1.2.2
    have hp : 0 < B ^ i * x := by positivity
    rw [pow_succ] at hhi
    have hnext : (2 * R + 1) * (B ^ i * x)  ≤  z (i + 1) := by
      convert hhi.1 using 1
      dsimp only [B]
      ring
    have hprev := Nat.mul_le_mul_left R hlo.2.1
    nlinarith
  have hiter : ∀ i, i  ≤  r → K (z 0) + i * k  ≤  K (z i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := hstep i hi
      have hh' := ih (by omega)
      nlinarith
  have h := hiter r le_rfl
  have hm := hmono (hbounds r le_rfl).2.1
  omega

end Dyadic354.BGGeometric
end

section
namespace Dyadic354.BG

open Filter FloorSequence FECounting FERecurrence FER BGExactLayers BGReturns BGWindowBounds

theorem support_nonempty_of_event (α β : ℝ) (a b t : ℕ)
    (hat : a < t) (htb : t  ≤  b) (he : ExactBlock.IsEvent α β t) :
    (support α β a (b - a)).Nonempty := by
  classical
  refine ⟨t - 1 - a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  apply (digitSum_event_iff α β (a + (t - 1 - a))).mpr
  convert he using 1
  omega

theorem bounded_event_windows_complete (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hirr : Irrational (α / β)) (R : ℕ) (hR : 1  ≤  R)
    (hwindows : ∃ N : ℕ, ∀ n, N  ≤  n → ∃ t, n < t ∧ t  ≤  R * n ∧ ExactBlock.IsEvent α β t) :
    IndexedComplete (interleave α β 2) := by
  classical
  by_contra hi
  obtain ⟨N, hN⟩ := hwindows
  obtain ⟨L, hL, hlog⟩ := BGCapacity.logarithmic_bound (FE.decayRate β) (seedConstant α β)
    (2 * (DBScale.scaleConstant β : ℝ) + 7) (FE.rate_positive β hb0)
    (seed_constant_positive α β hb0 hba0) (by positivity)
  obtain ⟨k, hk, hcap⟩ := BGCapacity.eventual_capacity L hL (2 * R + 1) N (by omega)
  obtain ⟨Ncap, hNcap⟩ := eventually_atTop.mp hcap
  obtain ⟨ε, hε, hreturn⟩ := return_cost_unbounded α β hirr k
  obtain ⟨T, r, hT, hheight, hr1, hr2, hnear, hdelta, hexp⟩ :=
    BGWindows.arbitrarily_large_windows α β hb0 hba0 hab0 hi hirr ε hε
      (max Ncap (max 1 ⌈Real.exp 1⌉₊))
  have hTcap : Ncap  ≤  T := (le_max_left _ _).trans hT
  have hT1 : 1  ≤  T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTexp : ⌈Real.exp 1⌉₊  ≤  T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hexpT : Real.exp 1  ≤  (T : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hTexp)
  have hlogT : 1  ≤  Real.log (T : ℝ) := by
    have hh := Real.log_le_log (Real.exp_pos 1) hexpT
    rwa [Real.log_exp] at hh
  have hKT : (eventCount α β T : ℝ)  ≤  L * Real.log (T : ℝ) :=
    hlog T (eventCount α β T) (by exact_mod_cast hT1) hlogT (by linarith)
  let H := height r
  let E := H * (eventCount α β T + 1)
  let x := max (N + 1) (E + 1)
  have hx : 0 < x := by dsimp [x]; omega
  have hEx : E  ≤  x := by dsimp [x]; omega
  have hcount : ((Finset.range (T + 1)).filter (fun i => delta α β r.num r.den i ≠ 0)).card  ≤  E := by
    have hh := nonexact_count α β r.num r.den T H hdelta
    dsimp [E]
    nlinarith
  have hcapacity : 2 * (2 * R + 1) ^ (eventCount α β T / k + 1) * x  ≤  T :=
    hNcap T hTcap H (eventCount α β T) hheight hKT
  have hratio : (r.num : ℝ) / ((r.den : ℤ) : ℝ) = (r : ℝ) := by
    simp only [Int.cast_natCast, Rat.cast_def]
  have hcost (a b : ℕ) (hxa : x  ≤  a) (hbT : b  ≤  T)
      (hda : delta α β r.num r.den a = 0) (hdb : delta α β r.num r.den b = 0)
      (hab : R * a < b) : eventCount α β a + k  ≤  eventCount α β b := by
    have hNa : N  ≤  a := by dsimp [x] at hxa; omega
    have hab' : a  ≤  b := by nlinarith
    obtain ⟨t, hat, ht, he⟩ := hN a hNa
    have hs := support_nonempty_of_event α β a b t hat (by omega) he
    have hh := hreturn r.num r.den (by exact_mod_cast r.pos)
      (by rwa [hratio]) (by rwa [hratio]) (by rwa [hratio]) a (b - a) hda
      (by rwa [Nat.add_sub_of_le hab']) hs
    rw [Nat.add_sub_of_le hab'] at hh
    omega
  have htotal := BGGeometric.cost_bound (delta α β r.num r.den) (eventCount α β)
    (eventCount_mono α β) T E x R (eventCount α β T / k + 1) k hR hx hEx hcount hcapacity hcost
  have hrem := Nat.mod_lt (eventCount α β T) hk
  have hdiv := Nat.mod_add_div (eventCount α β T) k
  nlinarith

theorem normalized_complete (α β : ℝ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hirr : Irrational (α / β)) : IndexedComplete (interleave α β 2) := by
  by_contra hi
  obtain ⟨N, hN⟩ := EventInfinitude.incomplete_nextEvent_factor_four α β hirr hb0 hba0 hab0 hi
  apply hi
  apply bounded_event_windows_complete α β hb0 hba0 hab0 hirr 4 (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn
  exact ⟨EventInfinitude.nextEvent α β hirr n, (EventInfinitude.nextEvent_spec α β hirr n).1,
    hN n hn, (EventInfinitude.nextEvent_spec α β hirr n).2⟩

end Dyadic354.BG
end

section
namespace Dyadic354.Normalization

open FloorSequence

theorem term_shift (γ : ℝ) (u n : ℕ) :
    term ((2 : ℝ) ^ u * γ) n = term γ (n + u) := by
  simp [term, floorMultiples, pow_add, mul_assoc]

theorem shifted_irrational (α β : ℝ) (h : Irrational (α / β)) (u v : ℕ) :
    Irrational (((2 : ℝ) ^ u * α) / ((2 : ℝ) ^ v * β)) := by
  have hh := (h.natCast_mul (show (2 : ℕ) ^ u ≠ 0 by positivity)).div_natCast
    (show (2 : ℕ) ^ v ≠ 0 by positivity)
  push_cast at hh
  convert hh using 1
  ring

theorem balance_larger (α β : ℝ) (hβ : 0 < β) (hba : β  ≤  α)
    (hirr : Irrational (α / β)) :
    ∃ n : ℕ, (2 : ℝ) ^ n * β < α ∧ α < 2 * ((2 : ℝ) ^ n * β) := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((le_div_iff₀ hβ).mpr (by simpa using hba))
    (by norm_num : (1 : ℝ) < 2)
  have hne : α / β ≠ (2 : ℝ) ^ n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hirr.ne_nat (2 ^ n)
  have hlo := (lt_div_iff₀ hβ).mp (lt_of_le_of_ne hn hne.symm)
  have hhi := (div_lt_iff₀ hβ).mp hn'
  rw [pow_succ] at hhi
  exact ⟨n, hlo, by nlinarith⟩

theorem balance (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β)) :
    ∃ u v : ℕ, (2 : ℝ) ^ v * β < (2 : ℝ) ^ u * α ∧
      (2 : ℝ) ^ u * α < 2 * ((2 : ℝ) ^ v * β) := by
  by_cases hba : β  ≤  α
  · obtain ⟨n, hn, hn'⟩ := balance_larger α β hβ hba hirr
    exact ⟨0, n, by simpa using hn, by simpa using hn'⟩
  · have hi : Irrational (β / α) := by simpa only [inv_div] using hirr.inv
    obtain ⟨n, hn, hn'⟩ := balance_larger β α hα (by linarith) hi
    refine ⟨n + 1, 0, ?_, ?_⟩ <;> simp only [pow_zero, one_mul, pow_succ] <;> nlinarith

theorem common_shift (α β : ℝ) (hβ : 0 < β) (hba : β < α) (hab : α < 2 * β) (B : ℤ) :
    ∃ T : ℕ, B < term ((2 : ℝ) ^ T * β) 0 ∧ 0 < term ((2 : ℝ) ^ T * β) 0 ∧
      term ((2 : ℝ) ^ T * β) 0 < term ((2 : ℝ) ^ T * α) 0 ∧
      term ((2 : ℝ) ^ T * α) 0 < 2 * term ((2 : ℝ) ^ T * β) 0 := by
  let δ := min β (min (α - β) (2 * β - α))
  have hδ : 0 < δ := lt_min hβ (lt_min (by linarith) (by linarith))
  have hδb : δ  ≤  β := min_le_left _ _
  have hδa : δ  ≤  α - β := (min_le_left _ _).trans' (min_le_right _ _)
  have hδab : δ  ≤  2 * β - α := (min_le_right _ _).trans' (min_le_right _ _)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt ((|(B : ℝ)| + 3) / δ) (by norm_num : (1 : ℝ) < 2)
  have hp : (0 : ℝ) < 2 ^ T := by positivity
  have hbig := (div_lt_iff₀ hδ).mp hT
  have hb := mul_le_mul_of_nonneg_left hδb hp.le
  have ha := mul_le_mul_of_nonneg_left hδa hp.le
  have hab' := mul_le_mul_of_nonneg_left hδab hp.le
  have hflb := Int.floor_le ((2 : ℝ) ^ T * β)
  have hfub := Int.lt_floor_add_one ((2 : ℝ) ^ T * β)
  have hfla := Int.floor_le ((2 : ℝ) ^ T * α)
  have hfua := Int.lt_floor_add_one ((2 : ℝ) ^ T * α)
  refine ⟨T, ?_, ?_, ?_, ?_⟩ <;> simp only [term, floorMultiples, pow_zero, one_mul]
  · have hh : (B : ℝ) < (⌊(2 : ℝ) ^ T * β⌋ : ℝ) := by nlinarith [le_abs_self (B : ℝ)]
    exact_mod_cast hh
  · have hh : (0 : ℝ) < (⌊(2 : ℝ) ^ T * β⌋ : ℝ) := by nlinarith [abs_nonneg (B : ℝ)]
    exact_mod_cast hh
  · have hh : (⌊(2 : ℝ) ^ T * β⌋ : ℝ) < (⌊(2 : ℝ) ^ T * α⌋ : ℝ) := by nlinarith [abs_nonneg (B : ℝ)]
    exact_mod_cast hh
  · have hh : (⌊(2 : ℝ) ^ T * α⌋ : ℝ) < 2 * (⌊(2 : ℝ) ^ T * β⌋ : ℝ) := by nlinarith [abs_nonneg (B : ℝ)]
    exact_mod_cast hh

theorem above_bound (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) (B : ℤ) :
    ∃ u v : ℕ, B < term ((2 : ℝ) ^ v * β) 0 ∧ 0 < term ((2 : ℝ) ^ v * β) 0 ∧
      term ((2 : ℝ) ^ v * β) 0 < term ((2 : ℝ) ^ u * α) 0 ∧
      term ((2 : ℝ) ^ u * α) 0 < 2 * term ((2 : ℝ) ^ v * β) 0 := by
  obtain ⟨u, v, hba, hab⟩ := balance α β hα hβ hirr
  obtain ⟨T, hT⟩ := common_shift ((2 : ℝ) ^ u * α) ((2 : ℝ) ^ v * β) (by positivity) hba hab B
  refine ⟨T + u, T + v, ?_⟩
  simpa only [pow_add, mul_assoc] using hT

end Dyadic354.Normalization
end

section
namespace Dyadic354.SetBridge

open FloorSequence PairReindex

theorem normalized_sorted_strictMono (α β : ℝ)
    (hb : 0 < term β 0) (hba : term β 0 < term α 0) (hab : term α 0 < 2 * term β 0) :
    StrictMono (sortedTail α β 0) := by
  have he (i : ℕ) : sortedTail α β 0 (2 * i) = term β i := by
    simpa using sortedTail_even α β 0 i
  have ho (i : ℕ) : sortedTail α β 0 (2 * i + 1) = term α i := by
    simpa using sortedTail_odd α β 0 i
  apply strictMono_nat_of_lt_succ
  intro j
  rcases index_cases j with hj | hj
  · rw [hj, he, ho]
    exact (normalized_bounds α β hb hba hab _).2.1
  · have hs : j + 1 = 2 * (j / 2 + 1) := by omega
    conv_lhs => rw [hj, ho]
    conv_rhs => rw [hs, he]
    exact (normalized_bounds α β hb hba hab _).2.2.trans_le (next_bounds β _).1

theorem normalized_injective (α β : ℝ)
    (hb : 0 < term β 0) (hba : term β 0 < term α 0) (hab : term α 0 < 2 * term β 0) :
    Function.Injective (interleave α β 2) := by
  intro i j hij
  have hs : sortedTail α β 0 (swapAfter 0 i) = sortedTail α β 0 (swapAfter 0 j) := by
    simpa only [sortedTail, swapAfter_involutive 0 i, swapAfter_involutive 0 j] using hij
  exact swapAfter_injective 0 ((normalized_sorted_strictMono α β hb hba hab).injective hs)

theorem normalized_lower_bound (α β : ℝ)
    (hb : 0 < term β 0) (hba : term β 0 < term α 0) (hab : term α 0 < 2 * term β 0)
    (i : ℕ) : term β 0  ≤  interleave α β 2 i := by
  have hs := (normalized_sorted_strictMono α β hb hba hab).monotone (Nat.zero_le (swapAfter 0 i))
  have hz : sortedTail α β 0 0 = term β 0 := by simpa using sortedTail_even α β 0 0
  rw [hz] at hs
  change term β 0  ≤  interleave α β 2 (swapAfter 0 (swapAfter 0 i)) at hs
  rwa [swapAfter_involutive 0 i] at hs

theorem indexed_to_set (w : ℕ → ℤ) (hinj : Function.Injective w) (h : IndexedComplete w) :
    SetComplete (Set.range w) := by
  classical
  filter_upwards [h] with z hz
  obtain ⟨s, hs⟩ := hz
  refine ⟨s.image w, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, rfl⟩
  · rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
    exact hs

theorem setComplete_mono (A B : Set ℤ) (hAB : A  ⊆  B) (hA : SetComplete A) : SetComplete B := by
  filter_upwards [hA] with z hz
  obtain ⟨s, hs, hsum⟩ := hz
  exact ⟨s, hs.trans hAB, hsum⟩

theorem set_to_indexed (w : ℕ → ℤ) (h : SetComplete (Set.range w)) : IndexedComplete w := by
  classical
  filter_upwards [h] with z hz
  obtain ⟨s, hs, hsum⟩ := hz
  let f := Function.invFun w
  have hf (x : ℤ) (hx : x ∈ s) : w (f x) = x := by
    obtain ⟨i, rfl⟩ := hs hx
    exact Function.apply_invFun_apply
  refine ⟨s.image f, ?_⟩
  rw [Finset.sum_image (fun i hi j hj hij => by simpa only [hf i hi, hf j hj] using congrArg w hij)]
  rw [hsum]
  exact Finset.sum_congr rfl (fun x hx => (hf x hx).symm)

theorem shifted_range_subset (α β : ℝ) (u v : ℕ) :
    Set.range (interleave ((2 : ℝ) ^ u * α) ((2 : ℝ) ^ v * β) 2)  ⊆ 
      Set.range (interleave α β 2) := by
  rintro z ⟨i, rfl⟩
  rcases index_cases i with hi | hi
  · rw [hi, interleave_even]
    change term ((2 : ℝ) ^ u * α) (i / 2) ∈ Set.range (interleave α β 2)
    rw [Normalization.term_shift]
    exact ⟨2 * (i / 2 + u), interleave_even α β 2 _⟩
  · rw [hi, interleave_odd]
    change term ((2 : ℝ) ^ v * β) (i / 2) ∈ Set.range (interleave α β 2)
    rw [Normalization.term_shift]
    exact ⟨2 * (i / 2 + v) + 1, interleave_odd α β 2 _⟩

end Dyadic354.SetBridge
end

section
namespace Dyadic354

open FloorSequence Normalization SetBridge

theorem erdos354_strong_completeness : StrongCompleteness := by
  intro α β hα hβ hirr D hD
  obtain ⟨B, hB⟩ := hD.bddAbove
  obtain ⟨u, v, hBv, hb, hba, hab⟩ := above_bound α β hα hβ hirr B
  let α' := (2 : ℝ) ^ u * α
  let β' := (2 : ℝ) ^ v * β
  have hi := shifted_irrational α β hirr u v
  have hc := BG.normalized_complete α' β' hb hba hab hi
  have hs := indexed_to_set (interleave α' β' 2) (normalized_injective α' β' hb hba hab) hc
  apply setComplete_mono _ _ ?_ hs
  rintro z ⟨i, rfl⟩
  have hlo := normalized_lower_bound α' β' hb hba hab i
  have hmem := shifted_range_subset α β u v (Set.mem_range_self i)
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · simp only [Set.mem_singleton_iff]
    change interleave α' β' 2 i ≠ 0
    exact ne_of_gt (hb.trans_le hlo)
  · intro hz
    exact (not_le_of_gt (hBv.trans_le hlo)) (hB hz)

theorem erdos354_part_i : PartI := by
  intro α β hα hβ hirr
  have hs := erdos354_strong_completeness α β hα hβ hirr ∅ Set.finite_empty
  have hc : SetComplete (dyadicValueSet α β) := by simpa using hs
  apply set_to_indexed
  refine setComplete_mono _ _ ?_ hc
  intro x hx
  exact hx.1

end Dyadic354
end

section
open Finset Filter
open scoped Topology goldenRatio

namespace Erdos354Lean4Web

def subseqSums' {M : Type*} [AddCommMonoid M] (A : ℕ → M) : Set M :=
  {n | ∃ B : Finset ℕ, n = ∑ i ∈ B, A i}

def IsAddCompleteNatSeq' {M : Type*} [AddCommMonoid M] [Preorder M]
    (A : ℕ → M) : Prop :=
  ∀ᶠ k in atTop, k ∈ subseqSums' A

namespace Erdos354

noncomputable def FloorMultiples (a γ : ℝ) (n : ℕ) : ℤ := ⌊γ ^ n * a⌋

noncomputable def FloorMultiples.interleave (a b γ : ℝ) (n : ℕ) : ℤ :=
  if n % 2 = 0 then
    FloorMultiples a γ (n / 2)
  else
    FloorMultiples b γ (n / 2)

end Erdos354

def Rep (a : ℕ → ℤ) (s : Set ℕ) (z : ℤ) : Prop :=
  ∃ t : Finset ℕ, (∀ i ∈ t, i ∈ s) ∧ ∑ i ∈ t, a i = z

lemma rep_mono {a : ℕ → ℤ} {s t : Set ℕ} {z : ℤ}
    (h : s  ⊆  t) (hz : Rep a s z) : Rep a t z := by
  obtain ⟨u, hu, rfl⟩ := hz
  exact ⟨u, fun i hi ↦ h (hu i hi), rfl⟩

lemma deficit_bound (b : ℕ → ℤ) (h : ∀ n, b (n + 1)  ≤  2 * b n) :
    ∀ n, b n  ≤  b 0 + ∑ i ∈ range n, b i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := h n
    omega

lemma extend_interval (a : ℕ → ℤ) (c : Set ℕ) (b : ℕ → ℕ)
    (hb : Function.Injective b) (hbc : ∀ n, b n ∉ c) (L D : ℤ)
    (hinit : ∀ z, L  ≤  z → z  ≤  L + D → Rep a c z)
    (hgap : ∀ n, a (b n)  ≤  D + 1 + ∑ j ∈ range n, a (b j)) :
    ∀ n z, L  ≤  z → z  ≤  L + D + ∑ j ∈ range n, a (b j) →
      Rep a (c ∪ b '' Set.Iio n) z := by
  classical
  intro n
  induction n with
  | zero =>
    intro z hz hz'
    simpa using hinit z hz (by simpa using hz')
  | succ n ih =>
    intro z hz hz'
    have hsub : c ∪ b '' Set.Iio n  ⊆  c ∪ b '' Set.Iio (n + 1) := by
      intro i hi
      rcases hi with hi | ⟨j, hj, rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨j, by simp only [Set.mem_Iio] at *; omega, rfl⟩
    by_cases hold : z  ≤  L + D + ∑ j ∈ range n, a (b j)
    · exact rep_mono hsub (ih z hz hold)
    · have hlow : L  ≤  z - a (b n) := by
        have := hgap n
        omega
      have hhigh : z - a (b n)  ≤  L + D + ∑ j ∈ range n, a (b j) := by
        rw [sum_range_succ] at hz'
        omega
      obtain ⟨u, hu, hsum⟩ := ih (z - a (b n)) hlow hhigh
      have hn : b n ∉ u := by
        intro hn
        rcases hu _ hn with hn | ⟨j, hj, heq⟩
        · exact hbc n hn
        · have := hb heq
          simp only [Set.mem_Iio] at hj
          omega
      refine ⟨insert (b n) u, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact Or.inr ⟨n, by simp, rfl⟩
        · exact hsub (hu i hi)
      · rw [sum_insert hn, hsum]
        omega

lemma complete_of_interval (a : ℕ → ℤ) (c : Set ℕ) (b : ℕ → ℕ)
    (hb : Function.Injective b) (hbc : ∀ n, b n ∉ c)
    (hpos : ∀ n, 1  ≤  a (b n)) (L D : ℤ) (hD : 0  ≤  D)
    (hinit : ∀ z, L  ≤  z → z  ≤  L + D → Rep a c z)
    (hgap : ∀ n, a (b n)  ≤  D + 1 + ∑ j ∈ range n, a (b j)) :
    ∀ z  ≥  L, ∃ t : Finset ℕ, ∑ i ∈ t, a i = z := by
  intro z hz
  obtain ⟨n, hn⟩ := exists_nat_ge (z - L)
  have hsum : (n : ℤ)  ≤  ∑ j ∈ range n, a (b j) := by
    simpa using sum_le_sum (fun j (_ : j ∈ range n) ↦ hpos j)
  have hupper : z  ≤  L + D + ∑ j ∈ range n, a (b j) := by
    calc
      z  ≤  L + (n : ℤ) := by omega
      _  ≤  L + ∑ j ∈ range n, a (b j) := by
        simpa [add_comm] using add_le_add_left hsum L
      _  ≤  L + D + ∑ j ∈ range n, a (b j) := by omega
  obtain ⟨t, _, ht⟩ := extend_interval a c b hb hbc L D hinit hgap n z hz hupper
  exact ⟨t, ht⟩

lemma intervals_of_carries (a : ℕ → ℤ)
    (h : ∀ N, ∃ n  ≥  N, a (n + 2) = a n + a (n + 1) + 1) :
    ∀ D : ℕ, ∃ K : ℕ, ∃ L : ℤ, ∀ z : ℤ, L  ≤  z → z  ≤  L + D →
      ∃ t : Finset ℕ, t  ⊆  range K ∧ ∑ i ∈ t, a i = z := by
  classical
  intro D
  induction D with
  | zero =>
    refine ⟨0, 0, ?_⟩
    intro z hz hz'
    have : z = 0 := by omega
    subst z
    exact ⟨∅, by simp, by simp⟩
  | succ D ih =>
    obtain ⟨K, L, ih⟩ := ih
    obtain ⟨n, hn, heq⟩ := h K
    refine ⟨n + 3, L + a n + a (n + 1), ?_⟩
    intro z hz hz'
    by_cases hold : z  ≤  L + a n + a (n + 1) + D
    · obtain ⟨t, ht, hsum⟩ := ih (z - a n - a (n + 1)) (by omega) (by omega)
      have hnot : n ∉ t := fun hi ↦ by
        have := mem_range.mp (ht hi)
        omega
      have hnot' : n + 1 ∉ t := fun hi ↦ by
        have := mem_range.mp (ht hi)
        omega
      refine ⟨insert n (insert (n + 1) t), ?_, ?_⟩
      · intro i hi
        simp only [mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · simp
        · simp
        · have := mem_range.mp (ht hi)
          simp only [mem_range]
          omega
      · rw [sum_insert (by simp [hnot]), sum_insert hnot', hsum]
        omega
    · obtain ⟨t, ht, hsum⟩ := ih (z - a (n + 2)) (by omega) (by omega)
      have hnot : n + 2 ∉ t := fun hi ↦ by
        have := mem_range.mp (ht hi)
        omega
      refine ⟨insert (n + 2) t, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp
        · have := mem_range.mp (ht hi)
          simp only [mem_range]
          omega
      · rw [sum_insert hnot, hsum]
        omega

lemma bounded_fib_second_zero (f : ℕ → ℝ) (h0 : ∀ n, 0  ≤  f n)
    (h1 : ∀ n, f n < 1) (hr : ∀ n, f (n + 2) = f n + f (n + 1)) : f 1 = 0 := by
  have hm : Monotone (fun n ↦ f (n + 1)) := by
    apply monotone_nat_of_le_succ
    intro n
    have := hr n
    have := h0 n
    linarith
  have hl : ∀ n : ℕ, (n : ℝ) * f 1  ≤  f (n + 2) := by
    intro n
    induction n with
    | zero => simpa using h0 2
    | succ n ih =>
      have ht : f 1  ≤  f (n + 1) := by simpa using hm (Nat.zero_le n)
      have he := hr (n + 1)
      push_cast
      nlinarith
  apply le_antisymm _ (h0 1)
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / f 1)
  have hn' : 1 < (n : ℝ) * f 1 := (div_lt_iff₀ hpos).mp hn
  have := hl n
  have := h1 (n + 2)
  linarith

lemma bounded_fib_zero (f : ℕ → ℝ) (h0 : ∀ n, 0  ≤  f n)
    (h1 : ∀ n, f n < 1) (hr : ∀ n, f (n + 2) = f n + f (n + 1)) :
    ∀ n, f n = 0 := by
  have hs : ∀ n, f (n + 1) = 0 := by
    intro n
    exact bounded_fib_second_zero (fun j ↦ f (n + j)) (fun j ↦ h0 _) (fun j ↦ h1 _)
      (fun j ↦ by simpa [Nat.add_assoc] using hr (n + j))
  intro n
  cases n with
  | zero =>
    have := hr 0
    have := hs 0
    have := hs 1
    norm_num at *
    linarith
  | succ n => exact hs n

noncomputable def goldenFloor (u : ℝ) (n : ℕ) : ℤ := ⌊u * φ ^ n⌋

lemma real_recurrence (u : ℝ) (n : ℕ) :
    u * φ ^ (n + 2) = u * φ ^ n + u * φ ^ (n + 1) := by
  rw [pow_add, Real.goldenRatio_sq, pow_succ]
  ring

lemma floor_recurrence (u : ℝ) (n : ℕ) :
    goldenFloor u (n + 2) = goldenFloor u n + goldenFloor u (n + 1) ∨
    goldenFloor u (n + 2) = goldenFloor u n + goldenFloor u (n + 1) + 1 := by
  have hr := real_recurrence u n
  have h0 := Int.floor_le (u * φ ^ n)
  have h1 := Int.floor_le (u * φ ^ (n + 1))
  have h2 := Int.floor_le (u * φ ^ (n + 2))
  have h0' := Int.lt_floor_add_one (u * φ ^ n)
  have h1' := Int.lt_floor_add_one (u * φ ^ (n + 1))
  have h2' := Int.lt_floor_add_one (u * φ ^ (n + 2))
  have hl : goldenFloor u n + goldenFloor u (n + 1)  ≤  goldenFloor u (n + 2) := by
    unfold goldenFloor
    have hh : (⌊u * φ ^ n⌋ : ℤ) + ⌊u * φ ^ (n + 1)⌋ < ⌊u * φ ^ (n + 2)⌋ + 1 := by
      exact_mod_cast (show (⌊u * φ ^ n⌋ : ℝ) + ⌊u * φ ^ (n + 1)⌋ <
        (⌊u * φ ^ (n + 2)⌋ : ℝ) + 1 by linarith)
    omega
  have hu : goldenFloor u (n + 2) < goldenFloor u n + goldenFloor u (n + 1) + 2 := by
    unfold goldenFloor
    exact_mod_cast (show (⌊u * φ ^ (n + 2)⌋ : ℝ) <
      (⌊u * φ ^ n⌋ : ℝ) + ⌊u * φ ^ (n + 1)⌋ + 2 by linarith)
  omega

lemma late_carries (u : ℝ) (hu : 0 < u) :
    ∀ N, ∃ n  ≥  N,
      goldenFloor u (n + 2) = goldenFloor u n + goldenFloor u (n + 1) + 1 := by
  intro N
  by_contra! h
  have hr : ∀ n, N  ≤  n →
      goldenFloor u (n + 2) = goldenFloor u n + goldenFloor u (n + 1) := by
    intro n hn
    exact (floor_recurrence u n).resolve_right (h n hn)
  let f : ℕ → ℝ := fun j ↦ u * φ ^ (N + j) - (goldenFloor u (N + j) : ℝ)
  have hf0 : ∀ j, 0  ≤  f j := fun j ↦ sub_nonneg.mpr (Int.floor_le _)
  have hf1 : ∀ j, f j < 1 := fun j ↦ Int.fract_lt_one _
  have hfr : ∀ j, f (j + 2) = f j + f (j + 1) := by
    intro j
    have hreal := real_recurrence u (N + j)
    have hint := hr (N + j) (by omega)
    have hc : (goldenFloor u (N + j + 2) : ℝ) =
        goldenFloor u (N + j) + goldenFloor u (N + j + 1) := by
      exact_mod_cast hint
    dsimp [f]
    simp only [← Nat.add_assoc]
    linarith
  have hz := bounded_fib_zero f hf0 hf1 hfr
  have hzero : u * φ ^ N = (goldenFloor u N : ℝ) := by
    have := hz 0
    dsimp [f] at this
    simpa using sub_eq_zero.mp this
  have hone : u * φ ^ (N + 1) = (goldenFloor u (N + 1) : ℝ) := by
    have := hz 1
    exact sub_eq_zero.mp this
  have hne : (goldenFloor u N : ℝ) ≠ 0 := by
    rw [← hzero]
    positivity
  apply Real.goldenRatio_irrational.ne_rational (goldenFloor u (N + 1)) (goldenFloor u N)
  apply (eq_div_iff hne).mpr
  rw [← hzero, ← hone, pow_succ]
  ring

lemma floor_tail (u : ℝ) (hu : 0 < u) :
    ∃ K : ℕ, ∀ n  ≥  K,
      1  ≤  goldenFloor u n ∧ goldenFloor u (n + 1)  ≤  2 * goldenFloor u n := by
  have ht : Tendsto (fun n : ℕ ↦ u * φ ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).const_mul_atTop hu
  have hd : 0 < 2 - φ := sub_pos.mpr Real.goldenRatio_lt_two
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((ht.eventually_ge_atTop 1).and (ht.eventually_ge_atTop (2 / (2 - φ))))
  refine ⟨K, ?_⟩
  intro n hn
  obtain ⟨hlo, hbig⟩ := hK n hn
  refine ⟨Int.le_floor.mpr (by simpa using hlo), ?_⟩
  have hmul : 2  ≤  u * φ ^ n * (2 - φ) := (div_le_iff₀ hd).mp hbig
  have hb := Int.lt_floor_add_one (u * φ ^ n)
  have hnxt := Int.floor_le (u * φ ^ (n + 1))
  rw [pow_succ] at hnxt
  have hh : (goldenFloor u (n + 1) : ℝ)  ≤  2 * (goldenFloor u n : ℝ) := by
    unfold goldenFloor
    rw [pow_succ]
    nlinarith
  exact_mod_cast hh

noncomputable def gamma : ℝ := Real.sqrt φ

lemma gamma_sq : gamma ^ 2 = φ := Real.sq_sqrt Real.goldenRatio_pos.le

lemma gamma_bounds : 1 < gamma ∧ gamma < 2 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using Real.one_lt_goldenRatio)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by
      have := Real.goldenRatio_lt_two
      norm_num
      linarith)

lemma floor_even (u : ℝ) (n : ℕ) : ⌊gamma ^ (2 * n) * u⌋ = goldenFloor u n := by
  rw [pow_mul, gamma_sq, mul_comm]
  rfl

lemma floor_odd (u : ℝ) (n : ℕ) :
    ⌊gamma ^ (2 * n + 1) * u⌋ = goldenFloor (u * gamma) n := by
  unfold goldenFloor
  congr 1
  rw [pow_add, pow_mul, gamma_sq, pow_one]
  ring

theorem single_complete (u : ℝ) (hu : 0 < u) :
    ∃ L : ℤ, ∀ z  ≥  L, ∃ t : Finset ℕ, ∑ i ∈ t, ⌊gamma ^ i * u⌋ = z := by
  classical
  have hg : 0 < gamma := lt_trans zero_lt_one gamma_bounds.1
  obtain ⟨K, hK⟩ := floor_tail (u * gamma) (mul_pos hu hg)
  let b : ℕ → ℕ := fun n ↦ 2 * (K + n) + 1
  let a : ℕ → ℤ := fun n ↦ ⌊gamma ^ n * u⌋
  let c : Set ℕ := {n | n % 2 = 0}
  let D : ℕ := (goldenFloor (u * gamma) K).toNat
  have hpos : ∀ n, 1  ≤  a (b n) := by
    intro n
    dsimp [a, b]
    rw [floor_odd]
    exact (hK (K + n) (by omega)).1
  have hD : (D : ℤ) = goldenFloor (u * gamma) K :=
    Int.toNat_of_nonneg (le_trans (by norm_num) (hK K le_rfl).1)
  obtain ⟨M, L, hL⟩ := intervals_of_carries (goldenFloor u) (late_carries u hu) D
  have hinit : ∀ z, L  ≤  z → z  ≤  L + (D : ℤ) → Rep a c z := by
    intro z hz hz'
    obtain ⟨t, _, ht⟩ := hL z hz hz'
    refine ⟨t.image (fun n ↦ 2 * n), ?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      simp [c]
    · rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
      simpa only [a, floor_even] using ht
  have hgap : ∀ n, a (b n)  ≤  (D : ℤ) + 1 + ∑ j ∈ range n, a (b j) := by
    intro n
    have hr : ∀ j,
        goldenFloor (u * gamma) (K + (j + 1))  ≤  2 * goldenFloor (u * gamma) (K + j) := by
      intro j
      simpa [Nat.add_assoc] using (hK (K + j) (by omega)).2
    have hd := deficit_bound (fun j ↦ goldenFloor (u * gamma) (K + j)) hr n
    dsimp [a, b]
    simp only [floor_odd, hD]
    simp only [Nat.add_zero] at hd
    omega
  refine ⟨L, complete_of_interval a c b ?_ ?_ hpos L D (by positivity) hinit hgap⟩
  · intro i j hij
    dsimp [b] at hij
    omega
  · intro n
    simp [b, c]

theorem erdos_354_part_ii :
    ∃ γ ∈ Set.Ioo (1 : ℝ) 2, ∀ᵉ (α > 0) (β > 0), Irrational (α / β) →
      IsAddCompleteNatSeq' (Erdos354.FloorMultiples.interleave α β γ) := by
  refine ⟨gamma, gamma_bounds, ?_⟩
  intro α hα β _ _
  obtain ⟨L, hL⟩ := single_complete α hα
  unfold IsAddCompleteNatSeq' subseqSums'
  apply eventually_atTop.mpr
  refine ⟨L, ?_⟩
  intro z hz
  obtain ⟨t, ht⟩ := hL z hz
  classical
  refine ⟨t.image (fun n ↦ 2 * n), ?_⟩
  rw [sum_image (by intro i _ j _ hij; dsimp at hij; omega)]
  simpa [Erdos354.FloorMultiples.interleave, Erdos354.FloorMultiples] using ht.symm

end Erdos354Lean4Web
end

theorem Erdos354Bridge.pair_of_indexed (g a b : ℝ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (s : Finset ℕ)
    (hs : (n : ℤ) = ∑ i ∈ s, (if i % 2 = 0 then ⌊g ^ (i / 2) * a⌋ else ⌊g ^ (i / 2) * b⌋)) :
    ∃ S T : Finset ℕ, n = (∑ i ∈ S, ⌊g ^ i * a⌋₊) + ∑ i ∈ T, ⌊g ^ i * b⌋₊ := by
  classical
  refine ⟨(s.filter (fun i => i % 2 = 0)).image (fun i => i / 2),
    (s.filter (fun i => ¬ i % 2 = 0)).image (fun i => i / 2), ?_⟩
  have hinjE : Set.InjOn (fun i : ℕ => i / 2) (s.filter (fun i => i % 2 = 0) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only at hxy
    omega
  have hinjO : Set.InjOn (fun i : ℕ => i / 2) (s.filter (fun i => ¬ i % 2 = 0) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only at hxy
    omega
  have hfa : ∀ j : ℕ, ((⌊g ^ j * a⌋₊ : ℕ) : ℤ) = ⌊g ^ j * a⌋ := fun j =>
    Int.natCast_floor_eq_floor (by positivity)
  have hfb : ∀ j : ℕ, ((⌊g ^ j * b⌋₊ : ℕ) : ℤ) = ⌊g ^ j * b⌋ := fun j =>
    Int.natCast_floor_eq_floor (by positivity)
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun i => i % 2 = 0)
    (fun i => (if i % 2 = 0 then ⌊g ^ (i / 2) * a⌋ else ⌊g ^ (i / 2) * b⌋))).symm
  have hE : (∑ i ∈ s.filter (fun i => i % 2 = 0),
      (if i % 2 = 0 then ⌊g ^ (i / 2) * a⌋ else ⌊g ^ (i / 2) * b⌋)) =
      ∑ i ∈ s.filter (fun i => i % 2 = 0), ⌊g ^ (i / 2) * a⌋ :=
    Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
  have hO : (∑ i ∈ s.filter (fun i => ¬ i % 2 = 0),
      (if i % 2 = 0 then ⌊g ^ (i / 2) * a⌋ else ⌊g ^ (i / 2) * b⌋)) =
      ∑ i ∈ s.filter (fun i => ¬ i % 2 = 0), ⌊g ^ (i / 2) * b⌋ :=
    Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Finset.sum_image hinjE, Finset.sum_image hinjO]
  simp only [hfa, hfb]
  rw [hs, hsplit, hE, hO]

theorem Conjectures.Erdos.P354 :
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let complete (g a b : ℝ) := ∀ᶠ n : ℕ in atTop, ∃ S T : Finset ℕ,
  n = (∑ i ∈ S, ⌊g^i * a⌋₊) + ∑ i ∈ T, ⌊g^i * b⌋₊;
(∀ a b : ℝ, 0 < a → 0 < b → Irrational (a/b) → complete 2 a b) ∧
(∃ g ∈ Set.Ioo (1 : ℝ) 2, ∀ a b : ℝ, 0 < a → 0 < b → Irrational (a/b) → complete g a b)
) := by
  classical
  constructor
  · intro a b ha hb hirr
    have h := Dyadic354.erdos354_part_i a b ha hb hirr
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h
    refine Filter.eventually_atTop.mpr ⟨K.toNat, fun n hn => ?_⟩
    obtain ⟨s, hs⟩ := hK (n : ℤ) (by
      have := Int.toNat_le.mp hn
      exact this)
    exact Erdos354Bridge.pair_of_indexed 2 a b (by norm_num) ha hb n s hs
  · refine ⟨Erdos354Lean4Web.gamma, Erdos354Lean4Web.gamma_bounds, ?_⟩
    intro a b ha hb _
    obtain ⟨L, hL⟩ := Erdos354Lean4Web.single_complete a ha
    refine Filter.eventually_atTop.mpr ⟨L.toNat, fun n hn => ?_⟩
    obtain ⟨t, ht⟩ := hL (n : ℤ) (Int.toNat_le.mp hn)
    refine ⟨t, ∅, ?_⟩
    have hg : 0 < Erdos354Lean4Web.gamma := lt_trans zero_lt_one Erdos354Lean4Web.gamma_bounds.1
    have hfa : ∀ j : ℕ, ((⌊Erdos354Lean4Web.gamma ^ j * a⌋₊ : ℕ) : ℤ) =
        ⌊Erdos354Lean4Web.gamma ^ j * a⌋ := fun j =>
      Int.natCast_floor_eq_floor (by positivity)
    apply Nat.cast_injective (R := ℤ)
    push_cast
    simp only [hfa, Finset.sum_empty, add_zero]
    exact ht.symm
