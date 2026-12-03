import Mathlib
import Main
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task205278aa2a17617033c3bd76
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task9735a555a6e03c94a8c560af

/-! The analytic argument is adapted from Conjectures.Cuts.Taskf0d459c341f8cf27dd74c0c5 in this repository (constants tightened for x ≥ 10^10). The block PsiSubTheta is copied from Conjectures.Goldbach.ExplicitPsiSubTheta, and the block TransferPieces from Conjectures.Cuts.Taskc98e29c7c40440bfed306184, both in this repository. All under the repository licence. -/

namespace MertTailQz_c8aeaad3_ML9735a5

-- ============================================================
-- 0a. psi - theta (copied from Conjectures.Goldbach.ExplicitPsiSubTheta)
-- ============================================================

namespace PsiSubTheta

section

open Finset

theorem psi_sum_eq_chebyshev (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [Chebyshev.psi, hIcc]

theorem theta_sum_eq_chebyshev (x : ℝ) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [Chebyshev.theta]
  simp only [Finset.sum_filter]
  rw [hIcc]

theorem bound {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x ≤
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
  have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlog hlog2.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le hdiv
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx]
    ring
  have hsplit : (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
        ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (x ^ ((1 : ℝ) / n))
    by_cases hN : 2 ≤ N
    · have h2 : Finset.Icc 3 N = Finset.Ioc 2 N := Finset.Icc_succ_left_eq_Ioc 2 N
      calc (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
          = f 2 + ∑ n ∈ Finset.Ioc 2 N, f n :=
            (Finset.add_sum_Ioc_eq_sum_Icc (f := f) hN).symm
        _ = Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
              ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
            rw [h2]
            norm_num [f]
        _ ≤ _ := le_rfl
    · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      exact add_nonneg (Chebyshev.theta_nonneg _)
        (Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _)
  have hsq : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤ Real.log 4 * Real.sqrt x := by
    calc Chebyshev.theta (x ^ ((1 : ℝ) / 2))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 2) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / 2))
      _ = Real.log 4 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]
  have hhigh : (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Icc 3 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
      intro n hn
      have hn3 : (3 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]
        linarith
      calc Chebyshev.theta (x ^ ((1 : ℝ) / n))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / n) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (n : ℝ)))
        _ ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
            gcongr
    have hcard : ((Finset.Icc 3 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((N + 1 - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : N + 1 - 3 ≤ N)
      linarith
    calc (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
        ≤ ∑ _n ∈ Finset.Icc 3 N, Real.log 4 * x ^ (1 / 3 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 N).card : ℝ) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          gcongr
  have hmain : Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    calc Chebyshev.psi x - Chebyshev.theta x
        = ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hdiff
      _ ≤ Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
            ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hsplit
      _ ≤ Real.log 4 * Real.sqrt x +
            (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
          rw [hlog4]
          field_simp
  exact ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), hmain⟩

end

end PsiSubTheta

-- ============================================================
-- 0b. Prime sums and the Mertens constant (copied from Conjectures.Cuts.Taskc98e29c7c40440bfed306184)
-- ============================================================

section TransferPieces

open Finset Real Filter Topology MeasureTheory Asymptotics
open scoped Interval
open Mertens

noncomputable section

def primeSum (x : ℝ) := ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1:ℝ)/p
def strictSum (x : ℝ) := ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p
def mertensConstant := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))

theorem constant_eq : mertensConstant=M := by
  let g : ℕ→ℝ := fun p => log (1-1/(p:ℝ))+1/(p:ℝ)
  have hid : (∑' p : Nat.Primes, g p.val) = ∑' n : ℕ, M_eq_summand n := by
    change (∑' p : {n : ℕ // n∈{k : ℕ | k.Prime}}, g p.val) = _
    rw [tsum_subtype (s:={k : ℕ | k.Prime}) g]
    apply tsum_congr
    intro n
    by_cases h : n.Prime <;> simp [Set.indicator,g,M_eq_summand,h]
  rw [mertensConstant,show (∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) =
    ∑' p : Nat.Primes, g p.val from rfl,hid,tsum_M_eq_summand_eq,γ.eq_eulerMascheroni]
  ring

theorem strict_endpoints (x : ℝ) (hx : 0<x) :
    strictSum x ≤ primeSum x ∧ primeSum x ≤ strictSum x+1/x := by
  classical
  let A := (range ⌈x⌉₊).filter Nat.Prime
  let B := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hAB : A⊆B := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    have hpx : (p:ℝ)<x := Nat.lt_ceil.mp (mem_range.mp h)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.pos,(Nat.le_floor_iff hx.le).mpr hpx.le⟩,hh⟩
  have hr (p : ℕ) (hp : p∈B \ A) : (p:ℝ)=x := by
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hp
    obtain ⟨hI,hh⟩ := mem_filter.mp hb
    refine le_antisymm ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hI).2) ?_
    by_contra! hl
    exact ha (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl),hh⟩)
  have hc : (B \ A).card≤1 := by
    rw [card_le_one]
    intro p hp q hq
    exact_mod_cast (hr p hp).trans (hr q hq).symm
  have hsum := sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) hAB
  have hnon : 0≤∑ p ∈ B \ A, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
  have hmax : (∑ p ∈ B \ A, 1/(p:ℝ)) ≤ 1/x := by
    rw [sum_congr rfl (fun (p : ℕ) hp => show 1/(p:ℝ)=1/x by rw [hr p hp]),sum_const,nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show ((B \ A).card:ℝ)≤1 by exact_mod_cast hc) (by positivity : 0≤1/x)
  change (∑ p∈A, 1/(p:ℝ)) ≤ (∑ p∈B, 1/(p:ℝ)) ∧
    (∑ p∈B, 1/(p:ℝ)) ≤ (∑ p∈A, 1/(p:ℝ))+1/x
  constructor <;> linarith only [hsum,hnon,hmax]

end

end TransferPieces

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)

-- ============================================================
-- 1. Elementary log, rpow, and RH Schoenfeld helpers
-- ============================================================

private lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := hx₀.trans hx
  rw [← Real.rpow_le_rpow_iff hq (Real.rpow_nonneg hx0 _) hb',
    ← Real.rpow_mul hx0, div_mul_cancel₀ _ hb'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ hx₀ hx a)

private lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [he]
  nlinarith only [Real.exp_one_gt_d9, Real.pi_lt_d2]

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_le_log_mul_rpow {x₀ x L₀ m : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hm : 0 < m)
    (hL₀ : Real.log x₀ ≤ L₀) (hmL : m ≤ L₀) :
    Real.log x ≤ L₀ * (x / x₀) ^ (1 / m) := by
  have hq : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
  have hq0 : 0 < x / x₀ := lt_of_lt_of_le zero_lt_one hq
  set z : ℝ := (x / x₀) ^ (1 / m)
  have hz1 : 1 ≤ z := Real.one_le_rpow hq (by positivity)
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
  have hlog_eq : Real.log (x / x₀) = m * Real.log z := by
    dsimp only [z]
    rw [Real.log_rpow hq0]
    field_simp [hm.ne']
  have hsplit : Real.log x = Real.log x₀ + Real.log (x / x₀) := by
    rw [Real.log_div (lt_of_lt_of_le hx₀ hx).ne' hx₀.ne']
    ring
  rw [hsplit, hlog_eq]
  nlinarith only [hL₀, hmL, hz1, hlogz, hm]

private lemma log_pow_le_sqrt_mul {x₀ x L₀ : ℝ} {k : ℕ}
    (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x) (hk : 0 < k)
    (hL₀ : Real.log x₀ ≤ L₀) (hmL : (2 * k : ℝ) ≤ L₀) :
    (Real.log x) ^ k ≤ (L₀ ^ k / Real.sqrt x₀) * Real.sqrt x := by
  have hx₀p : 0 < x₀ := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hx₀p hx
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := log_le_log_mul_rpow hx₀p hx (m := 2 * (k : ℝ)) (by positivity) hL₀ hmL
  have hLnn : 0 ≤ Real.log x := Real.log_nonneg (hx₀.trans hx)
  have hpow := pow_le_pow_left₀ hLnn h1 k
  rw [mul_pow, ← Real.rpow_natCast ((x / x₀) ^ (1 / (2 * (k : ℝ)))) k,
    ← Real.rpow_mul (div_nonneg hx0.le hx₀p.le)] at hpow
  have hexp : 1 / (2 * (k : ℝ)) * (k : ℝ) = 1 / 2 := by
    field_simp [hk0.ne']
  rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_div hx0.le] at hpow
  exact hpow.trans_eq (by ring)

private lemma zeta_ne_zero_of_rh :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hzero
  have hntriv : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hhalf := riemannHypothesis s hzero hntriv hs1
  linarith

private lemma schoenfeld_psi_all {t : ℝ} (ht : (73.2 : ℝ) ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
  have hraw := Conjectures.Goldbach.RhSchoenfeldPsi zeta_ne_zero_of_rh t ht
  rwa [PsiSubTheta.psi_sum_eq_chebyshev] at hraw

private lemma log_46909074_lo {x : ℝ} (hx : (46909074 : ℝ) ≤ x) :
    (17.5 : ℝ) ≤ Real.log x := by
  have h1 : (4 * 10 ^ (7 : ℕ) : ℝ) ≤ x := by linarith
  have h2 : Real.log ((4 : ℝ) * (10 : ℝ) ^ (7 : ℕ)) ≤ Real.log x :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  linarith only [h2, Real.log_two_gt_d9, log_ten_bounds.1]

-- ============================================================
-- 2. Two-sided Laplace tail bound on ∫_x^b (ψ(t) - t) g(t) dt
-- ============================================================

section LaplaceTail

open Complex
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux (K m x1 gker)
private noncomputable abbrev tker := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker

private noncomputable def lapDensity (L t : ℝ) : ℝ :=
  (1 + t) * Real.exp (-(L * t))

private lemma lap_shifted_norm (z : ℂ) (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  have h : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith only [mul_nonneg hz ht, sq_nonneg t]
  nlinarith only [h, norm_nonneg z, norm_nonneg (z + (t : ℂ))]

private lemma lap_moments {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(L * t))) = 1 / L ∧
      (∫ t : ℝ in Ioi 0, t * Real.exp (-(L * t))) = (1 / L) ^ 2 := by
  constructor
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hL
    simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] using h
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
    norm_num [Real.Gamma_add_one] at h ⊢
    exact h

private lemma lap_total {L : ℝ} (hL : 0 < L) :
    IntegrableOn (lapDensity L) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, lapDensity L t) = 1 / L + 1 / L ^ 2 := by
  obtain ⟨h₀, h₁⟩ := lap_moments hL
  have i₀ : IntegrableOn (fun t : ℝ => Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₀] at h
    exact (by positivity : (0 : ℝ) < 1 / L).ne' h
  have i₁ : IntegrableOn (fun t : ℝ => t * Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₁] at h
    exact (by positivity : (0 : ℝ) < (1 / L) ^ 2).ne' h
  have heq : lapDensity L =
      (fun t : ℝ => Real.exp (-(L * t))) + (fun t : ℝ => t * Real.exp (-(L * t))) := by
    funext t
    simp [lapDensity, add_mul]
  rw [heq]
  refine ⟨i₀.add i₁, ?_⟩
  change (∫ t : ℝ in Ioi 0, Real.exp (-(L * t)) + t * Real.exp (-(L * t))) = _
  rw [integral_add i₀ i₁, h₀, h₁]
  ring

private lemma lap_original_bound {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : 0 < z.re) :
    ‖∫ u : ℝ in Ioi 0, Complex.exp (-z * u) * ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)‖ ≤
      (1 / L + 1 / L ^ 2) / ‖z‖ := by
  let F : ℝ → ℝ → ℂ := fun u t => (lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)
  have hsplit : ∀ u t : ℝ,
      F u t = Complex.exp (-z * u) * (lapDensity (L + u) t : ℂ) := by
    intro u t
    dsimp only [F, lapDensity]
    rw [show -(z + (t : ℂ)) * (u : ℂ) = (-z) * (u : ℂ) + (((-(u * t) : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show -((L + u) * t) = -(L * t) + -(u * t) by ring, Real.exp_add]
    push_cast
    ring
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact ⟨hu, ht⟩
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    have i₀ := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    have i₁ := (lap_total hL).1
    apply (i₀.mul_prod i₁).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp only [Function.uncurry, F, lapDensity]
      fun_prop
    · filter_upwards [hmem] with p hp
      obtain ⟨u, t⟩ := p
      obtain ⟨hu, ht⟩ := hp
      change 0 < u at hu
      change 0 < t at ht
      have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
      change ‖(lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)‖ ≤
        Real.exp (-z.re * u) * lapDensity L t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
        Complex.norm_exp, mul_comm (lapDensity L t)]
      apply mul_le_mul_of_nonneg_right _ hpos
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg ht.le hu.le]
  have heq : (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
        ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)) =
      ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
    calc (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
            ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ))
        = ∫ u : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, F u t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          have hp : 0 < L + u := add_pos hL hu
          simp_rw [hsplit]
          rw [integral_const_mul, integral_complex_ofReal, (lap_total hp).2]
      _ = ∫ t : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, F u t := integral_integral_swap hFint
      _ = ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have hr : (-(z + (t : ℂ))).re < 0 := by
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
            exact neg_neg_of_pos (add_pos hz ht)
          dsimp only [F]
          rw [integral_const_mul, integral_exp_mul_complex_Ioi hr]
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            div_eq_mul_inv, inv_neg, neg_one_mul, neg_neg]
  rw [heq]
  obtain ⟨hI, hval⟩ := lap_total hL
  have hzne : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  calc ‖∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ))‖
      ≤ ∫ t : ℝ in Ioi 0, lapDensity L t / ‖z‖ := by
        apply norm_integral_le_of_norm_le (hI.div_const _)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact div_le_div_of_nonneg_left hpos hzn (lap_shifted_norm z hz.le (le_of_lt ht))
    _ = (1 / L + 1 / L ^ 2) / ‖z‖ := by rw [integral_div, hval]

private lemma x1_eq_laplace {y : ℝ} (hy : 1 < y) (ρ : ℂ) :
    x1 y ρ = (Complex.exp ((ρ - 1) * (Real.log y : ℂ)) / ρ) *
      ∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
        ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ) := by
  let L := Real.log y
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < L := Real.log_pos hy
  have himg : (fun u : ℝ => Real.exp (L + u)) '' Ioi 0 = Ioi y := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      change y < Real.exp (L + u)
      calc y = Real.exp L := (Real.exp_log hy0).symm
        _ < Real.exp (L + u) := Real.exp_lt_exp.mpr (lt_add_of_pos_right L hu)
    · intro ht
      have ht0 : 0 < t := hy0.trans ht
      refine ⟨Real.log t - L, sub_pos.mpr (Real.log_lt_log hy0 ht), ?_⟩
      change Real.exp (L + (Real.log t - L)) = t
      rw [show L + (Real.log t - L) = Real.log t by ring, Real.exp_log ht0]
  have hD (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (L + u)) (Real.exp (L + u)) u := by
    have hid : HasDerivAt (fun v : ℝ => L + v) 1 u := by
      simpa only [id_eq] using (hasDerivAt_id u).const_add L
    simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_exp (L + u)).comp u hid)
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (L + u)) (Ioi 0) :=
    fun _ _ _ _ he => add_left_cancel (Real.exp_injective he)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hD u).hasDerivWithinAt) hinj (fun t : ℝ => ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ)
  rw [himg] at hcv
  change ∫ t : ℝ in Ioi y, ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ = _
  rw [hcv, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change |Real.exp (L + u)| • (((tker (Real.exp (L + u)) : ℂ) *
      ((Real.exp (L + u) : ℝ) : ℂ) ^ ρ) / ρ) = _
  let v := L + u
  have hv : 0 < v := add_pos hL hu
  have he : 0 < Real.exp v := Real.exp_pos v
  have hjac : Real.exp v * tker (Real.exp v) = Real.exp (-v) * (1 / v + 1 / v ^ 2) := by
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    rw [Real.log_exp, Real.exp_neg]
    field_simp [he.ne', hv.ne']
  have hp : ((Real.exp v : ℝ) : ℂ) ^ ρ = Complex.exp (ρ * (v : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast he.ne'),
      ← Complex.ofReal_log he.le, Real.log_exp, mul_comm]
  have hpair : (Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ)) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (u : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [v]
    push_cast
    ring
  rw [abs_of_pos he, Complex.real_smul, hp]
  calc (Real.exp v : ℂ) * ((tker (Real.exp v) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ)
      = ((Real.exp v * tker (Real.exp v) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ := by
        push_cast; ring
    _ = ((Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ))) *
          ((1 / v + 1 / v ^ 2 : ℝ) : ℂ) / ρ := by
        rw [hjac, Complex.ofReal_mul]; ring
    _ = _ := by rw [hpair]; dsimp [v]; ring

private lemma norm_x1_le_of_re_half {y : ℝ} (hy : 1 < y) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖x1 y ρ‖ ≤ (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < Real.log y := Real.log_pos hy
  have hre : 0 < (1 - ρ).re := by simp [hρ]; norm_num
  have hnorm_sym : ‖1 - ρ‖ = ‖ρ‖ := by
    have hsq : ‖1 - ρ‖ ^ 2 = ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]
      norm_num
    nlinarith only [hsq, norm_nonneg (1 - ρ), norm_nonneg ρ]
  have hexp : Real.exp ((ρ.re - 1) * Real.log y) = 1 / Real.sqrt y := by
    rw [hρ, show (1 / 2 - 1 : ℝ) * Real.log y = -(Real.log y / 2) by ring, Real.exp_neg,
      one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0]
    congr 1
    ring
  rw [x1_eq_laplace hy ρ, norm_mul, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [hexp]
  have hlap := lap_original_bound hL (1 - ρ) hre
  rw [hnorm_sym] at hlap
  calc (1 / Real.sqrt y / ‖ρ‖) *
        ‖∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
          ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ)‖
      ≤ (1 / Real.sqrt y / ‖ρ‖) * ((1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
    _ = (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by ring

private lemma psi_tail_integral_abs_bound {x b : ℝ} (hx : (46909074 : ℝ) ≤ x) (hxb : x ≤ b) :
    |∫ t in x..b, (Chebyshev.psi t - t) * g t| ≤
      0.06 / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le hx1 hxb
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hid := congrArg Complex.re
    (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.main_identity hx3 hxb)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hid
  have hker_eq : (∫ t in x..b, (Chebyshev.psi t - t) * tker t) =
      ∫ t in x..b, (Chebyshev.psi t - t) * g t := rfl
  rw [hker_eq] at hid
  let Ax : ℝ := (1 / Real.sqrt x) * (1 / Real.log x + 1 / (Real.log x) ^ 2)
  let Ab : ℝ := (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2)
  have hAxnn : 0 ≤ Ax := by dsimp [Ax]; positivity
  have hAbnn : 0 ≤ Ab := by dsimp [Ab]; positivity
  let e : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
    XiZetaOrder.zeroEquiv riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      SchoenfeldRH.riemannXi_zero_re_mem
  have htsum_abs : |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re| ≤
      (1 / 20 : ℝ) * (Ax + Ab) := by
    have heq : (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))) =
        ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ)) := by
      rw [← e.tsum_eq]
      refine tsum_congr fun ρ => ?_
      have hord : m (e ρ) = ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) := by
        unfold m
        change ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℕ) : ℂ) = _
        rw [XiZetaOrder.order_eq riemannXi
          (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
          differentiable_riemannXi (ρ : ℂ) (SchoenfeldRH.riemannXi_zero_re_mem ρ.2)]
      rw [hord]
      rfl
    rw [heq]
    let f := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ))
    let u := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
    have hpt : ∀ ρ, ‖f ρ‖ ≤ u ρ := by
      intro ρ
      have hre := SchoenfeldRH.riemannXi_zero_re_of_RH riemannHypothesis ρ.2
      have hxbd := norm_x1_le_of_re_half hx1 hre
      have hbbd := norm_x1_le_of_re_half hb1 hre
      have hdiff : ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖ ≤ (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := by
        calc ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
            ≤ ‖x1 x (ρ : ℂ)‖ + ‖x1 b (ρ : ℂ)‖ := norm_sub_le _ _
          _ ≤ Ax / ‖(ρ : ℂ)‖ ^ 2 + Ab / ‖(ρ : ℂ)‖ ^ 2 := add_le_add hxbd hbbd
          _ = (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := (add_div _ _ _).symm
      dsimp only [f, u]
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
          ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ((Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ = (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    have hu : Summable u := (SchoenfeldRH.summable_zero_inv_norm_sq riemannHypothesis).mul_left _
    have hfn : Summable (fun ρ => ‖f ρ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hu
    calc |(∑' ρ, f ρ).re|
        ≤ ‖∑' ρ, f ρ‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' ρ, ‖f ρ‖ := norm_tsum_le_tsum_norm hfn
      _ ≤ ∑' ρ, u ρ := Summable.tsum_le_tsum hpt hfn hu
      _ = (Ax + Ab) * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := tsum_mul_left
      _ ≤ (Ax + Ab) * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le riemannHypothesis)
            (add_nonneg hAxnn hAbnn)
      _ = (1 / 20 : ℝ) * (Ax + Ab) := mul_comm _ _
  have hE_abs : |(Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf b * (tker b : ℂ) -
      Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf x * (tker x : ℂ) -
      ∫ t in x..b, Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf t *
        (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker' t : ℂ)).re| ≤ 2 * tker x := by
    exact (Complex.abs_re_le_norm _).trans
      (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.norm_E_le hx3 hxb)
  have hgb_le_gx : gker b ≤ gker x := by
    unfold gker
    have h1 : x * Real.log x ≤ b * Real.log b :=
      mul_le_mul hxb (Real.log_le_log hx0 hxb) hLx.le (by linarith)
    exact one_div_le_one_div_of_le (by positivity) h1
  have hlog_abs : |Real.log (2 * Real.pi) * (gker x - gker b)| ≤ 2 * gker x := by
    rw [abs_of_nonneg (mul_nonneg log_two_pi_nonneg (sub_nonneg.mpr hgb_le_gx))]
    calc Real.log (2 * Real.pi) * (gker x - gker b)
        ≤ Real.log (2 * Real.pi) * gker x :=
          mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ gker b by unfold gker; positivity])
            log_two_pi_nonneg
      _ ≤ 2 * gker x := mul_le_mul_of_nonneg_right log_two_pi_le_two (by unfold gker; positivity)
  have hLx_lo : (17.5 : ℝ) ≤ Real.log x := log_46909074_lo hx
  have hsx_lo : (6849 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hgx_eq : gker x = (1 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    unfold gker
    field_simp [hx0.ne', hLx.ne', hsx.ne']
    nlinarith only [Real.sq_sqrt hx0.le]
  have hker_le : 2 * tker x ≤ (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    have h1 : 2 * (Real.log x + 1) ≤ 4 * Real.log x := by linarith
    have h2 : (4 : ℝ) ≤ 0.01 * x := by linarith
    have htarget : (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) = 0.01 / (x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rw [htarget,
      show 2 * ((Real.log x + 1) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))) =
        (2 * (Real.log x + 1)) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * (Real.log x + 1) * (x * Real.log x) ≤ 4 * x * Real.log x ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hLx.le)
      linarith
    have h4 : 4 * x * Real.log x ^ 2 ≤ 0.01 * (x ^ 2 * Real.log x ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
      linarith
    linarith
  have hAx_le : (1 / 20 : ℝ) * Ax + 2 * gker x + 2 * tker x ≤
      0.06 / (Real.sqrt x * Real.log x) := by
    have hAx_eq : (1 / 20 : ℝ) * Ax =
        ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) := by
      dsimp [Ax]
      field_simp [hsx.ne', hLx.ne']
    have h1 : (1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x ≤ 0.06 := by
      have hinvL : 1 / Real.log x ≤ 1 / 17.5 := one_div_le_one_div_of_le (by norm_num) hLx_lo
      have hinvS : 2.01 / Real.sqrt x ≤ 2.01 / 6849 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_lo
      linarith
    rw [hAx_eq, hgx_eq]
    calc ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
          2 * ((1 / Real.sqrt x) / (Real.sqrt x * Real.log x)) + 2 * tker x
        ≤ ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
          2 * ((1 / Real.sqrt x) / (Real.sqrt x * Real.log x)) +
          (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by linarith
      _ = ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) /
            (Real.sqrt x * Real.log x) := by ring
      _ ≤ 0.06 / (Real.sqrt x * Real.log x) := div_le_div_of_nonneg_right h1 (by positivity)
  have htri : |∫ t in x..b, (Chebyshev.psi t - t) * g t| ≤
      |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re| +
        |Real.log (2 * Real.pi) * (gker x - gker b)| +
        |(Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf b * (tker b : ℂ) -
          Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf x * (tker x : ℂ) -
          ∫ t in x..b, Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf t *
            (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker' t : ℂ)).re| := by
    rw [← abs_neg, hid]
    calc |((∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re +
          Real.log (2 * Real.pi) * (gker x - gker b)) +
          (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf b * (tker b : ℂ) -
            Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf x * (tker x : ℂ) -
            ∫ t in x..b, Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf t *
              (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker' t : ℂ)).re|
        ≤ |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re +
            Real.log (2 * Real.pi) * (gker x - gker b)| + _ := abs_add_le _ _
      _ ≤ _ := by
        have hab := abs_add_le (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re (Real.log (2 * Real.pi) * (gker x - gker b))
        linarith only [hab]
  linarith only [htri, htsum_abs, hlog_abs, hE_abs, hAx_le]

end LaplaceTail

-- ============================================================
-- 3. Bounds on psi(t) - theta(t) for t >= 10^10
-- ============================================================

private lemma log_1e10_lo {t : ℝ} (ht : (10 : ℝ) ^ (10 : ℕ) ≤ t) : (23 : ℝ) ≤ Real.log t := by
  have h2 : Real.log ((10 : ℝ) ^ (10 : ℕ)) ≤ Real.log t := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  linarith only [h2, log_ten_bounds.1]

private lemma log_1e10_le : Real.log ((10 : ℝ) ^ (10 : ℕ)) ≤ 23.03 := by
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_ten_bounds.2]

private lemma log_1e5_le : Real.log (100000 : ℝ) ≤ 11.52 := by
  rw [show (100000 : ℝ) = (10 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_ten_bounds.2]

private lemma ge_46M_of_ge_1e10 {t : ℝ} (ht : (10 : ℝ) ^ (10 : ℕ) ≤ t) : (46909074 : ℝ) ≤ t :=
  (by norm_num : (46909074 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans ht

private lemma psi_sub_theta_lower {t : ℝ} (ht : (10 : ℝ) ^ (10 : ℕ) ≤ t) :
    0.965 * Real.sqrt t ≤ Chebyshev.psi t - Chebyshev.theta t := by
  have ht46 : (46909074 : ℝ) ≤ t := ge_46M_of_ge_1e10 ht
  have ht10 : (10000000000 : ℝ) ≤ t := (by norm_num : (10000000000 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans ht
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt : (17.5 : ℝ) ≤ Real.log t := log_46909074_lo ht46
  have hN2 : 2 ≤ ⌊Real.log t / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have : (2 : ℝ) * Real.log 2 ≤ Real.log t := by linarith only [hLt, Real.log_two_lt_d9]
    exact (le_div_iff₀ hlog2).mpr (by simpa using this)
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ n ∈ Finset.Icc 2 ⌊Real.log t / Real.log 2⌋₊, Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]; ring
  have hge_theta : Chebyshev.theta (Real.sqrt t) ≤ Chebyshev.psi t - Chebyshev.theta t := by
    rw [hdiff, Real.sqrt_eq_rpow]
    have hmem : (2 : ℕ) ∈ Finset.Icc 2 ⌊Real.log t / Real.log 2⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, hN2⟩
    have hterm := Finset.single_le_sum (f := fun n : ℕ => Chebyshev.theta (t ^ ((1 : ℝ) / n)))
      (fun n _ => Chebyshev.theta_nonneg _) hmem
    simpa only [Nat.cast_ofNat] using hterm
  set y : ℝ := Real.sqrt t
  have hy_lo : (100000 : ℝ) ≤ y := by
    dsimp only [y]
    rw [Real.le_sqrt (by norm_num) ht0.le]
    linarith
  have hy0 : 0 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hy73 : (73.2 : ℝ) ≤ y := by linarith
  have hsy_lo : (316.2 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hy0.le]
    linarith
  have hsch := (abs_le.mp (schoenfeld_psi_all hy73)).1
  have hlog_sq : (Real.log y) ^ 2 ≤ (11.52 ^ 2 / Real.sqrt 100000) * Real.sqrt y :=
    log_pow_le_sqrt_mul (by norm_num) hy_lo (by norm_num) log_1e5_le (by norm_num)
  have hs1e5 : (316.2 : ℝ) ≤ Real.sqrt 100000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsch_err : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤ 0.0168 * y := by
    have h1 : Real.sqrt y * (Real.log y) ^ 2 ≤ (11.52 ^ 2 / 316.2) * y := by
      calc Real.sqrt y * (Real.log y) ^ 2
          ≤ Real.sqrt y * ((11.52 ^ 2 / Real.sqrt 100000) * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg y)
        _ = (11.52 ^ 2 / Real.sqrt 100000) * (Real.sqrt y * Real.sqrt y) := by ring
        _ = (11.52 ^ 2 / Real.sqrt 100000) * y := by rw [Real.mul_self_sqrt hy0.le]
        _ ≤ (11.52 ^ 2 / 316.2) * y := by
            gcongr
    have hpi : (25.13 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d4]
    calc Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi)
        ≤ ((11.52 ^ 2 / 316.2) * y) / 25.13 :=
          div_le_div₀ (by positivity) h1 (by norm_num) hpi
      _ = (11.52 ^ 2 / 316.2 / 25.13) * y := by ring
      _ ≤ 0.0168 * y := mul_le_mul_of_nonneg_right (by norm_num) hy0.le
  have hsub := (PsiSubTheta.bound hy2).2
  have hterm1 : Real.log 4 * Real.sqrt y ≤ 0.0044 * y := by
    have h1 : Real.sqrt y ≤ y / 316.2 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [hsy_lo, Real.sq_sqrt hy0.le]
    calc Real.log 4 * Real.sqrt y
        ≤ 1.39 * (y / 316.2) := mul_le_mul log_four_le h1 (Real.sqrt_nonneg y) (by norm_num)
      _ = (1.39 / 316.2) * y := by ring
      _ ≤ 0.0044 * y := mul_le_mul_of_nonneg_right (by norm_num) hy0.le
  have hterm2 : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 0.0107 * y := by
    have hly := log_le_log_mul_rpow (x₀ := 100000) (by norm_num) hy_lo (m := 3 / 2)
      (by norm_num) log_1e5_le (by norm_num)
    have h1 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
    rw [h1, Real.div_rpow hy0.le (by norm_num)] at hly
    have h1e5 : (2154 : ℝ) ≤ (100000 : ℝ) ^ (2 / 3 : ℝ) :=
      rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    have hpow : y ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) = y := by
      rw [← Real.rpow_add hy0]; norm_num
    have h2 : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * (11.52 / 2154) * y := by
      calc 2 * y ^ (1 / 3 : ℝ) * Real.log y
          ≤ 2 * y ^ (1 / 3 : ℝ) * (11.52 * (y ^ (2 / 3 : ℝ) / (100000 : ℝ) ^ (2 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hly (by positivity)
        _ = 2 * (11.52 / (100000 : ℝ) ^ (2 / 3 : ℝ)) * (y ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ)) := by ring
        _ = 2 * (11.52 / (100000 : ℝ) ^ (2 / 3 : ℝ)) * y := by rw [hpow]
        _ ≤ 2 * (11.52 / 2154) * y := by gcongr
    have h3 : 2 * (11.52 / 2154 : ℝ) * y ≤ 0.0107 * y :=
      mul_le_mul_of_nonneg_right (by norm_num) hy0.le
    linarith only [h2, h3]
  linarith only [hge_theta, hsch, hsch_err, hsub, hterm1, hterm2, hy0]

private lemma psi_sub_theta_upper_gen {t T₀ L₀ y₀ Ly₀ sy₀ s4 s6 s10 c1 c2 c3 c4 : ℝ}
    (hT₀ : (46909074 : ℝ) ≤ T₀) (ht : T₀ ≤ t)
    (hL₀ : Real.log T₀ ≤ L₀) (hL₀4 : 4 ≤ L₀)
    (hy₀ : 1 ≤ y₀) (hy₀_le : y₀ ≤ Real.sqrt T₀)
    (hLy₀ : Real.log y₀ ≤ Ly₀) (hLy₀4 : 4 ≤ Ly₀)
    (hsy₀ : 0 < sy₀) (hsy₀_le : sy₀ ≤ Real.sqrt y₀)
    (hs4 : 0 < s4) (hs4_le : s4 ≤ T₀ ^ (1 / 4 : ℝ))
    (hs6 : 0 < s6) (hs6_le : s6 ≤ T₀ ^ (1 / 6 : ℝ))
    (hs10 : 0 < s10) (hs10_le : s10 ≤ T₀ ^ (3 / 10 : ℝ))
    (hc1 : Ly₀ ^ 2 / sy₀ / 25.13 ≤ c1)
    (hc2 : 1.39 / s6 ≤ c2)
    (hc3 : 1.39 / s4 ≤ c3)
    (hc4 : 2 * L₀ / s10 ≤ c4) :
    Chebyshev.psi t - Chebyshev.theta t ≤ (1 + c1 + c2 + c3 + c4) * Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hT₀0 : 0 < T₀ := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hLt : (17.5 : ℝ) ≤ Real.log t := log_46909074_lo (hT₀.trans ht)
  have hN4 : 4 ≤ N := by
    rw [Nat.le_floor_iff (by positivity)]
    have : (4 : ℝ) * Real.log 2 ≤ Real.log t := by linarith only [hLt, Real.log_two_lt_d9]
    exact (le_div_iff₀ hlog2).mpr (by simpa using this)
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]; ring
  have hsplit : (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))) =
      Chebyshev.theta (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) +
        Chebyshev.theta (t ^ (1 / 4 : ℝ)) +
        ∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (t ^ ((1 : ℝ) / n))
    have h2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h3 : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h4 : Finset.Icc 4 N = insert 4 (Finset.Icc 5 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn2 : (2 : ℕ) ∉ Finset.Icc 3 N := by simp
    have hn3 : (3 : ℕ) ∉ Finset.Icc 4 N := by simp
    have hn4 : (4 : ℕ) ∉ Finset.Icc 5 N := by simp
    have e2 : f 2 = Chebyshev.theta (Real.sqrt t) := by
      dsimp only [f]; rw [Real.sqrt_eq_rpow]; simp only [Nat.cast_ofNat]
    have e3 : f 3 = Chebyshev.theta (t ^ (1 / 3 : ℝ)) := by
      dsimp only [f]; simp only [Nat.cast_ofNat]
    have e4 : f 4 = Chebyshev.theta (t ^ (1 / 4 : ℝ)) := by
      dsimp only [f]; simp only [Nat.cast_ofNat]
    change ∑ n ∈ Finset.Icc 2 N, f n = _ + ∑ n ∈ Finset.Icc 5 N, f n
    rw [h2, Finset.sum_insert hn2, h3, Finset.sum_insert hn3, h4, Finset.sum_insert hn4,
      e2, e3, e4]
    ring
  -- Part 1: theta(sqrt t) <= psi(sqrt t) <= (1 + c1) * sqrt t
  set y : ℝ := Real.sqrt t
  have hy_ge : y₀ ≤ y := hy₀_le.trans (Real.sqrt_le_sqrt ht)
  have hy0 : 0 < y := by linarith
  have hy73 : (73.2 : ℝ) ≤ y := by
    have : (6849 : ℝ) ≤ y := by
      dsimp only [y]; rw [Real.le_sqrt (by norm_num) ht0.le]; linarith
    linarith
  have hpart1 : Chebyshev.theta y ≤ (1 + c1) * y := by
    have h1 : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
    have h2 := (abs_le.mp (schoenfeld_psi_all hy73)).2
    have hlog_sq : (Real.log y) ^ 2 ≤ (Ly₀ ^ 2 / Real.sqrt y₀) * Real.sqrt y :=
      log_pow_le_sqrt_mul hy₀ hy_ge (by norm_num) hLy₀ (by norm_num; linarith)
    have hpi : (25.13 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d4]
    have herr : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤ c1 * y := by
      have ha : Real.sqrt y * (Real.log y) ^ 2 ≤ (Ly₀ ^ 2 / sy₀) * y := by
        calc Real.sqrt y * (Real.log y) ^ 2
            ≤ Real.sqrt y * ((Ly₀ ^ 2 / Real.sqrt y₀) * Real.sqrt y) :=
              mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg y)
          _ = (Ly₀ ^ 2 / Real.sqrt y₀) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = (Ly₀ ^ 2 / Real.sqrt y₀) * y := by rw [Real.mul_self_sqrt hy0.le]
          _ ≤ (Ly₀ ^ 2 / sy₀) * y := by gcongr
      calc Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi)
          ≤ ((Ly₀ ^ 2 / sy₀) * y) / 25.13 := div_le_div₀ (by positivity) ha (by norm_num) hpi
        _ = (Ly₀ ^ 2 / sy₀ / 25.13) * y := by ring
        _ ≤ c1 * y := mul_le_mul_of_nonneg_right hc1 hy0.le
    linarith only [h1, h2, herr]
  -- Part 2: theta(t^(1/3)) <= c2 * sqrt t
  have hpart2 : Chebyshev.theta (t ^ (1 / 3 : ℝ)) ≤ c2 * y := by
    have h1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le (1 / 3 : ℝ))
    have ht6 : s6 ≤ t ^ (1 / 6 : ℝ) := hs6_le.trans (Real.rpow_le_rpow hT₀0.le ht (by norm_num))
    have hprod : t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) = y := by
      dsimp only [y]; rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
    have h2 : t ^ (1 / 3 : ℝ) ≤ y / s6 := by
      rw [le_div_iff₀ hs6]
      calc t ^ (1 / 3 : ℝ) * s6 ≤ t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left ht6 (Real.rpow_nonneg ht0.le _)
        _ = y := hprod
    calc Chebyshev.theta (t ^ (1 / 3 : ℝ))
        ≤ Real.log 4 * t ^ (1 / 3 : ℝ) := h1
      _ ≤ 1.39 * (y / s6) := mul_le_mul log_four_le h2 (Real.rpow_nonneg ht0.le _) (by norm_num)
      _ = (1.39 / s6) * y := by ring
      _ ≤ c2 * y := mul_le_mul_of_nonneg_right hc2 hy0.le
  -- Part 3: theta(t^(1/4)) <= c3 * sqrt t
  have hpart3 : Chebyshev.theta (t ^ (1 / 4 : ℝ)) ≤ c3 * y := by
    have h1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le (1 / 4 : ℝ))
    have ht4 : s4 ≤ t ^ (1 / 4 : ℝ) := hs4_le.trans (Real.rpow_le_rpow hT₀0.le ht (by norm_num))
    have hprod : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = y := by
      dsimp only [y]; rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
    have h2 : t ^ (1 / 4 : ℝ) ≤ y / s4 := by
      rw [le_div_iff₀ hs4]
      calc t ^ (1 / 4 : ℝ) * s4 ≤ t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left ht4 (Real.rpow_nonneg ht0.le _)
        _ = y := hprod
    calc Chebyshev.theta (t ^ (1 / 4 : ℝ))
        ≤ Real.log 4 * t ^ (1 / 4 : ℝ) := h1
      _ ≤ 1.39 * (y / s4) := mul_le_mul log_four_le h2 (Real.rpow_nonneg ht0.le _) (by norm_num)
      _ = (1.39 / s4) * y := by ring
      _ ≤ c3 * y := mul_le_mul_of_nonneg_right hc3 hy0.le
  -- Part 4: sum_{n=5}^N theta(t^(1/n)) <= c4 * sqrt t
  have hpart4 : (∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))) ≤ c4 * y := by
    have hterm : ∀ n ∈ Finset.Icc 5 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤
        Real.log 4 * t ^ (1 / 5 : ℝ) := by
      intro n hn
      have hn5 : (5 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hn5r
      calc Chebyshev.theta (t ^ ((1 : ℝ) / n))
          ≤ Real.log 4 * t ^ ((1 : ℝ) / n) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
        _ ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by
            have h1t : (1 : ℝ) ≤ t := by linarith
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1t hexp)
              (Real.log_nonneg (by norm_num))
    have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le (by positivity)
    have hcard : ((Finset.Icc 5 N).card : ℝ) ≤ Real.log t / Real.log 2 := by
      rw [Nat.card_Icc]
      have : ((N + 1 - 5 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 5 ≤ N)
      linarith
    have hsum : (∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))) ≤
        2 * t ^ (1 / 5 : ℝ) * Real.log t := by
      calc (∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)))
          ≤ ∑ _n ∈ Finset.Icc 5 N, Real.log 4 * t ^ (1 / 5 : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 5 N).card : ℝ) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log t / Real.log 2) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by
            gcongr
        _ = 2 * t ^ (1 / 5 : ℝ) * Real.log t := by
            rw [hlog4]; field_simp [hlog2.ne']
    have hlogt := log_le_log_mul_rpow hT₀0 ht (m := 10 / 3) (by norm_num) hL₀ (by linarith)
    have h103 : (1 : ℝ) / (10 / 3 : ℝ) = 3 / 10 := by norm_num
    rw [h103, Real.div_rpow ht0.le hT₀0.le] at hlogt
    have hq : t ^ (1 / 5 : ℝ) * t ^ (3 / 10 : ℝ) = y := by
      dsimp only [y]; rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
    calc (∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)))
        ≤ 2 * t ^ (1 / 5 : ℝ) * Real.log t := hsum
      _ ≤ 2 * t ^ (1 / 5 : ℝ) * (L₀ * (t ^ (3 / 10 : ℝ) / T₀ ^ (3 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlogt (by positivity)
      _ = (2 * L₀ / T₀ ^ (3 / 10 : ℝ)) * (t ^ (1 / 5 : ℝ) * t ^ (3 / 10 : ℝ)) := by ring
      _ = (2 * L₀ / T₀ ^ (3 / 10 : ℝ)) * y := by rw [hq]
      _ ≤ (2 * L₀ / s10) * y := by gcongr
      _ ≤ c4 * y := mul_le_mul_of_nonneg_right hc4 hy0.le
  rw [hdiff, hsplit]
  linarith only [hpart1, hpart2, hpart3, hpart4]

private lemma psi_sub_theta_upper {t : ℝ} (ht : (10 : ℝ) ^ (10 : ℕ) ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 1.10 * Real.sqrt t := by
  have h1 := psi_sub_theta_upper_gen (T₀ := (10 : ℝ) ^ (10 : ℕ)) (L₀ := 23.03)
    (y₀ := (10 : ℝ) ^ (5 : ℕ)) (Ly₀ := 11.52) (sy₀ := 316.2) (s4 := 316.2) (s6 := 46.4)
    (s10 := 1000) (c1 := 0.0168) (c2 := 0.03) (c3 := 0.0044) (c4 := 0.0461)
    (by norm_num) ht log_1e10_le
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hst := Real.sqrt_nonneg t
  nlinarith only [h1, hst]

private lemma psi_sub_theta_upper_1e12 {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 1.04 * Real.sqrt t := by
  have h1 := psi_sub_theta_upper_gen (T₀ := (10 : ℝ) ^ (12 : ℕ)) (L₀ := 27.64)
    (y₀ := (10 : ℝ) ^ (6 : ℕ)) (Ly₀ := 13.82) (sy₀ := 1000) (s4 := 1000) (s6 := 100)
    (s10 := 3981) (c1 := 0.0077) (c2 := 0.0139) (c3 := 0.0014) (c4 := 0.0139)
    (by norm_num) ht
    (by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hst := Real.sqrt_nonneg t
  nlinarith only [h1, hst]

-- ============================================================
-- 4. FTC bounds on the integral of sqrt(t) * g(t) and the Abel error
-- ============================================================

private lemma hasDerivAt_F {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => -(2 / (Real.sqrt u * Real.log u)))
      ((Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hd1 : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht0.ne'
  have hd2 : HasDerivAt (fun u : ℝ => Real.log u) (t⁻¹) t := Real.hasDerivAt_log ht0.ne'
  have hd3 := hd1.mul hd2
  have hne : Real.sqrt t * Real.log t ≠ 0 := mul_ne_zero hs.ne' hL.ne'
  have hd4 := ((hasDerivAt_const t (2 : ℝ)).div hd3 hne).neg
  convert hd4 using 1
  simp only [Pi.mul_apply]
  field_simp [ht0.ne', hL.ne', hs.ne']
  rw [Real.sq_sqrt ht0.le]
  ring

private lemma integral_sqrt_g_bounds {x b : ℝ} (hx : (10 : ℝ) ^ (10 : ℕ) ≤ x) (hxb : x ≤ b) :
    (48 / 25 : ℝ) * (1 / (Real.sqrt x * Real.log x) - 1 / (Real.sqrt b * Real.log b)) ≤
        (∫ t in x..b, Real.sqrt t * g t) ∧
      (∫ t in x..b, Real.sqrt t * g t) ≤
        2 / (Real.sqrt x * Real.log x) - 2 / (Real.sqrt b * Real.log b) := by
  have hx46 : (46909074 : ℝ) ≤ x := ge_46M_of_ge_1e10 hx
  have hx2 : 2 ≤ x := by linarith
  have hFcont : ContinuousOn
      (fun t : ℝ => (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) (Set.Icc x b) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hL : 0 < Real.log t := Real.log_pos ht1
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    exact (((Real.continuousAt_log ht0.ne').add continuousAt_const).div
      ((continuousAt_id.mul (Real.continuous_sqrt.continuousAt)).mul
        ((Real.continuousAt_log ht0.ne').pow 2))
      (mul_ne_zero (mul_ne_zero ht0.ne' hs.ne') (pow_ne_zero 2 hL.ne'))).continuousWithinAt
  have hFint : IntervalIntegrable
      (fun t : ℝ => (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) volume x b :=
    hFcont.intervalIntegrable_of_Icc hxb
  have hFval : (∫ t in x..b, (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) =
      2 / (Real.sqrt x * Real.log x) - 2 / (Real.sqrt b * Real.log b) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => -(2 / (Real.sqrt u * Real.log u)))
      (fun t ht => by
        rw [Set.uIcc_of_le hxb] at ht
        exact hasDerivAt_F (by linarith [ht.1])) hFint
    linarith only [h]
  have hGint : IntervalIntegrable (fun t : ℝ => Real.sqrt t * g t) volume x b :=
    (Real.continuous_sqrt.continuousOn.mul (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb
  have hpt : ∀ t ∈ Set.Icc x b,
      (24 / 25 : ℝ) * ((Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) ≤
        Real.sqrt t * g t ∧
      Real.sqrt t * g t ≤ (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hLt : (23 : ℝ) ≤ Real.log t := log_1e10_lo (hx.trans ht.1)
    have hL : 0 < Real.log t := by linarith
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have heq : Real.sqrt t * g t =
        (Real.log t + 1) / (t * Real.sqrt t * (Real.log t) ^ 2) := by
      unfold g
      field_simp [ht0.ne', hL.ne', hs.ne']
      nlinarith only [Real.sq_sqrt ht0.le]
    rw [heq]
    constructor
    · rw [show (24 / 25 : ℝ) * ((Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) =
          ((24 / 25 : ℝ) * (Real.log t + 2)) / (t * Real.sqrt t * (Real.log t) ^ 2) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have h1 := intervalIntegral.integral_mono_on hxb (hFint.const_mul (24 / 25 : ℝ)) hGint
      (fun t ht => (hpt t ht).1)
    rw [intervalIntegral.integral_const_mul, hFval] at h1
    have heq : (24 / 25 : ℝ) * (2 / (Real.sqrt x * Real.log x) - 2 / (Real.sqrt b * Real.log b)) =
        (48 / 25 : ℝ) * (1 / (Real.sqrt x * Real.log x) - 1 / (Real.sqrt b * Real.log b)) := by ring
    linarith only [h1, heq]
  · have h2 := intervalIntegral.integral_mono_on hxb hGint hFint (fun t ht => (hpt t ht).2)
    rwa [hFval] at h2

private lemma abel_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p b - Mertens.E₂p a =
      (Chebyshev.theta b - b) * w b - (Chebyshev.theta a - a) * w a +
        ∫ t in a..b, (Chebyshev.theta t - t) * g t := by
  have hθeq : GoldbachMertensSum.theta = Chebyshev.theta :=
    funext PsiSubTheta.theta_sum_eq_chebyshev
  have hdiff : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeSum b - primeSum a := by
    unfold primeSum
    have heq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
      (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [heq, Finset.sum_union hd]
    ring
  have hs := GoldbachMertensSum.abel_reciprocal_sum ha hab
  rw [hθeq, hdiff] at hs
  have hB := GoldbachMertensSmooth.baseline ha hab
  change b * w b - a * w a + (∫ t in a..b, t * g t) =
    Real.log (Real.log b) - Real.log (Real.log a) at hB
  have hθ := GoldbachMertensSum.theta_mul_g_integrable ha hab
  rw [hθeq] at hθ
  have ht := GoldbachMertensSmooth.baseline_integrable ha hab
  change IntervalIntegrable (fun t => t * g t) volume a b at ht
  have hI := intervalIntegral.integral_sub hθ ht
  change primeSum b - Real.log (Real.log b) - Mertens.M -
    (primeSum a - Real.log (Real.log a) - Mertens.M) = _
  simp only [sub_mul, hI]
  linarith only [hs, hB]

private lemma tendsto_theta_boundary :
    Tendsto (fun b : ℝ => (Chebyshev.theta b - b) * w b) atTop (𝓝 0) := by
  have hzero : Tendsto (fun b : ℝ => (10 : ℝ) / b ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun b : ℝ => b ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop hp
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (8 : ℕ))] with b hb
  have hb0 : 0 < b := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hb1 : 1 < b := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hb2 : 2 ≤ b := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hb73 : (73.2 : ℝ) ≤ b := (by norm_num : (73.2 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hLb1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr
    (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsch := schoenfeld_psi_all hb73
  have hsub := PsiSubTheta.bound hb2
  have hlog6 : Real.log b ≤ 6 * b ^ (1 / 6 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 6)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hlog4 : Real.log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 4)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hpp : Chebyshev.psi b - Chebyshev.theta b ≤ 14 * Real.sqrt b := by
    have h1 : Real.log 4 * Real.sqrt b ≤ 2 * Real.sqrt b :=
      mul_le_mul_of_nonneg_right (log_four_le.trans (by norm_num)) hsb.le
    have h2 : 2 * b ^ (1 / 3 : ℝ) * Real.log b ≤ 2 * b ^ (1 / 3 : ℝ) * (6 * b ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    have h3 : b ^ (1 / 3 : ℝ) * b ^ (1 / 6 : ℝ) = Real.sqrt b := by
      rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
      norm_num
    linarith only [hsub.2, h1, h2, h3]
  have hθ_abs : |Chebyshev.theta b - b| ≤
      Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b := by
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    have hpsi24 : |Chebyshev.psi b - b| ≤ Real.sqrt b * (Real.log b) ^ 2 / 24 :=
      hsch.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi)
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hpsi24
    constructor <;> linarith only [hl, hu, hpp, hsub.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w b by unfold w; positivity)]
  have hq : b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) = Real.sqrt b := by
    rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
    norm_num
  have h1 : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b ≤
      10 / b ^ (1 / 4 : ℝ) := by
    have hw_rew : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b =
        Real.log b / (24 * Real.sqrt b) + 14 / (Real.sqrt b * Real.log b) := by
      unfold w
      field_simp [hb0.ne', hLb.ne', hsb.ne']
      nlinarith only [Real.sq_sqrt hb0.le]
    rw [hw_rew]
    have ht1 : Real.log b / (24 * Real.sqrt b) ≤ 1 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      nlinarith only [hlog4, hq, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
    have hb4_le : (100 : ℝ) ≤ b ^ (1 / 4 : ℝ) :=
      rpow_lb (by positivity) hb (by norm_num) (by norm_num) (by norm_num)
    have ht2 : 14 / (Real.sqrt b * Real.log b) ≤ 9 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      have hs1 : Real.sqrt b ≤ Real.sqrt b * Real.log b :=
        le_mul_of_one_le_right hsb.le hLb1
      have h9 : 14 * b ^ (1 / 4 : ℝ) ≤ 9 * Real.sqrt b := by
        nlinarith only [hq, hb4_le, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
      nlinarith only [h9, hs1]
    have h10 : (1 : ℝ) / b ^ (1 / 4 : ℝ) + 9 / b ^ (1 / 4 : ℝ) = 10 / b ^ (1 / 4 : ℝ) := by ring
    linarith only [ht1, ht2, h10]
  exact (mul_le_mul_of_nonneg_right hθ_abs (by unfold w; positivity)).trans h1

private lemma tendsto_zero_tail_b :
    Tendsto (fun b : ℝ => (1 / 20 : ℝ) * (1 / Real.sqrt b) *
      (1 / Real.log b + 1 / (Real.log b) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun b : ℝ => 1 / (Real.log b) ^ 2) atTop (𝓝 0) := by
    have := h2.mul h2
    simp only [mul_zero] at this
    refine this.congr fun b => by ring
  have h := ((tendsto_const_nhds (x := (1 / 20 : ℝ))).mul h1).mul (h2.add h3)
  simpa using h

private lemma tendsto_inv_sqrt_log :
    Tendsto (fun b : ℝ => 1 / (Real.sqrt b * Real.log b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := h1.mul h2
  simp only [mul_zero] at h
  refine h.congr fun b => by ring

-- ============================================================
-- 5. Two-sided bounds for E2p on x >= 10^10 from a one-sided psi bound at the point x
-- ============================================================

private lemma sqrt_mul_w {x : ℝ} (hx : 1 < x) :
    Real.sqrt x * w x = 1 / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  unfold w
  rw [mul_one_div, div_eq_div_iff (mul_pos hx0 hLx).ne' (mul_pos hsx hLx).ne', one_mul,
    ← mul_assoc, hsq]

private lemma const_sqrt_mul_w {x : ℝ} (hx : 1 < x) (c : ℝ) :
    (c * Real.sqrt x) * w x = c / (Real.sqrt x * Real.log x) := by
  rw [mul_assoc, sqrt_mul_w hx, mul_one_div]

private lemma w_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ w x := by
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx
  unfold w
  positivity

private lemma g_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g t := by
  have hL : 0 < Real.log t := Real.log_pos ht
  unfold g
  positivity

private lemma integral_decomp {x b : ℝ} (hx2 : 2 ≤ x) (hxb : x ≤ b) :
    IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b ∧
    -(∫ t in x..b, (Chebyshev.theta t - t) * g t) =
      -(∫ t in x..b, (Chebyshev.psi t - t) * g t) +
        ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn
      (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn
      (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
  have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
    (continuousOn_id.mul (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb
  have hIsub : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t)
      volume x b := by simpa [sub_mul] using hIψ.sub hIθ
  refine ⟨hIsub, ?_⟩
  have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
    simpa [sub_mul] using hIψ.sub hIt
  have hL2 : IntervalIntegrable (fun t => (Chebyshev.theta t - t) * g t) volume x b := by
    simpa [sub_mul] using hIθ.sub hIt
  have h1 := intervalIntegral.integral_sub hL1 hL2
  have h2 : (∫ t in x..b, ((Chebyshev.psi t - t) * g t - (Chebyshev.theta t - t) * g t)) =
      ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t :=
    intervalIntegral.integral_congr fun t _ => by ring
  linarith only [h1, h2]

/-- If `x - theta x ≤ c * sqrt x` at a point `x ≥ 10^10` then
`E₂p x ≥ -(c - 1.7928) / (sqrt x * log x)`. -/
theorem E2p_lower_theta {x c : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hth : x - Chebyshev.theta x ≤ c * Real.sqrt x) :
    -((c - 1.7928) / (Real.sqrt x * Real.log x)) ≤ Mertens.E₂p x := by
  have hlo : (46909074 : ℝ) ≤ x := ge_46M_of_ge_1e10 hlo10
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have htend : Tendsto (fun b : ℝ =>
      Mertens.E₂p b - (Chebyshev.theta b - b) * w b -
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) -
        (0.965 * (48 / 25 : ℝ)) * (1 / (Real.sqrt b * Real.log b)) -
        (c - 1.7928) / (Real.sqrt x * Real.log x)) atTop
      (𝓝 (-((c - 1.7928) / (Real.sqrt x * Real.log x)))) := by
    have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
    have h0 := (((hE.sub tendsto_theta_boundary).sub tendsto_zero_tail_b).sub
      (tendsto_inv_sqrt_log.const_mul (0.965 * (48 / 25 : ℝ)))).sub
      (tendsto_const_nhds (x := (c - 1.7928) / (Real.sqrt x * Real.log x)))
    simpa using h0
  apply le_of_tendsto htend
  filter_upwards [eventually_ge_atTop x] with b hxb
  have hA := abel_error hx2 hxb
  obtain ⟨hIsub, hdecomp⟩ := integral_decomp hx2 hxb
  have hIsq : IntervalIntegrable (fun t => (0.965 : ℝ) * (Real.sqrt t * g t)) volume x b :=
    ((Real.continuous_sqrt.continuousOn.mul
      (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb).const_mul _
  have hsub_int : (0.965 * (48 / 25 : ℝ)) *
        (1 / (Real.sqrt x * Real.log x) - 1 / (Real.sqrt b * Real.log b)) ≤
      ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
    have hmono := intervalIntegral.integral_mono_on hxb hIsq hIsub (fun t ht => by
      have hg : 0 ≤ g t := g_nonneg (by linarith [ht.1])
      have hpt := psi_sub_theta_lower (hlo10.trans ht.1)
      have hm := mul_le_mul_of_nonneg_right hpt hg
      linarith only [hm])
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsg := (integral_sqrt_g_bounds hlo10 hxb).1
    have hmul := mul_le_mul_of_nonneg_left hsg (by norm_num : (0 : ℝ) ≤ 0.965)
    linarith only [hmono, hmul]
  have hth_x : -(c * Real.sqrt x) ≤ Chebyshev.theta x - x := by linarith only [hth]
  have htail := (abs_le.mp (psi_tail_integral_abs_bound hlo hxb)).2
  have hwx : -(c / (Real.sqrt x * Real.log x)) ≤ (Chebyshev.theta x - x) * w x := by
    have hm := mul_le_mul_of_nonneg_right hth_x (w_nonneg hx1)
    have heq : (-(c * Real.sqrt x)) * w x = -(c / (Real.sqrt x * Real.log x)) := by
      rw [neg_mul, const_sqrt_mul_w hx1]
    linarith only [hm, heq]
  have hC : -(c / (Real.sqrt x * Real.log x)) +
      (0.965 * (48 / 25 : ℝ)) * (1 / (Real.sqrt x * Real.log x)) -
      0.06 / (Real.sqrt x * Real.log x) = -((c - 1.7928) / (Real.sqrt x * Real.log x)) := by
    ring
  linarith only [hA, hdecomp, hsub_int, htail, hwx, hC]

/-- If `theta x - x ≤ c * sqrt x` at a point `x ≥ 10^10` then
`E₂p x ≤ (c + 2.26) / (sqrt x * log x)`. -/
theorem E2p_upper_theta {x c : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hth : Chebyshev.theta x - x ≤ c * Real.sqrt x) :
    Mertens.E₂p x ≤ (c + 2.26) / (Real.sqrt x * Real.log x) := by
  have hlo : (46909074 : ℝ) ≤ x := ge_46M_of_ge_1e10 hlo10
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have htend : Tendsto (fun b : ℝ =>
      Mertens.E₂p b - (Chebyshev.theta b - b) * w b +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) -
        (1.10 * 2 : ℝ) * (1 / (Real.sqrt b * Real.log b)) +
        (c + 2.26) / (Real.sqrt x * Real.log x)) atTop
      (𝓝 ((c + 2.26) / (Real.sqrt x * Real.log x))) := by
    have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
    have h0 := (((hE.sub tendsto_theta_boundary).add tendsto_zero_tail_b).sub
      (tendsto_inv_sqrt_log.const_mul (1.10 * 2 : ℝ))).add
      (tendsto_const_nhds (x := (c + 2.26) / (Real.sqrt x * Real.log x)))
    simpa using h0
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop x] with b hxb
  have hA := abel_error hx2 hxb
  obtain ⟨hIsub, hdecomp⟩ := integral_decomp hx2 hxb
  have hIsq : IntervalIntegrable (fun t => (1.10 : ℝ) * (Real.sqrt t * g t)) volume x b :=
    ((Real.continuous_sqrt.continuousOn.mul
      (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb).const_mul _
  have hsub_int : (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) ≤
      (1.10 : ℝ) * (2 / (Real.sqrt x * Real.log x) - 2 / (Real.sqrt b * Real.log b)) := by
    have hmono := intervalIntegral.integral_mono_on hxb hIsub hIsq (fun t ht => by
      have hg : 0 ≤ g t := g_nonneg (by linarith [ht.1])
      have hpt := psi_sub_theta_upper (hlo10.trans ht.1)
      have hm := mul_le_mul_of_nonneg_right hpt hg
      linarith only [hm])
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsg := (integral_sqrt_g_bounds hlo10 hxb).2
    have hmul := mul_le_mul_of_nonneg_left hsg (by norm_num : (0 : ℝ) ≤ 1.10)
    linarith only [hmono, hmul]
  have htail := (abs_le.mp (psi_tail_integral_abs_bound hlo hxb)).1
  have hwx : (Chebyshev.theta x - x) * w x ≤ c / (Real.sqrt x * Real.log x) := by
    have hm := mul_le_mul_of_nonneg_right hth (w_nonneg hx1)
    rw [const_sqrt_mul_w hx1] at hm
    exact hm
  have hC : c / (Real.sqrt x * Real.log x) +
      0.06 / (Real.sqrt x * Real.log x) + (1.10 : ℝ) * (2 / (Real.sqrt x * Real.log x)) =
      (c + 2.26) / (Real.sqrt x * Real.log x) := by
    ring
  have hB : (1.10 : ℝ) * (2 / (Real.sqrt b * Real.log b)) =
      (1.10 * 2 : ℝ) * (1 / (Real.sqrt b * Real.log b)) := by ring
  linarith only [hA, hdecomp, hsub_int, htail, hwx, hC, hB]

/-- If `x - psi x ≤ a * sqrt x` at a point `x ≥ 10^10` then
`E₂p x ≥ -(a - 0.6928) / (sqrt x * log x)`. -/
theorem E2p_lower_gen {x a : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hpsi : x - Chebyshev.psi x ≤ a * Real.sqrt x) :
    -((a - 0.6928) / (Real.sqrt x * Real.log x)) ≤ Mertens.E₂p x := by
  have hsub := psi_sub_theta_upper hlo10
  have hth : x - Chebyshev.theta x ≤ (a + 1.10) * Real.sqrt x := by linarith only [hpsi, hsub]
  have h := E2p_lower_theta hlo10 hth
  have heq : (a + 1.10 - 1.7928) / (Real.sqrt x * Real.log x) =
      (a - 0.6928) / (Real.sqrt x * Real.log x) := by ring
  linarith only [h, heq]

/-- If `psi x - x ≤ a * sqrt x` at a point `x ≥ 10^10` then
`E₂p x ≤ (a + 1.295) / (sqrt x * log x)`. -/
theorem E2p_upper_gen {x a : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hpsi : Chebyshev.psi x - x ≤ a * Real.sqrt x) :
    Mertens.E₂p x ≤ (a + 1.295) / (Real.sqrt x * Real.log x) := by
  have hsub := psi_sub_theta_lower hlo10
  have hth : Chebyshev.theta x - x ≤ (a - 0.965) * Real.sqrt x := by linarith only [hpsi, hsub]
  have h := E2p_upper_theta hlo10 hth
  have heq : (a - 0.965 + 2.26) / (Real.sqrt x * Real.log x) =
      (a + 1.295) / (Real.sqrt x * Real.log x) := by ring
  linarith only [h, heq]

-- ============================================================
-- 6. From E2p to the strict prime sum
-- ============================================================

theorem strict_lower_of_E2p {x C : ℝ} (hx1 : 1 < x)
    (hE : -(C / (Real.sqrt x * Real.log x)) ≤ Mertens.E₂p x)
    (hC : C / Real.sqrt x + Real.log x / x ≤ 2964e-9) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ strictSum x := by
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hend := (strict_endpoints x hx0).2
  have hE' : Mertens.E₂p x = primeSum x - Real.log (Real.log x) - Mertens.M := rfl
  rw [constant_eq]
  have hcmp : C / (Real.sqrt x * Real.log x) + 1 / x ≤ 2964e-9 / Real.log x := by
    have h1 : C / (Real.sqrt x * Real.log x) = (C / Real.sqrt x) / Real.log x := by
      rw [div_div]
    have h2 : 1 / x = (Real.log x / x) / Real.log x := by
      field_simp [hx0.ne', hLx.ne']
    rw [h1, h2, ← add_div]
    exact div_le_div_of_nonneg_right hC hLx.le
  linarith only [hE, hend, hE', hcmp]

theorem strict_upper_of_E2p {x C : ℝ} (hx1 : 1 < x)
    (hE : Mertens.E₂p x ≤ C / (Real.sqrt x * Real.log x))
    (hC : C / Real.sqrt x ≤ 6836e-9) :
    strictSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hend := (strict_endpoints x hx0).1
  have hE' : Mertens.E₂p x = primeSum x - Real.log (Real.log x) - Mertens.M := rfl
  rw [constant_eq]
  have hcmp : C / (Real.sqrt x * Real.log x) ≤ 6836e-9 / Real.log x := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hC hLx.le
  linarith only [hE, hend, hE', hcmp]

theorem prime_upper_of_E2p {x C : ℝ} (hx1 : 1 < x)
    (hE : Mertens.E₂p x ≤ C / (Real.sqrt x * Real.log x))
    (hC : C / Real.sqrt x ≤ 6836e-9) :
    primeSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hE' : Mertens.E₂p x = primeSum x - Real.log (Real.log x) - Mertens.M := rfl
  rw [constant_eq]
  have hcmp : C / (Real.sqrt x * Real.log x) ≤ 6836e-9 / Real.log x := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hC hLx.le
  linarith only [hE, hE', hcmp]

theorem range_succ_filter_prime_eq_Ioc (n : ℕ) :
    (Finset.range (n + 1)).filter Nat.Prime = (Finset.Ioc 0 n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨by omega, hp⟩

theorem primeSum_natCast (n : ℕ) :
    primeSum (n : ℝ) = ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  unfold primeSum
  rw [Nat.floor_natCast, range_succ_filter_prime_eq_Ioc]

theorem strictSum_natCast (n : ℕ) :
    strictSum (n : ℝ) = ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  unfold strictSum
  rw [Nat.ceil_natCast]

/-- Pointwise lower form for `x ≥ 10^10`: any constant `a ≤ 0.98` in `x - psi x ≤ a * sqrt x`. -/
theorem strict_lower_mid {x a : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x) (ha : a ≤ 0.98)
    (hpsi : x - Chebyshev.psi x ≤ a * Real.sqrt x) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ strictSum x := by
  have hx10 : (10000000000 : ℝ) ≤ x :=
    (by norm_num : (10000000000 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans hlo10
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  refine strict_lower_of_E2p hx1 (E2p_lower_gen hlo10 hpsi) ?_
  have hs_lo : (100000 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hlog : Real.log x ≤ (23.03 / 100000) * Real.sqrt x := by
    have h := log_pow_le_sqrt_mul (x₀ := (10 : ℝ) ^ (10 : ℕ)) (by norm_num) hlo10 (k := 1)
      (by norm_num) log_1e10_le (by norm_num)
    have hs : (100000 : ℝ) ≤ Real.sqrt ((10 : ℝ) ^ (10 : ℕ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    rw [pow_one, pow_one] at h
    calc Real.log x ≤ (23.03 / Real.sqrt ((10 : ℝ) ^ (10 : ℕ))) * Real.sqrt x := h
      _ ≤ (23.03 / 100000) * Real.sqrt x := by gcongr
  have h3 : (a - 0.6928) / Real.sqrt x ≤ 0.2872 / 100000 :=
    (div_le_div_of_nonneg_right (by linarith only [ha]) hsx.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo)
  have h4 : Real.log x / x ≤ 23.03 / 100000 / 100000 := by
    rw [div_le_iff₀ hx0]
    have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
    have h5 : (100000 : ℝ) * Real.sqrt x ≤ x := by
      nlinarith only [hxs, hs_lo, hsx]
    nlinarith only [hlog, h5]
  have h6 : (0.2872 / 100000 + 23.03 / 100000 / 100000 : ℝ) ≤ 2964e-9 := by norm_num
  linarith only [h3, h4, h6]

/-- Pointwise lower form for `x ≥ 10^10` with the constant 0.94. -/
theorem strict_lower_pt {x : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hpsi : x - Chebyshev.psi x ≤ 0.94 * Real.sqrt x) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ strictSum x :=
  strict_lower_mid hlo10 (by norm_num) hpsi

private lemma tail_basics {x : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    (10 : ℝ) ^ (10 : ℕ) ≤ x ∧ 1 < x ∧ (1000000 : ℝ) ≤ Real.sqrt x ∧
      Real.log x / x ≤ 27.64 / 1000000 / 1000000 := by
  have hx12 : (1000000000000 : ℝ) ≤ x :=
    (by norm_num : (1000000000000 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ)).trans hlo12
  have hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x :=
    (by norm_num : (10 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (12 : ℕ)).trans hlo12
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs_lo : (1000000 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  refine ⟨hlo10, by linarith, hs_lo, ?_⟩
  have hL12 : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 27.64 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.2]
  have hlog : Real.log x ≤ (27.64 / 1000000) * Real.sqrt x := by
    have h := log_pow_le_sqrt_mul (x₀ := (10 : ℝ) ^ (12 : ℕ)) (by norm_num) hlo12 (k := 1)
      (by norm_num) hL12 (by norm_num)
    have hs : (1000000 : ℝ) ≤ Real.sqrt ((10 : ℝ) ^ (12 : ℕ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    rw [pow_one, pow_one] at h
    calc Real.log x ≤ (27.64 / Real.sqrt ((10 : ℝ) ^ (12 : ℕ))) * Real.sqrt x := h
      _ ≤ (27.64 / 1000000) * Real.sqrt x := by gcongr
  rw [div_le_iff₀ hx0]
  have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
  have h5 : (1000000 : ℝ) * Real.sqrt x ≤ x := by
    nlinarith only [hxs, hs_lo, hsx]
  nlinarith only [hlog, h5]

/-- Pointwise lower form for `x ≥ 10^12`: any constant `a ≤ 3.65` in `x - psi x ≤ a * sqrt x`. -/
theorem strict_lower_tail {x a : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (ha : a ≤ 3.65)
    (hpsi : x - Chebyshev.psi x ≤ a * Real.sqrt x) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ strictSum x := by
  obtain ⟨hlo10, hx1, hs_lo, h4⟩ := tail_basics hlo12
  have hsx : 0 < Real.sqrt x := by linarith only [hs_lo]
  refine strict_lower_of_E2p hx1 (E2p_lower_gen hlo10 hpsi) ?_
  have h3 : (a - 0.6928) / Real.sqrt x ≤ 2.9572 / 1000000 :=
    (div_le_div_of_nonneg_right (by linarith only [ha]) hsx.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo)
  have h6 : (2.9572 / 1000000 + 27.64 / 1000000 / 1000000 : ℝ) ≤ 2964e-9 := by norm_num
  linarith only [h3, h4, h6]

/-- Pointwise upper form for `x ≥ 10^12`: any constant `a ≤ 5.54` in `psi x - x ≤ a * sqrt x`. -/
theorem strict_upper_tail {x a : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (ha : a ≤ 5.54)
    (hpsi : Chebyshev.psi x - x ≤ a * Real.sqrt x) :
    strictSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  obtain ⟨hlo10, hx1, hs_lo, _⟩ := tail_basics hlo12
  have hsx : 0 < Real.sqrt x := by linarith only [hs_lo]
  refine strict_upper_of_E2p hx1 (E2p_upper_gen hlo10 hpsi) ?_
  have h3 : (a + 1.295) / Real.sqrt x ≤ 6.835 / 1000000 :=
    (div_le_div_of_nonneg_right (by linarith only [ha]) hsx.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo)
  have h6 : (6.835 / 1000000 : ℝ) ≤ 6836e-9 := by norm_num
  linarith only [h3, h6]

/-- Pointwise lower form for `x ≥ 10^10`: any constant `c ≤ 2.08` in `x - theta x ≤ c * sqrt x`. -/
theorem strict_lower_mid_theta {x c : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x) (hc : c ≤ 2.08)
    (hth : x - Chebyshev.theta x ≤ c * Real.sqrt x) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ strictSum x := by
  have hE := E2p_lower_theta hlo10 hth
  have hx10 : (10000000000 : ℝ) ≤ x :=
    (by norm_num : (10000000000 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans hlo10
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  refine strict_lower_of_E2p hx1 hE ?_
  have hs_lo : (100000 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hlog : Real.log x ≤ (23.03 / 100000) * Real.sqrt x := by
    have h := log_pow_le_sqrt_mul (x₀ := (10 : ℝ) ^ (10 : ℕ)) (by norm_num) hlo10 (k := 1)
      (by norm_num) log_1e10_le (by norm_num)
    have hs : (100000 : ℝ) ≤ Real.sqrt ((10 : ℝ) ^ (10 : ℕ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    rw [pow_one, pow_one] at h
    calc Real.log x ≤ (23.03 / Real.sqrt ((10 : ℝ) ^ (10 : ℕ))) * Real.sqrt x := h
      _ ≤ (23.03 / 100000) * Real.sqrt x := by gcongr
  have h3 : (c - 1.7928) / Real.sqrt x ≤ 0.2872 / 100000 :=
    (div_le_div_of_nonneg_right (by linarith only [hc]) hsx.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo)
  have h4 : Real.log x / x ≤ 23.03 / 100000 / 100000 := by
    rw [div_le_iff₀ hx0]
    have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
    have h5 : (100000 : ℝ) * Real.sqrt x ≤ x := by
      nlinarith only [hxs, hs_lo, hsx]
    nlinarith only [hlog, h5]
  have h6 : (0.2872 / 100000 + 23.03 / 100000 / 100000 : ℝ) ≤ 2964e-9 := by norm_num
  linarith only [h3, h4, h6]

/-- Pointwise lower form for `x ≥ 10^12`: any constant `c ≤ 4.75` in `x - theta x ≤ c * sqrt x`. -/
theorem strict_lower_tail_theta {x c : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (hc : c ≤ 4.75)
    (hth : x - Chebyshev.theta x ≤ c * Real.sqrt x) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ strictSum x := by
  obtain ⟨hlo10, hx1, hs_lo, h4⟩ := tail_basics hlo12
  have hsx : 0 < Real.sqrt x := by linarith only [hs_lo]
  refine strict_lower_of_E2p hx1 (E2p_lower_theta hlo10 hth) ?_
  have h3 : (c - 1.7928) / Real.sqrt x ≤ 2.9572 / 1000000 :=
    (div_le_div_of_nonneg_right (by linarith only [hc]) hsx.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo)
  have h6 : (2.9572 / 1000000 + 27.64 / 1000000 / 1000000 : ℝ) ≤ 2964e-9 := by norm_num
  linarith only [h3, h4, h6]

private lemma upper_C_tail {x C : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (hC : C ≤ 6.835) :
    C / Real.sqrt x ≤ 6836e-9 := by
  obtain ⟨_, _, hs_lo, _⟩ := tail_basics hlo12
  have hsx : 0 < Real.sqrt x := by linarith only [hs_lo]
  have h3 : C / Real.sqrt x ≤ 6.835 / 1000000 :=
    (div_le_div_of_nonneg_right hC hsx.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo)
  have h6 : (6.835 / 1000000 : ℝ) ≤ 6836e-9 := by norm_num
  linarith only [h3, h6]

/-- Pointwise upper form for `x ≥ 10^12`: any constant `c ≤ 4.57` in `theta x - x ≤ c * sqrt x`. -/
theorem strict_upper_tail_theta {x c : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (hc : c ≤ 4.57)
    (hth : Chebyshev.theta x - x ≤ c * Real.sqrt x) :
    strictSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  obtain ⟨hlo10, hx1, _, _⟩ := tail_basics hlo12
  exact strict_upper_of_E2p hx1 (E2p_upper_theta hlo10 hth)
    (upper_C_tail hlo12 (by linarith only [hc]))

/-- The same two upper forms for the sum over `p ≤ x`. -/
theorem prime_upper_tail {x a : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (ha : a ≤ 5.54)
    (hpsi : Chebyshev.psi x - x ≤ a * Real.sqrt x) :
    primeSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  obtain ⟨hlo10, hx1, _, _⟩ := tail_basics hlo12
  exact prime_upper_of_E2p hx1 (E2p_upper_gen hlo10 hpsi)
    (upper_C_tail hlo12 (by linarith only [ha]))

theorem prime_upper_tail_theta {x c : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (hc : c ≤ 4.57)
    (hth : Chebyshev.theta x - x ≤ c * Real.sqrt x) :
    primeSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  obtain ⟨hlo10, hx1, _, _⟩ := tail_basics hlo12
  exact prime_upper_of_E2p hx1 (E2p_upper_theta hlo10 hth)
    (upper_C_tail hlo12 (by linarith only [hc]))

-- ============================================================
-- 7. Unconditional tail bounds from the RH Schoenfeld bound
-- ============================================================

private lemma schoenfeld_two_sided {x : ℝ} (hx : (73.2 : ℝ) ≤ x) :
    x - Chebyshev.psi x ≤ ((Real.log x) ^ 2 / (8 * Real.pi)) * Real.sqrt x ∧
      Chebyshev.psi x - x ≤ ((Real.log x) ^ 2 / (8 * Real.pi)) * Real.sqrt x := by
  have h := abs_le.mp (schoenfeld_psi_all hx)
  have heq : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) =
      ((Real.log x) ^ 2 / (8 * Real.pi)) * Real.sqrt x := by ring
  constructor
  · linarith only [h.1, heq]
  · linarith only [h.2, heq]

private lemma log_sq_over_8pi_le {x x₀ L₀ s₀ : ℝ} (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x)
    (hL₀ : Real.log x₀ ≤ L₀) (hL₀4 : 4 ≤ L₀) (hs₀ : 0 < s₀) (hs₀_le : s₀ ^ 2 ≤ x₀) :
    (Real.log x) ^ 2 / (8 * Real.pi) ≤ (L₀ ^ 2 / s₀ / 25.13) * Real.sqrt x ∧
      s₀ ≤ Real.sqrt x := by
  have hx₀0 : 0 < x₀ := by linarith
  have hsq := log_pow_le_sqrt_mul hx₀ hx (k := 2) (by norm_num) hL₀ (by norm_num; linarith)
  have hs0 : s₀ ≤ Real.sqrt x₀ := Real.le_sqrt_of_sq_le hs₀_le
  have hs : s₀ ≤ Real.sqrt x := hs0.trans (Real.sqrt_le_sqrt hx)
  have h1 : (Real.log x) ^ 2 ≤ (L₀ ^ 2 / s₀) * Real.sqrt x :=
    hsq.trans (by gcongr)
  have hpi : (25.13 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d4]
  refine ⟨?_, hs⟩
  calc (Real.log x) ^ 2 / (8 * Real.pi)
      ≤ ((L₀ ^ 2 / s₀) * Real.sqrt x) / 25.13 :=
        div_le_div₀ (by positivity) h1 (by norm_num) hpi
    _ = (L₀ ^ 2 / s₀ / 25.13) * Real.sqrt x := by ring

private lemma schoenfeld_upper_E2p {x : ℝ} (hx : (35000000000000 : ℝ) ≤ x) :
    1 < x ∧ ∃ C : ℝ, Mertens.E₂p x ≤ C / (Real.sqrt x * Real.log x) ∧
      C / Real.sqrt x ≤ 6836e-9 := by
  have hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x :=
    (by norm_num : (10 : ℝ) ^ (10 : ℕ) ≤ (35000000000000 : ℝ)).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hpsi := (schoenfeld_two_sided (by linarith : (73.2 : ℝ) ≤ x)).2
  refine ⟨hx1, _, E2p_upper_gen hlo10 hpsi, ?_⟩
  have hL0 : Real.log (35000000000000 : ℝ) ≤ 31.192 := by
    have h1 : Real.log (35000000000000 : ℝ) ≤ Real.log ((2 : ℝ) ^ (45 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith only [h1, Real.log_two_lt_d9]
  obtain ⟨h2, hs⟩ := log_sq_over_8pi_le (x₀ := 35000000000000) (L₀ := 31.192) (s₀ := 5916079)
    (by norm_num) hx hL0 (by norm_num) (by norm_num) (by norm_num)
  rw [div_le_iff₀ hsx]
  have h3 : (1.295 : ℝ) ≤ (1.295 / 5916079) * Real.sqrt x := by
    have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1.295 / 5916079)
    linarith only [this]
  have h4 : ((31.192 : ℝ) ^ 2 / 5916079 / 25.13 + 1.295 / 5916079) * Real.sqrt x ≤
      6836e-9 * Real.sqrt x :=
    mul_le_mul_of_nonneg_right (by norm_num) hsx.le
  linarith only [h2, h3, h4]

/-- The upper tail bound holds unconditionally for `x ≥ 3.5 * 10^13`. -/
theorem upper_tail_schoenfeld {x : ℝ} (hx : (35000000000000 : ℝ) ≤ x) :
    strictSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  obtain ⟨hx1, C, hE, hC⟩ := schoenfeld_upper_E2p hx
  exact strict_upper_of_E2p hx1 hE hC

/-- The same for the sum over `p ≤ x`. -/
theorem prime_upper_schoenfeld {x : ℝ} (hx : (35000000000000 : ℝ) ≤ x) :
    primeSum x ≤ Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x := by
  obtain ⟨hx1, C, hE, hC⟩ := schoenfeld_upper_E2p hx
  exact prime_upper_of_E2p hx1 hE hC

/-- The lower tail bound holds unconditionally for `x ≥ 2.2 * 10^14`. -/
theorem lower_tail_schoenfeld {x : ℝ} (hx : (220000000000000 : ℝ) ≤ x) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ strictSum x := by
  have hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x :=
    (by norm_num : (10 : ℝ) ^ (10 : ℕ) ≤ (220000000000000 : ℝ)).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hpsi := (schoenfeld_two_sided (by linarith : (73.2 : ℝ) ≤ x)).1
  have hE := E2p_lower_gen hlo10 hpsi
  have hE2 : -(((Real.log x) ^ 2 / (8 * Real.pi)) / (Real.sqrt x * Real.log x)) ≤
      Mertens.E₂p x := by
    have hmono : ((Real.log x) ^ 2 / (8 * Real.pi) - 0.6928) / (Real.sqrt x * Real.log x) ≤
        ((Real.log x) ^ 2 / (8 * Real.pi)) / (Real.sqrt x * Real.log x) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos hsx hLx).le
    linarith only [hE, hmono]
  refine strict_lower_of_E2p hx1 hE2 ?_
  have hL0 : Real.log (220000000000000 : ℝ) ≤ 33.0472 := by
    have h1 : Real.log (220000000000000 : ℝ) ≤
        Real.log ((3 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (12 : ℕ) * (5 : ℝ) ^ (14 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith only [h1, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  obtain ⟨h2, hs⟩ := log_sq_over_8pi_le (x₀ := 220000000000000) (L₀ := 33.0472) (s₀ := 14832396)
    (by norm_num) hx hL0 (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((Real.log x) ^ 2 / (8 * Real.pi)) / Real.sqrt x ≤
      (33.0472 : ℝ) ^ 2 / 14832396 / 25.13 := by
    rw [div_le_iff₀ hsx]
    exact h2
  have hlog : Real.log x ≤ (33.0472 / 14832396) * Real.sqrt x := by
    have h := log_pow_le_sqrt_mul (x₀ := 220000000000000) (by norm_num) hx (k := 1)
      (by norm_num) hL0 (by norm_num)
    have hs0 : (14832396 : ℝ) ≤ Real.sqrt 220000000000000 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    rw [pow_one, pow_one] at h
    calc Real.log x ≤ (33.0472 / Real.sqrt 220000000000000) * Real.sqrt x := h
      _ ≤ (33.0472 / 14832396) * Real.sqrt x := by gcongr
  have h4 : Real.log x / x ≤ 33.0472 / 14832396 / 14832396 := by
    rw [div_le_iff₀ hx0]
    have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
    have h5 : (14832396 : ℝ) * Real.sqrt x ≤ x := by
      nlinarith only [hxs, hs, hsx]
    nlinarith only [hlog, h5]
  have h6 : ((33.0472 : ℝ) ^ 2 / 14832396 / 25.13 + 33.0472 / 14832396 / 14832396) ≤ 2964e-9 := by
    norm_num
  linarith only [h3, h4, h6]

-- ============================================================
-- 7b. theta bounds from a one-sided psi bound at the point
-- ============================================================

/-- `theta x - x ≤ c * sqrt x` from `psi x - x ≤ a * sqrt x` with `a ≤ c + 0.965`, for `x ≥ 10^10`. -/
theorem theta_sub_le_of_psi {x a c : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x) (hac : a ≤ c + 0.965)
    (hpsi : Chebyshev.psi x - x ≤ a * Real.sqrt x) :
    Chebyshev.theta x - x ≤ c * Real.sqrt x := by
  have hsub := psi_sub_theta_lower hlo10
  have hm := mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg x)
  linarith only [hpsi, hsub, hm]

/-- `theta x ≤ x` from `psi x - x ≤ a * sqrt x` with `a ≤ 0.965`, for `x ≥ 10^10`. -/
theorem theta_le_of_psi {x a : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x) (ha : a ≤ 0.965)
    (hpsi : Chebyshev.psi x - x ≤ a * Real.sqrt x) :
    0 ≤ x - Chebyshev.theta x := by
  have h := theta_sub_le_of_psi (c := 0) hlo10 (by linarith only [ha]) hpsi
  linarith only [h]

/-- `x - theta x ≤ c * sqrt x` from `x - psi x ≤ a * sqrt x` with `a + 1.04 ≤ c`, for `x ≥ 10^12`. -/
theorem sub_theta_le_of_psi {x a c : ℝ} (hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ x) (hac : a + 1.04 ≤ c)
    (hpsi : x - Chebyshev.psi x ≤ a * Real.sqrt x) :
    x - Chebyshev.theta x ≤ c * Real.sqrt x := by
  have hsub := psi_sub_theta_upper_1e12 hlo12
  have hm := mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg x)
  linarith only [hpsi, hsub, hm]

/-- The same for `x ≥ 10^10`, with `a + 1.10 ≤ c`. -/
theorem sub_theta_le_of_psi_mid {x a c : ℝ} (hlo10 : (10 : ℝ) ^ (10 : ℕ) ≤ x) (hac : a + 1.10 ≤ c)
    (hpsi : x - Chebyshev.psi x ≤ a * Real.sqrt x) :
    x - Chebyshev.theta x ≤ c * Real.sqrt x := by
  have hsub := psi_sub_theta_upper hlo10
  have hm := mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg x)
  linarith only [hpsi, hsub, hm]

-- ============================================================
-- 8. Hypothesis-parametric forms
-- ============================================================

theorem lower_of_psi (B : ℝ)
    (H : ∀ x : ℝ, (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ B → x - Chebyshev.psi x ≤ 0.94 * √x) :
    ∀ x : ℝ, (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ B →
      Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤
        strictSum x :=
  fun x hx hB => strict_lower_pt hx (H x hx hB)

theorem upper_of_psi (B : ℝ)
    (H : ∀ x : ℝ, (10 : ℝ) ^ (12 : ℕ) ≤ x → x ≤ B → Chebyshev.psi x - x ≤ 0.94 * √x) :
    ∀ x : ℝ, (10 : ℝ) ^ (12 : ℕ) ≤ x → x ≤ B →
      strictSum x ≤
        Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x :=
  fun x hx hB => strict_upper_tail hx (by norm_num) (H x hx hB)


-- ============================================================
-- 9. Closing lemmas
-- ============================================================

theorem main_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    Real.log (Real.log x) - 2964e-9 / Real.log x ≤
      Real.log (Real.log y) - 2964e-9 / Real.log y := by
  have hx0 : 0 < x := by linarith
  have hl1 : 0 < Real.log x := Real.log_pos hx
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have houter : Real.log (Real.log x) ≤ Real.log (Real.log y) := Real.log_le_log hl1 hlog
  have hdiv : 2964e-9 / Real.log y ≤ 2964e-9 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hl1 hlog
  linarith only [houter, hdiv]

theorem strictSum_ceil (x : ℝ) : strictSum ((⌈x⌉₊ : ℕ) : ℝ) = strictSum x := by
  unfold strictSum
  rw [Nat.ceil_natCast]

theorem ceil_gt {x : ℝ} (k : ℕ) (h : (10 : ℝ) ^ k < x) : (10 : ℕ) ^ k < ⌈x⌉₊ := by
  have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have h' : (((10 : ℕ) ^ k : ℕ) : ℝ) < (⌈x⌉₊ : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact lt_of_lt_of_le h hceil
  exact_mod_cast h'

theorem ceil_le {x : ℝ} (k : ℕ) (h : x ≤ (10 : ℝ) ^ k) : ⌈x⌉₊ ≤ (10 : ℕ) ^ k := by
  refine Nat.ceil_le.mpr ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact h

theorem ceil_lower {x : ℝ} (hx1 : 1 < x)
    (hn : Real.log (Real.log ((⌈x⌉₊ : ℕ) : ℝ)) + mertensConstant -
      2964e-9 / Real.log ((⌈x⌉₊ : ℕ) : ℝ) ≤ strictSum ((⌈x⌉₊ : ℕ) : ℝ)) :
    Real.log (Real.log ((⌈x⌉₊ : ℕ) : ℝ)) + mertensConstant - 2964e-9 / Real.log x ≤
      strictSum x := by
  rw [strictSum_ceil] at hn
  have hx0 : 0 < x := by linarith only [hx1]
  have hl1 : 0 < Real.log x := Real.log_pos hx1
  have hlog : Real.log x ≤ Real.log ((⌈x⌉₊ : ℕ) : ℝ) := Real.log_le_log hx0 (Nat.le_ceil x)
  have hdiv : 2964e-9 / Real.log ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2964e-9 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hl1 hlog
  linarith only [hn, hdiv]

end MertTailQz_c8aeaad3_ML9735a5

namespace MertTailQz_c8aeaad3_ML9735a5PL

open Finset

theorem psi_natCast (n : ℕ) : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k := by
  have h : range (n + 1) = insert 0 (Ioc 0 n) := by ext k; simp only [mem_range, mem_insert, mem_Ioc]; omega
  rw [Chebyshev.psi, Nat.floor_natCast, h, Finset.sum_insert (by simp)]; simp

theorem w11b (x : ℝ) (h1 : (49863999504 : ℝ) ≤ x) (h2 : x ≤ (100000612368 : ℝ)) :
    |Chebyshev.psi x - x| ≤ 0.94 * √x :=
  W11bLeaf.both x (by norm_num; linarith) (by norm_num; linarith)

end MertTailQz_c8aeaad3_ML9735a5PL

theorem MertTailQz_c8aeaad3_ML9735a5.psiL : (∀ (x1 : ℕ), (10 : ℕ) ^ (10 : ℕ) < x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → ↑x1 - Chebyshev.psi ↑x1 ≤ 0.98 * √↑x1) := by
  intro x1 h1 h2
  have hs : (0 : ℝ) ≤ √(↑x1 : ℝ) := Real.sqrt_nonneg _
  have e0 := MertTailQz_c8aeaad3_ML9735a5PL.psi_natCast x1
  have a1 : (↑x1 : ℝ) - Chebyshev.psi (↑x1 : ℝ) ≤ (49 / 50 : ℝ) * √(↑x1 : ℝ) := by
    by_cases c1 : x1 ≤ (25000000000 : ℕ)
    · have t1 : (10000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (10000000001 : ℕ) ≤ x1 by omega)
      have t2 : (↑x1 : ℝ) ≤ (25000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (25000000000 : ℕ) by omega)
      have h := Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 (↑x1 : ℝ) (by linarith) (by linarith)
      linarith [(abs_le.mp h).1]
    · by_cases c2 : x1 ≤ (50000000000 : ℕ)
      · have t1 : (25000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (25000000001 : ℕ) ≤ x1 by omega)
        have t2 : (↑x1 : ℝ) ≤ (50000000000 : ℝ) := by exact_mod_cast (show x1 ≤ (50000000000 : ℕ) by omega)
        have h := Conjectures.Cuts.Task37c554ff148b52930367d702 (↑x1 : ℝ) (by linarith) (by linarith)
        linarith [(abs_le.mp h).1]
      · by_cases c3 : x1 ≤ (100000612368 : ℕ)
        · have t1 : (50000000001 : ℝ) ≤ (↑x1 : ℝ) := by exact_mod_cast (show (50000000001 : ℕ) ≤ x1 by omega)
          have t2 : (↑x1 : ℝ) ≤ (100000612368 : ℝ) := by exact_mod_cast (show x1 ≤ (100000612368 : ℕ) by omega)
          have h := MertTailQz_c8aeaad3_ML9735a5PL.w11b (↑x1 : ℝ) (by linarith) (by linarith)
          linarith [(abs_le.mp h).1]
        · have h := Conjectures.Cuts.Task9735a555a6e03c94a8c560af x1 (by omega) (by omega)
          linarith [(abs_le.mp h).1]
  exact by linarith

theorem MertTailQz_c8aeaad3_ML9735a5.keyL (n : ℕ) (hlo : (10 : ℕ) ^ (10 : ℕ) < n) (hhi : n ≤ (10 : ℕ) ^ (12 : ℕ)) :
    Real.log (Real.log (n : ℝ)) + MertTailQz_c8aeaad3_ML9735a5.mertensConstant - 2964e-9 / Real.log (n : ℝ) ≤ MertTailQz_c8aeaad3_ML9735a5.strictSum (n : ℝ) := by
  exact MertTailQz_c8aeaad3_ML9735a5.strict_lower_mid (by exact_mod_cast (show (10 : ℕ) ^ (10 : ℕ) ≤ n by omega)) (by norm_num) (MertTailQz_c8aeaad3_ML9735a5.psiL n (by omega) (by omega))

theorem Conjectures.Cuts.Taskc8aeaad38bcfa8fd2f2a1749 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (10 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  try dsimp only
  intro n h1 h2
  have keyL := MertTailQz_c8aeaad3_ML9735a5.keyL n (by omega) (by omega)
  exact by simpa only [MertTailQz_c8aeaad3_ML9735a5.mertensConstant, MertTailQz_c8aeaad3_ML9735a5.strictSum, Nat.ceil_natCast] using keyL
