import Mathlib

/-!
Erdos Problem 791: asymptotic bounds and non-convergence to 2 for g(n) / sqrt(n),
where g(n) is the minimal cardinality of a subset A of {0, ..., n} such that
{0, ..., n} is contained in A + A.

Attribution:
- Lower bound: independent 16-frequency integer Fourier certificate with main
  constant 593975753 / 272315340 > 218 / 100, following the periodic cosine
  kernel and even-odd frequency comparison framework of Yu (2015, J. Number
  Theory 156, 95-104).
- Upper bound and non-convergence to 2: 42-block / 510-grid generalized Mrose
  construction of Kohonen (2017, arXiv:1606.04770), giving 294 / 85 < 346 / 100
  and g(n) / sqrt(n) <= 1.9 < 2 eventually.
-/

namespace Conjectures.Erdos.P791_aux

private noncomputable def gNat (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 n ∧ A.card = k ∧
    ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m}

/-! ### Part 1: Integer polynomial certificate and trigonometric bounds -/

private abbrev Poly := List ℤ

private def padd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: padd as bs

private def pscale (s : ℤ) (p : Poly) : Poly :=
  p.map (s * ·)

private def pmul : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => padd (pscale a q) (0 :: pmul as q)

private def cp (second : Bool) : ℕ → Poly × Poly
  | 0 => ([1], [0, if second then 2 else 1])
  | n + 1 =>
    let ab := cp second n
    (ab.2, padd (0 :: pscale 2 ab.2) (pscale (-1) ab.1))

private def cheb (second : Bool) (n : ℕ) : Poly :=
  (cp second n).1

private def aCoef : ℕ → ℤ
  | 0 => 14513
  | 1 => 27735
  | 2 => 24301
  | 3 => 19480
  | 4 => 14221
  | 5 => 9417
  | 6 => 5683
  | 7 => 3266
  | 8 => 2047
  | 9 => 1673
  | 10 => 1695
  | 11 => 1747
  | 12 => 1616
  | 13 => 1274
  | 14 => 816
  | 15 => 392
  | 16 => 109
  | _ => 0

private lemma aCoef_nonneg (j : ℕ) : (0 : ℝ) ≤ (aCoef j : ℝ) := by
  have h : 0 ≤ aCoef j := by
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => decide
    | _ + 17 => simp [aCoef]
  exact_mod_cast h

private def K_poly : Poly :=
  (List.range 17).foldl (fun p j => padd p (pscale (aCoef j) (cheb false j))) []

private def Q_poly : Poly :=
  (List.range 8).foldl (fun p r => padd p (pscale (aCoef (2 * r + 1)) (cheb true (2 * r)))) []

private def W_poly : Poly :=
  padd [35023 ^ 2] (pscale (-1) (pmul [1, 0, -1] (pmul Q_poly Q_poly)))

private def K_lit : Poly :=
  [11, 40, 6038, 11840, -138552, -305616, 1097472, 2734912, -3463552,
   -10888704, 3464704, 20956160, 3129344, -18866176, -7602176, 6422528, 3571712]

private def Q_lit : Poly :=
  [15214, 0, 18088, 0, -50800, 0, 1009600, 0,
   -5478400, 0, 13931520, 0, -15654912, 0, 6422528]

private def W_lit : Poly :=
  [995144733, 0, -318915868, 0, 1768948320, 0, -30100934656, 0,
   156475193600, 0, -250739157760, 0, -1480390273024, 0, 14451871731712, 0,
   -72814607302656, 0, 244874077667328, 0, -563491163340800, 0,
   885147151892480, 0, -930591218335744, 0, 625115645607936, 0,
   -242337087225856, 0, 41248865910784]

private lemma K_eq : K_poly = K_lit := by decide

private lemma Q_eq : Q_poly = Q_lit := by decide

private lemma W_lit_eq :
    padd [35023 ^ 2] (pscale (-1) (pmul [1, 0, -1] (pmul Q_lit Q_lit))) = W_lit := by
  decide

private lemma W_eq : W_poly = W_lit := by
  rw [W_poly, Q_eq]
  exact W_lit_eq

private def mulLin (l0 l1 : ℤ) (p : Poly) : Poly :=
  padd (pscale l0 p) (0 :: pscale l1 p)

private def transformStep (l : ℤ) (st : Poly × Poly) (b : ℤ) : Poly × Poly :=
  (padd (mulLin l (l + 1) st.1) (pscale b st.2), mulLin 16 16 st.2)

private def transform (p : Poly) (l : ℤ) : Poly :=
  (p.reverse.foldl (transformStep l) ([], [1])).1

private def allPos (p : Poly) : Bool :=
  p.all (0 < ·)

private def checkRange (p : Poly) (lo len : ℕ) : Bool :=
  (List.range len).all fun k => allPos (transform p ((lo + k : ℕ) - 16))

private def psum (p : Poly) : ℤ :=
  p.foldl (· + ·) 0

private lemma testK_lit : checkRange K_lit 0 32 = true := by decide
private lemma testW_0 : checkRange W_lit 0 8 = true := by decide
private lemma testW_1 : checkRange W_lit 8 8 = true := by decide
private lemma testW_2 : checkRange W_lit 16 8 = true := by decide
private lemma testW_3 : checkRange W_lit 24 8 = true := by decide

private lemma psum_K_pos : 0 ≤ psum K_lit := by decide
private lemma psum_W_pos : 0 ≤ psum W_lit := by decide

private def peval : Poly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * peval cs x

private lemma peval_padd (p q : Poly) (x : ℝ) :
    peval (padd p q) x = peval p x + peval q x := by
  induction p generalizing q with
  | nil =>
    cases q <;> simp [padd, peval]
  | cons a as ih =>
    cases q with
    | nil => simp [padd, peval]
    | cons b bs =>
      simp only [padd, peval, Int.cast_add, ih]
      ring

private lemma peval_pscale (s : ℤ) (p : Poly) (x : ℝ) :
    peval (pscale s p) x = (s : ℝ) * peval p x := by
  induction p with
  | nil => simp [pscale, peval]
  | cons a as ih =>
    rw [pscale] at ih
    simp only [pscale, List.map_cons, peval, Int.cast_mul, ih]
    ring

private lemma peval_pmul (p q : Poly) (x : ℝ) :
    peval (pmul p q) x = peval p x * peval q x := by
  induction p with
  | nil => simp [pmul, peval]
  | cons a as ih =>
    simp only [pmul, peval_padd, peval_pscale, peval, ih]
    ring

private lemma peval_mulLin (l0 l1 : ℤ) (p : Poly) (y : ℝ) :
    peval (mulLin l0 l1 p) y = ((l0 : ℝ) + (l1 : ℝ) * y) * peval p y := by
  simp only [mulLin, peval_padd, peval_pscale, peval]
  ring

private lemma foldl_add_acc (p : Poly) (acc : ℤ) :
    p.foldl (· + ·) acc = acc + p.foldl (· + ·) 0 := by
  induction p generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (acc + a), ih a]
    ring

private lemma peval_one (p : Poly) : peval p 1 = (psum p : ℝ) := by
  induction p with
  | nil => simp [peval, psum]
  | cons a as ih =>
    simp only [peval, one_mul, ih, psum, List.foldl_cons, zero_add]
    rw [foldl_add_acc as a]
    push_cast
    ring

private def hornerRev (q : List ℤ) (z : ℝ) : ℝ :=
  q.foldl (fun (acc : ℝ) (b : ℤ) => z * acc + (b : ℝ)) 0

private lemma peval_eq_hornerRev (p : Poly) (z : ℝ) :
    peval p z = hornerRev p.reverse z := by
  induction p with
  | nil => simp [peval, hornerRev]
  | cons c cs ih =>
    rw [peval, List.reverse_cons, hornerRev, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hornerRev, ← ih]
    ring

private lemma foldl_transformStep_inv (q : List ℤ) (l : ℤ) (y : ℝ)
    (hy1 : 0 < 1 + y) (R V : Poly) (acc : ℝ)
    (hV : 0 < peval V y)
    (hinv : 16 * (1 + y) * peval R y = acc * peval V y) :
    let res := q.foldl (transformStep l) (R, V)
    0 < peval res.2 y ∧
    16 * (1 + y) * peval res.1 y =
      (q.foldl (fun (a : ℝ) (b : ℤ) => ((l : ℝ) + ((l : ℝ) + 1) * y) / (16 * (1 + y)) * a + (b : ℝ)) acc) *
        peval res.2 y := by
  induction q generalizing R V acc with
  | nil =>
    exact ⟨hV, hinv⟩
  | cons b bs ih =>
    simp only [List.foldl_cons, transformStep]
    have hV' : 0 < peval (mulLin 16 16 V) y := by
      rw [peval_mulLin]
      have h16 : (0 : ℝ) < (16 : ℤ) + (16 : ℤ) * y := by push_cast; linarith
      exact mul_pos h16 hV
    have hne : (16 * (1 + y)) ≠ 0 := by linarith
    have hinv' : 16 * (1 + y) * peval (padd (mulLin l (l + 1) R) (pscale b V)) y =
        (((l : ℝ) + ((l : ℝ) + 1) * y) / (16 * (1 + y)) * acc + (b : ℝ)) *
          peval (mulLin 16 16 V) y := by
      rw [peval_padd, peval_mulLin, peval_pscale, peval_mulLin]
      push_cast
      calc 16 * (1 + y) * (((l : ℝ) + ((l : ℝ) + 1) * y) * peval R y + (b : ℝ) * peval V y)
          = ((l : ℝ) + ((l : ℝ) + 1) * y) * (16 * (1 + y) * peval R y) +
              (b : ℝ) * ((16 + 16 * y) * peval V y) := by ring
        _ = ((l : ℝ) + ((l : ℝ) + 1) * y) * (acc * peval V y) +
              (b : ℝ) * ((16 + 16 * y) * peval V y) := by rw [hinv]
        _ = (((l : ℝ) + ((l : ℝ) + 1) * y) / (16 * (1 + y)) * acc + (b : ℝ)) *
              ((16 + 16 * y) * peval V y) := by
            field_simp
    exact ih (padd (mulLin l (l + 1) R) (pscale b V)) (mulLin 16 16 V)
      (((l : ℝ) + ((l : ℝ) + 1) * y) / (16 * (1 + y)) * acc + (b : ℝ)) hV' hinv'

private lemma peval_nonneg_of_allPos (q : Poly) (y : ℝ)
    (hq : allPos q = true) (hy : 0 ≤ y) : 0 ≤ peval q y := by
  induction q with
  | nil => simp [peval]
  | cons c cs ih =>
    simp only [allPos, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_of_lt hq.1
    have hcs : 0 ≤ peval cs y := ih hq.2
    simp only [peval]
    nlinarith

private lemma allPos_of_checkRange {p : Poly} {lo len k : ℕ}
    (hcheck : checkRange p lo len = true) (hk : k < len) :
    allPos (transform p ((lo + k : ℕ) - 16)) = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range] at hcheck
  exact hcheck k hk

private lemma peval_nonneg_on_Icc (p : Poly)
    (hall : ∀ j : ℕ, j < 32 → allPos (transform p ((j : ℤ) - 16)) = true)
    (h1 : 0 ≤ psum p) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ peval p z := by
  rcases eq_or_lt_of_le hz.2 with rfl | hzlt
  · rw [peval_one]
    exact_mod_cast h1
  · let l : ℤ := Int.floor (16 * z)
    have hl_le : (l : ℝ) ≤ 16 * z := Int.floor_le (16 * z)
    have hlt_l : 16 * z < (l : ℝ) + 1 := Int.lt_floor_add_one (16 * z)
    have hl_ge : (-16 : ℤ) ≤ l := Int.le_floor.mpr (by push_cast; linarith [hz.1])
    have hl_lt : l < 16 := by
      have : (l : ℝ) < (16 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    let j : ℕ := (l + 16).toNat
    have hj_lt : j < 32 := by omega
    have hj_eq : (j : ℤ) - 16 = l := by omega
    have hpos_den : 0 < (l : ℝ) + 1 - 16 * z := by linarith
    let y : ℝ := (16 * z - (l : ℝ)) / ((l : ℝ) + 1 - 16 * z)
    have hy_nonneg : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hpos_den)
    have hy1_pos : 0 < 1 + y := by linarith
    have hz_eq : ((l : ℝ) + ((l : ℝ) + 1) * y) / (16 * (1 + y)) = z := by
      dsimp [y]
      field_simp
      ring
    have hV0 : 0 < peval ([1] : Poly) y := by simp [peval]
    have hinv0 : 16 * (1 + y) * peval ([] : Poly) y = 0 * peval ([1] : Poly) y := by
      simp [peval]
    have hres := foldl_transformStep_inv p.reverse l y hy1_pos [] [1] 0 hV0 hinv0
    have htr : allPos (transform p l) = true := by
      rw [← hj_eq]
      exact hall j hj_lt
    have htr_nonneg : 0 ≤ peval (transform p l) y := peval_nonneg_of_allPos _ y htr hy_nonneg
    have hhorner : p.reverse.foldl
        (fun (a : ℝ) (b : ℤ) => ((l : ℝ) + ((l : ℝ) + 1) * y) / (16 * (1 + y)) * a + (b : ℝ)) 0 =
        peval p z := by
      rw [peval_eq_hornerRev, hornerRev]
      simp only [hz_eq]
    have hV_pos : 0 < peval (p.reverse.foldl (transformStep l) ([], [1])).2 y := hres.1
    have heq : 16 * (1 + y) * peval (transform p l) y =
        peval p z * peval (p.reverse.foldl (transformStep l) ([], [1])).2 y := by
      rw [← hhorner]
      exact hres.2
    nlinarith

private lemma K_nonneg_on_Icc {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ peval K_poly z := by
  rw [K_eq]
  refine peval_nonneg_on_Icc K_lit (fun j hj => ?_) psum_K_pos hz
  simpa using allPos_of_checkRange testK_lit hj

private lemma W_nonneg_on_Icc {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ peval W_poly z := by
  rw [W_eq]
  refine peval_nonneg_on_Icc W_lit (fun j hj => ?_) psum_W_pos hz
  rcases lt_or_ge j 8 with h0 | h0
  · simpa using allPos_of_checkRange testW_0 h0
  · rcases lt_or_ge j 16 with h1 | h1
    · have hk : j - 8 < 8 := by omega
      have hsub := allPos_of_checkRange testW_1 hk
      have hidx : ((8 + (j - 8) : ℕ) : ℤ) - 16 = (j : ℤ) - 16 := by omega
      rwa [hidx] at hsub
    · rcases lt_or_ge j 24 with h2 | h2
      · have hk : j - 16 < 8 := by omega
        have hsub := allPos_of_checkRange testW_2 hk
        have hidx : ((16 + (j - 16) : ℕ) : ℤ) - 16 = (j : ℤ) - 16 := by omega
        rwa [hidx] at hsub
      · have hk : j - 24 < 8 := by omega
        have hsub := allPos_of_checkRange testW_3 hk
        have hidx : ((24 + (j - 24) : ℕ) : ℤ) - 16 = (j : ℤ) - 16 := by omega
        rwa [hidx] at hsub

private lemma cp_false_eval (n : ℕ) (θ : ℝ) :
    peval (cp false n).1 (Real.cos θ) = Real.cos ((n : ℝ) * θ) ∧
    peval (cp false n).2 (Real.cos θ) = Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n with
  | zero =>
    simp [cp, peval]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [cp, peval_padd, peval_pscale, peval]
    have hc1 := Real.cos_add (((n + 1 : ℕ) : ℝ) * θ) θ
    have hc2 := Real.cos_sub (((n + 1 : ℕ) : ℝ) * θ) θ
    have hadd : (((n + 1 + 1 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by
      push_cast; ring
    have hsub : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by
      push_cast; ring
    rw [hadd, hc1]
    rw [hsub, hc2] at ih
    rw [ih.1, ih.2]
    ring

private lemma cp_true_eval (n : ℕ) (θ : ℝ) :
    Real.sin θ * peval (cp true n).1 (Real.cos θ) = Real.sin (((n + 1 : ℕ) : ℝ) * θ) ∧
    Real.sin θ * peval (cp true n).2 (Real.cos θ) = Real.sin (((n + 2 : ℕ) : ℝ) * θ) := by
  induction n with
  | zero =>
    simp only [cp, peval]
    constructor
    · simp
    · have hs := Real.sin_add θ θ
      have h2 : (2 : ℝ) * θ = θ + θ := by ring
      simp only [ite_true]
      push_cast
      rw [h2, hs]
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [cp, peval_padd, peval_pscale, peval]
    simp only [Int.cast_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    have hs1 := Real.sin_add (((n + 2 : ℕ) : ℝ) * θ) θ
    have hs2 := Real.sin_sub (((n + 2 : ℕ) : ℝ) * θ) θ
    have hadd : (((n + 1 + 2 : ℕ) : ℝ) * θ) = ((n + 2 : ℕ) : ℝ) * θ + θ := by
      push_cast; ring
    have hsub : (((n + 1 : ℕ) : ℝ) * θ) = ((n + 2 : ℕ) : ℝ) * θ - θ := by
      push_cast; ring
    have hstep : Real.sin θ * (0 + Real.cos θ * (2 * peval (cp true n).2 (Real.cos θ)) +
        (-1 : ℝ) * peval (cp true n).1 (Real.cos θ)) =
        2 * Real.cos θ * (Real.sin θ * peval (cp true n).2 (Real.cos θ)) -
          Real.sin θ * peval (cp true n).1 (Real.cos θ) := by ring
    rw [hstep, ih.2, ih.1, hadd, hs1]
    rw [hsub, hs2]
    ring

private lemma peval_foldl_padd (m : ℕ) (f : ℕ → Poly) (x : ℝ) (g : ℕ → ℝ)
    (hfg : ∀ j, peval (f j) x = g j) (p0 : Poly) :
    peval ((List.range m).foldl (fun p j => padd p (f j)) p0) x =
      peval p0 x + ∑ j ∈ Finset.range m, g j := by
  induction m generalizing p0 with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      peval_padd, ih, hfg, Finset.sum_range_succ]
    ring

private lemma K_eval (θ : ℝ) :
    peval K_poly (Real.cos θ) =
      ∑ j ∈ Finset.range 17, (aCoef j : ℝ) * Real.cos ((j : ℝ) * θ) := by
  rw [K_poly]
  have h := peval_foldl_padd 17 (fun j => pscale (aCoef j) (cheb false j)) (Real.cos θ)
    (fun j => (aCoef j : ℝ) * Real.cos ((j : ℝ) * θ))
    (fun j => by rw [peval_pscale, cheb, (cp_false_eval j θ).1]) []
  simpa [peval] using h

private noncomputable def H_trig (θ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)

private lemma Q_eval (θ : ℝ) :
    Real.sin θ * peval Q_poly (Real.cos θ) = H_trig θ := by
  rw [Q_poly, H_trig]
  have h := peval_foldl_padd 8 (fun r => pscale (aCoef (2 * r + 1)) (cheb true (2 * r)))
    (Real.cos θ) (fun r => (aCoef (2 * r + 1) : ℝ) * peval (cheb true (2 * r)) (Real.cos θ))
    (fun r => by rw [peval_pscale]) []
  simp only [peval, zero_add] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsin := (cp_true_eval (2 * r) θ).1
  rw [cheb]
  calc Real.sin θ * ((aCoef (2 * r + 1) : ℝ) * peval (cp true (2 * r)).1 (Real.cos θ))
      = (aCoef (2 * r + 1) : ℝ) * (Real.sin θ * peval (cp true (2 * r)).1 (Real.cos θ)) := by ring
    _ = (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ) := by rw [hsin]

private lemma W_eval (θ : ℝ) :
    peval W_poly (Real.cos θ) = (35023 : ℝ) ^ 2 - (H_trig θ) ^ 2 := by
  rw [W_poly, peval_padd, peval_pscale, peval_pmul, peval_pmul]
  have hc : peval ([1, 0, -1] : Poly) (Real.cos θ) = (Real.sin θ) ^ 2 := by
    simp only [peval]
    push_cast
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have hbase : peval ([35023 ^ 2] : Poly) (Real.cos θ) = (35023 : ℝ) ^ 2 := by
    simp only [peval]
    push_cast
    ring
  rw [hc, hbase, ← Q_eval θ]
  push_cast
  ring

private lemma K_trig_nonneg (θ : ℝ) :
    0 ≤ ∑ j ∈ Finset.range 17, (aCoef j : ℝ) * Real.cos ((j : ℝ) * θ) := by
  rw [← K_eval θ]
  exact K_nonneg_on_Icc (Real.cos_mem_Icc θ)

private lemma H_trig_bound (θ : ℝ) :
    -(35023 : ℝ) ≤ H_trig θ ∧ H_trig θ ≤ 35023 := by
  have hw := W_nonneg_on_Icc (Real.cos_mem_Icc θ)
  rw [W_eval θ] at hw
  constructor <;> nlinarith

/-! ### Part 2: Finite multiplicity, exponential sums, and frequency comparison -/

private noncomputable def expTerm (x : ℝ) (j : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (((j : ℝ) * x * u : ℝ) * Complex.I)

private lemma norm_expTerm (x : ℝ) (j : ℕ) (u : ℝ) : ‖expTerm x j u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma expTerm_re (x : ℝ) (j : ℕ) (u : ℝ) :
    (expTerm x j u).re = Real.cos ((j : ℝ) * x * u) := by
  rw [expTerm, Complex.exp_ofReal_mul_I_re]

private lemma expTerm_im (x : ℝ) (j : ℕ) (u : ℝ) :
    (expTerm x j u).im = Real.sin ((j : ℝ) * x * u) := by
  rw [expTerm, Complex.exp_ofReal_mul_I_im]

private lemma expTerm_mul_conj (x : ℝ) (j : ℕ) (u v : ℝ) :
    expTerm x j u * starRingEnd ℂ (expTerm x j v) = expTerm x j (u - v) := by
  rw [expTerm, expTerm, expTerm, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma expTerm_mul (x : ℝ) (j : ℕ) (u v : ℝ) :
    expTerm x j u * expTerm x j v = expTerm x j (u + v) := by
  rw [expTerm, expTerm, expTerm, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma expTerm_two_mul (x : ℝ) (j : ℕ) (u : ℝ) :
    expTerm x j (2 * u) = expTerm x (2 * j) u := by
  rw [expTerm, expTerm]
  congr 1
  push_cast
  ring

private noncomputable def Fsum (A : Finset ℕ) (x : ℝ) (j : ℕ) : ℂ :=
  ∑ a ∈ A, expTerm x j (a : ℝ)

private lemma norm_Fsum_le (A : Finset ℕ) (x : ℝ) (j : ℕ) :
    ‖Fsum A x j‖ ≤ (A.card : ℝ) := by
  calc ‖Fsum A x j‖
      ≤ ∑ a ∈ A, ‖expTerm x j (a : ℝ)‖ := norm_sum_le _ _
    _ = ∑ _a ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun a _ => norm_expTerm x j a
    _ = (A.card : ℝ) := by simp

private lemma norm_sq_Fsum (A : Finset ℕ) (x : ℝ) (j : ℕ) :
    ‖Fsum A x j‖ ^ 2 = ∑ a ∈ A, ∑ b ∈ A, Real.cos ((j : ℝ) * x * ((a : ℝ) - (b : ℝ))) := by
  have hsq : (‖Fsum A x j‖ ^ 2 : ℝ) = (Fsum A x j * starRingEnd ℂ (Fsum A x j)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsq, Fsum, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, expTerm_mul_conj]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact expTerm_re x j ((a : ℝ) - (b : ℝ))

private lemma Fsum_sq_eq (A : Finset ℕ) (x : ℝ) (j : ℕ) :
    Fsum A x j ^ 2 = ∑ a ∈ A, ∑ b ∈ A, expTerm x j (((a + b : ℕ) : ℝ)) := by
  rw [sq, Fsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [expTerm_mul]
  congr 1
  push_cast
  ring

private lemma Fsum_sq_im (A : Finset ℕ) (x : ℝ) (j : ℕ) :
    (Fsum A x j ^ 2).im = ∑ a ∈ A, ∑ b ∈ A, Real.sin ((j : ℝ) * x * ((a + b : ℕ) : ℝ)) := by
  rw [Fsum_sq_eq, Complex.im_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact expTerm_im x j ((a + b : ℕ) : ℝ)

private lemma Fsum_sq_im_le_norm_sq (A : Finset ℕ) (x : ℝ) (j : ℕ) :
    (Fsum A x j ^ 2).im ≤ ‖Fsum A x j‖ ^ 2 := by
  calc (Fsum A x j ^ 2).im
      ≤ |(Fsum A x j ^ 2).im| := le_abs_self _
    _ ≤ ‖Fsum A x j ^ 2‖ := Complex.abs_im_le_norm _
    _ = ‖Fsum A x j‖ ^ 2 := norm_pow _ 2

private noncomputable def rPrime (A : Finset ℕ) (m : ℕ) : ℕ :=
  open scoped Classical in
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = m)).card + (A.filter (fun a => 2 * a = m)).card

private lemma sum_rPrime_weight {M : Type*} [AddCommMonoid M]
    (A : Finset ℕ) {n : ℕ} (hA : A ⊆ Finset.Icc 0 n) (φ : ℕ → M) :
    ∑ a ∈ A, ∑ b ∈ A, φ (a + b) + ∑ a ∈ A, φ (2 * a) =
      ∑ m ∈ Finset.Icc 0 (2 * n), rPrime A m • φ m := by
  classical
  have h1 : ∑ a ∈ A, ∑ b ∈ A, φ (a + b) = ∑ p ∈ A ×ˢ A, φ (p.1 + p.2) :=
    (Finset.sum_product' (s := A) (t := A) (f := fun a b => φ (a + b))).symm
  have hmap1 : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ Finset.Icc 0 (2 * n) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have ha := Finset.mem_Icc.mp (hA hp.1)
    have hb := Finset.mem_Icc.mp (hA hp.2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf1 : ∑ p ∈ A ×ˢ A, φ (p.1 + p.2) =
      ∑ m ∈ Finset.Icc 0 (2 * n), ((A ×ˢ A).filter (fun p => p.1 + p.2 = m)).card • φ m := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap1 (fun p => φ (p.1 + p.2))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
    rw [Finset.sum_const]
  have hmap2 : ∀ a ∈ A, 2 * a ∈ Finset.Icc 0 (2 * n) := by
    intro a ha
    have haI := Finset.mem_Icc.mp (hA ha)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf2 : ∑ a ∈ A, φ (2 * a) =
      ∑ m ∈ Finset.Icc 0 (2 * n), (A.filter (fun a => 2 * a = m)).card • φ m := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap2 (fun a => φ (2 * a))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2])]
    rw [Finset.sum_const]
  rw [h1, hf1, hf2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [rPrime, add_nsmul]

private lemma sum_rPrime_total (A : Finset ℕ) {n : ℕ} (hA : A ⊆ Finset.Icc 0 n) :
    ∑ m ∈ Finset.Icc 0 (2 * n), rPrime A m = A.card ^ 2 + A.card := by
  have h := sum_rPrime_weight A hA (fun _ : ℕ => (1 : ℕ))
  simp only [smul_eq_mul, mul_one, Finset.sum_const] at h
  rw [← h]
  ring

private lemma rPrime_ge_two (A : Finset ℕ) {n : ℕ}
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m)
    {m : ℕ} (hm : m ≤ n) : 2 ≤ rPrime A m := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hcov m (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩)
  by_cases heq : a = b
  · subst heq
    have h1 : 1 ≤ ((A ×ˢ A).filter (fun p => p.1 + p.2 = m)).card :=
      Finset.card_pos.mpr ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, hab⟩⟩
    have h2 : 1 ≤ (A.filter (fun u => 2 * u = m)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩⟩
    rw [rPrime]
    omega
  · have hpair : ({(a, b), (b, a)} : Finset (ℕ × ℕ)) ⊆
        (A ×ˢ A).filter (fun p => p.1 + p.2 = m) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by omega⟩
    have hne : (a, b) ≠ (b, a) := fun h => heq (congrArg Prod.fst h)
    have hcard : 2 ≤ ((A ×ˢ A).filter (fun p => p.1 + p.2 = m)).card := by
      calc 2 = ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card := (Finset.card_pair hne).symm
        _ ≤ ((A ×ˢ A).filter (fun p => p.1 + p.2 = m)).card := Finset.card_le_card hpair
    rw [rPrime]
    omega

private lemma cos_nat_mul_two_pi (s : ℕ) :
    Real.cos ((s : ℝ) * (2 * Real.pi)) = 1 ∧ Real.sin ((s : ℝ) * (2 * Real.pi)) = 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hadd : ((s + 1 : ℕ) : ℝ) * (2 * Real.pi) = (s : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [hadd, Real.cos_add, Real.sin_add, ih.1, ih.2, Real.cos_two_pi, Real.sin_two_pi]
    constructor <;> ring

private lemma sum_expTerm_even_range_eq_zero {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    ∑ m ∈ Finset.range n, expTerm (Real.pi / n) (2 * s) m = 0 := by
  let w : ℂ := Complex.exp (((2 * (s : ℝ) * Real.pi / n : ℝ) : ℂ) * Complex.I)
  have hterm : ∀ m : ℕ, expTerm (Real.pi / n) (2 * s) m = w ^ m := by
    intro m
    rw [expTerm]
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hterm]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwn : w ^ n = 1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (((2 * (s : ℝ) * Real.pi / n : ℝ) : ℂ) * Complex.I) =
        (s : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hnc]
    rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hwne : w ≠ 1 := by
    intro hw
    rw [Complex.exp_eq_one_iff] at hw
    rcases hw with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, mul_one, mul_zero, sub_zero] at him
    have hs_eq : (s : ℝ) / n = k := by
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have h1 : 2 * Real.pi * ((s : ℝ) / n) = 2 * Real.pi * k := by
        calc 2 * Real.pi * ((s : ℝ) / n)
            = 2 * (s : ℝ) * Real.pi / n := by ring
          _ = (k : ℝ) * (2 * Real.pi) := him
          _ = 2 * Real.pi * k := by ring
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) h1
    have h01 : 0 < (s : ℝ) / n ∧ (s : ℝ) / n < 1 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hsn_r : (s : ℝ) < n := Nat.cast_lt.mpr hsn
      exact ⟨div_pos hs_pos hn_pos, (div_lt_one hn_pos).mpr hsn_r⟩
    have hkne : (k : ℝ) ≤ 0 ∨ 1 ≤ (k : ℝ) := by
      rcases le_or_gt k 0 with hk0 | hk1
      · left; exact_mod_cast hk0
      · right; exact_mod_cast (by omega : 1 ≤ k)
    rcases hkne with hk0 | hk1 <;> linarith
  have hmul : (w - 1) * ∑ m ∈ Finset.range n, w ^ m = 0 := by
    rw [Finset.mul_sum]
    have hsub : ∀ m : ℕ, (w - 1) * w ^ m = w ^ (m + 1) - w ^ m := fun m => by ring
    simp only [hsub]
    have htel : ∑ m ∈ Finset.range n, (w ^ (m + 1) - w ^ m) = w ^ n - w ^ 0 := by
      have h := Finset.sum_range_sub' (fun m => w ^ m) n
      have h2 : ∑ m ∈ Finset.range n, (w ^ (m + 1) - w ^ m) =
          -(∑ m ∈ Finset.range n, (w ^ m - w ^ (m + 1))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h2, h]
      ring
    rw [htel, hwn, pow_zero, sub_self]
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hwne) hmul

private noncomputable def excess (A : Finset ℕ) (n m : ℕ) : ℕ :=
  if m < n then rPrime A m - 2 else rPrime A m

private lemma sum_excess {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Finset.Icc 0 n)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m) :
    2 * n ≤ A.card ^ 2 + A.card ∧
    (∑ m ∈ Finset.Icc 0 (2 * n), excess A n m : ℝ) = (A.card : ℝ) ^ 2 + A.card - 2 * n := by
  have hsub : Finset.range n ⊆ Finset.Icc 0 (2 * n) := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le m, by omega⟩
  have hge : ∀ m ∈ Finset.range n, 2 ≤ rPrime A m := fun m hm =>
    rPrime_ge_two A hcov (by rw [Finset.mem_range] at hm; omega)
  have h2n : ∑ _m ∈ Finset.range n, 2 = 2 * n := by simp [mul_comm]
  have hdiff : ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, excess A n m =
      ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, rPrime A m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_sdiff, Finset.mem_range] at hm
    simp [excess, hm.2]
  have hrange : ∑ m ∈ Finset.range n, excess A n m + ∑ _m ∈ Finset.range n, 2 =
      ∑ m ∈ Finset.range n, rPrime A m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hr := hge m (Finset.mem_range.mpr hm)
    simp only [excess, hm, ↓reduceIte]
    omega
  have hsplit : ∑ m ∈ Finset.Icc 0 (2 * n), excess A n m + 2 * n =
      ∑ m ∈ Finset.Icc 0 (2 * n), rPrime A m := by
    calc ∑ m ∈ Finset.Icc 0 (2 * n), excess A n m + 2 * n
        = (∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, excess A n m +
            ∑ m ∈ Finset.range n, excess A n m) + ∑ _m ∈ Finset.range n, 2 := by
          rw [Finset.sum_sdiff hsub, h2n]
      _ = ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, rPrime A m +
            ∑ m ∈ Finset.range n, rPrime A m := by
          rw [hdiff, add_assoc, hrange]
      _ = ∑ m ∈ Finset.Icc 0 (2 * n), rPrime A m := Finset.sum_sdiff hsub
  have htot := sum_rPrime_total A hA
  have hle : 2 * n ≤ A.card ^ 2 + A.card := by omega
  refine ⟨hle, ?_⟩
  have hr : (∑ m ∈ Finset.Icc 0 (2 * n), excess A n m : ℝ) + 2 * (n : ℝ) =
      (A.card : ℝ) ^ 2 + (A.card : ℝ) := by
    exact_mod_cast (by omega : ∑ m ∈ Finset.Icc 0 (2 * n), excess A n m + 2 * n = A.card ^ 2 + A.card)
  linarith

private lemma Fsum_even_norm_sq_le {A : Finset ℕ} {n s : ℕ}
    (hA : A ⊆ Finset.Icc 0 n)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m)
    (hs1 : 1 ≤ s) (hsn : s < n) :
    ‖Fsum A (Real.pi / n) (2 * s)‖ ^ 2 ≤ (A.card : ℝ) ^ 2 + 2 * A.card - 2 * n := by
  set x : ℝ := Real.pi / n
  have hsum := sum_rPrime_weight A hA (fun m => expTerm x (2 * s) (m : ℝ))
  have hdiag_exp : ∑ a ∈ A, expTerm x (2 * s) ((2 * a : ℕ) : ℝ) = Fsum A x (2 * (2 * s)) := by
    rw [Fsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [expTerm, expTerm]
    congr 1
    push_cast
    ring
  have hlhs : ∑ a ∈ A, ∑ b ∈ A, expTerm x (2 * s) ((a + b : ℕ) : ℝ) +
      ∑ a ∈ A, expTerm x (2 * s) ((2 * a : ℕ) : ℝ) =
      Fsum A x (2 * s) ^ 2 + Fsum A x (2 * (2 * s)) := by
    rw [Fsum_sq_eq, hdiag_exp]
  have hsub : Finset.range n ⊆ Finset.Icc 0 (2 * n) := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le m, by omega⟩
  have hzero : (2 : ℂ) * ∑ m ∈ Finset.range n, expTerm x (2 * s) m = 0 := by
    dsimp [x]
    rw [sum_expTerm_even_range_eq_zero hs1 hsn, mul_zero]
  have hd : ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (rPrime A m : ℂ) * expTerm x (2 * s) m =
      ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (excess A n m : ℂ) * expTerm x (2 * s) m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_sdiff, Finset.mem_range] at hm
    simp [excess, hm.2]
  have hr : ∑ m ∈ Finset.range n, (rPrime A m : ℂ) * expTerm x (2 * s) m -
      ∑ m ∈ Finset.range n, (2 : ℂ) * expTerm x (2 * s) m =
      ∑ m ∈ Finset.range n, (excess A n m : ℂ) * expTerm x (2 * s) m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hge := rPrime_ge_two A hcov (by omega : m ≤ n)
    simp only [excess, hm, ↓reduceIte]
    have hcast : ((rPrime A m - 2 : ℕ) : ℂ) = (rPrime A m : ℂ) - 2 := by
      have : (rPrime A m - 2 : ℕ) + 2 = rPrime A m := by omega
      have := congrArg (fun z : ℕ => (z : ℂ)) this
      push_cast at this
      linear_combination this
    rw [hcast]
    ring
  have hexp : ∑ m ∈ Finset.Icc 0 (2 * n), (rPrime A m : ℂ) * expTerm x (2 * s) m -
      (2 : ℂ) * ∑ m ∈ Finset.range n, expTerm x (2 * s) m =
      ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℂ) * expTerm x (2 * s) m := by
    calc ∑ m ∈ Finset.Icc 0 (2 * n), (rPrime A m : ℂ) * expTerm x (2 * s) m -
          (2 : ℂ) * ∑ m ∈ Finset.range n, expTerm x (2 * s) m
        = (∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (rPrime A m : ℂ) * expTerm x (2 * s) m +
            ∑ m ∈ Finset.range n, (rPrime A m : ℂ) * expTerm x (2 * s) m) -
            ∑ m ∈ Finset.range n, (2 : ℂ) * expTerm x (2 * s) m := by
          rw [Finset.sum_sdiff hsub, Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (excess A n m : ℂ) * expTerm x (2 * s) m +
            (∑ m ∈ Finset.range n, (rPrime A m : ℂ) * expTerm x (2 * s) m -
              ∑ m ∈ Finset.range n, (2 : ℂ) * expTerm x (2 * s) m) := by
          rw [hd]; ring
      _ = ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (excess A n m : ℂ) * expTerm x (2 * s) m +
            ∑ m ∈ Finset.range n, (excess A n m : ℂ) * expTerm x (2 * s) m := by
          rw [hr]
      _ = ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℂ) * expTerm x (2 * s) m :=
          Finset.sum_sdiff hsub
  have hcomb : Fsum A x (2 * s) ^ 2 + Fsum A x (2 * (2 * s)) =
      ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℂ) * expTerm x (2 * s) m := by
    rw [← hlhs, hsum]
    simp only [nsmul_eq_mul]
    rw [← hexp, hzero, sub_zero]
  have hnorm1 : ‖Fsum A x (2 * s) ^ 2 + Fsum A x (2 * (2 * s))‖ ≤
      (A.card : ℝ) ^ 2 + A.card - 2 * n := by
    rw [hcomb]
    calc ‖∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℂ) * expTerm x (2 * s) m‖
        ≤ ∑ m ∈ Finset.Icc 0 (2 * n), ‖(excess A n m : ℂ) * expTerm x (2 * s) m‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, Complex.norm_natCast, norm_expTerm, mul_one]
      _ = (A.card : ℝ) ^ 2 + A.card - 2 * n := (sum_excess hA hcov).2
  have hnorm2 : ‖Fsum A x (2 * (2 * s))‖ ≤ (A.card : ℝ) := norm_Fsum_le A x (2 * (2 * s))
  calc ‖Fsum A x (2 * s)‖ ^ 2
      = ‖Fsum A x (2 * s) ^ 2‖ := (norm_pow _ 2).symm
    _ = ‖(Fsum A x (2 * s) ^ 2 + Fsum A x (2 * (2 * s))) - Fsum A x (2 * (2 * s))‖ := by ring_nf
    _ ≤ ‖Fsum A x (2 * s) ^ 2 + Fsum A x (2 * (2 * s))‖ + ‖Fsum A x (2 * (2 * s))‖ := norm_sub_le _ _
    _ ≤ ((A.card : ℝ) ^ 2 + A.card - 2 * n) + A.card := add_le_add hnorm1 hnorm2
    _ = (A.card : ℝ) ^ 2 + 2 * A.card - 2 * n := by ring

private lemma cos_mul_sub_pi (j : ℕ) (u : ℝ) :
    Real.cos ((j : ℝ) * (u - Real.pi)) =
      if Even j then Real.cos ((j : ℝ) * u) else -Real.cos ((j : ℝ) * u) := by
  have hdecomp : (j : ℝ) * (u - Real.pi) = (j : ℝ) * u - (j : ℝ) * Real.pi := by ring
  rw [hdecomp, Real.cos_sub]
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hev : Even j := ⟨r, hr⟩
    simp only [hev, ↓reduceIte]
    have h2 : (j : ℝ) * Real.pi = (r : ℝ) * (2 * Real.pi) := by subst hr; push_cast; ring
    rw [h2, (cos_nat_mul_two_pi r).1, (cos_nat_mul_two_pi r).2]
    ring
  · have hnot : ¬ Even j := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
    simp only [hnot, ↓reduceIte]
    have h2 : (j : ℝ) * Real.pi = (r : ℝ) * (2 * Real.pi) + Real.pi := by subst hr; push_cast; ring
    rw [h2, Real.cos_add, Real.sin_add, (cos_nat_mul_two_pi r).1, (cos_nat_mul_two_pi r).2,
      Real.cos_pi, Real.sin_pi]
    ring

private lemma freq_comparison (A : Finset ℕ) (x : ℝ) :
    ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * ‖Fsum A x (2 * r + 1)‖ ^ 2 ≤
      (aCoef 0 : ℝ) * (A.card : ℝ) ^ 2 +
        ∑ r ∈ Finset.range 8, (aCoef (2 * (r + 1)) : ℝ) * ‖Fsum A x (2 * (r + 1))‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ a ∈ A, ∑ b ∈ A,
      ∑ j ∈ Finset.range 17, (aCoef j : ℝ) * Real.cos ((j : ℝ) * (x * ((a : ℝ) - (b : ℝ)) - Real.pi)) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => K_trig_nonneg _
  have hswap2 : ∀ j ∈ Finset.range 17,
      ∑ a ∈ A, ∑ b ∈ A, (aCoef j : ℝ) * Real.cos ((j : ℝ) * (x * ((a : ℝ) - (b : ℝ)) - Real.pi)) =
      (aCoef j : ℝ) * (if Even j then ‖Fsum A x j‖ ^ 2 else -(‖Fsum A x j‖ ^ 2)) := by
    intro j _
    simp_rw [← Finset.mul_sum]
    congr 1
    have hinner : ∑ a ∈ A, ∑ b ∈ A, Real.cos ((j : ℝ) * (x * ((a : ℝ) - (b : ℝ)) - Real.pi)) =
        ∑ a ∈ A, ∑ b ∈ A, (if Even j then Real.cos ((j : ℝ) * x * ((a : ℝ) - (b : ℝ)))
          else -Real.cos ((j : ℝ) * x * ((a : ℝ) - (b : ℝ)))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [cos_mul_sub_pi j (x * ((a : ℝ) - (b : ℝ)))]
      simp only [mul_assoc]
    rw [hinner]
    rcases Nat.even_or_odd j with hev | hodd
    · simp only [hev, ↓reduceIte, norm_sq_Fsum]
    · have hnot : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
      simp only [hnot, ↓reduceIte, Finset.sum_neg_distrib, norm_sq_Fsum]
  have hswap : (∑ a ∈ A, ∑ b ∈ A,
      ∑ j ∈ Finset.range 17, (aCoef j : ℝ) * Real.cos ((j : ℝ) * (x * ((a : ℝ) - (b : ℝ)) - Real.pi))) =
      ∑ j ∈ Finset.range 17, (aCoef j : ℝ) *
        (if Even j then ‖Fsum A x j‖ ^ 2 else -(‖Fsum A x j‖ ^ 2)) := by
    calc ∑ a ∈ A, ∑ b ∈ A, ∑ j ∈ Finset.range 17,
          (aCoef j : ℝ) * Real.cos ((j : ℝ) * (x * ((a : ℝ) - (b : ℝ)) - Real.pi))
        = ∑ a ∈ A, ∑ j ∈ Finset.range 17, ∑ b ∈ A,
            (aCoef j : ℝ) * Real.cos ((j : ℝ) * (x * ((a : ℝ) - (b : ℝ)) - Real.pi)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range 17, ∑ a ∈ A, ∑ b ∈ A,
            (aCoef j : ℝ) * Real.cos ((j : ℝ) * (x * ((a : ℝ) - (b : ℝ)) - Real.pi)) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range 17, (aCoef j : ℝ) *
            (if Even j then ‖Fsum A x j‖ ^ 2 else -(‖Fsum A x j‖ ^ 2)) :=
          Finset.sum_congr rfl hswap2
  rw [hswap] at hnonneg
  have h17 : (∑ j ∈ Finset.range 17, (aCoef j : ℝ) *
      (if Even j then ‖Fsum A x j‖ ^ 2 else -(‖Fsum A x j‖ ^ 2))) =
      (aCoef 0 : ℝ) * (A.card : ℝ) ^ 2 +
        ∑ r ∈ Finset.range 8, (aCoef (2 * (r + 1)) : ℝ) * ‖Fsum A x (2 * (r + 1))‖ ^ 2 -
        ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * ‖Fsum A x (2 * r + 1)‖ ^ 2 := by
    have h0 : ‖Fsum A x 0‖ ^ 2 = (A.card : ℝ) ^ 2 := by
      rw [norm_sq_Fsum]
      simp [Finset.sum_const, nsmul_eq_mul, sq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h0]
    norm_num [Nat.even_iff]
    ring
  linarith

private lemma odd_sum_step1 (A : Finset ℕ) (x : ℝ) :
    ∑ a ∈ A, ∑ b ∈ A, H_trig (x * ((a + b : ℕ) : ℝ)) ≤
      ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * ‖Fsum A x (2 * r + 1)‖ ^ 2 := by
  have hterm_eq : ∀ r ∈ Finset.range 8,
      (aCoef (2 * r + 1) : ℝ) * (Fsum A x (2 * r + 1) ^ 2).im =
        ∑ a ∈ A, ∑ b ∈ A,
          (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * (x * ((a + b : ℕ) : ℝ))) := by
    intro r _
    rw [Fsum_sq_im, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc]
  have hsum_eq : ∑ a ∈ A, ∑ b ∈ A, H_trig (x * ((a + b : ℕ) : ℝ)) =
      ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * (Fsum A x (2 * r + 1) ^ 2).im := by
    calc ∑ a ∈ A, ∑ b ∈ A, H_trig (x * ((a + b : ℕ) : ℝ))
        = ∑ a ∈ A, ∑ b ∈ A, ∑ r ∈ Finset.range 8,
            (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * (x * ((a + b : ℕ) : ℝ))) := by
          simp only [H_trig]
      _ = ∑ a ∈ A, ∑ r ∈ Finset.range 8, ∑ b ∈ A,
            (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * (x * ((a + b : ℕ) : ℝ))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.range 8, ∑ a ∈ A, ∑ b ∈ A,
            (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * (x * ((a + b : ℕ) : ℝ))) :=
          Finset.sum_comm
      _ = ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * (Fsum A x (2 * r + 1) ^ 2).im :=
          (Finset.sum_congr rfl hterm_eq).symm
  rw [hsum_eq]
  refine Finset.sum_le_sum fun r _ => ?_
  exact mul_le_mul_of_nonneg_left (Fsum_sq_im_le_norm_sq A x (2 * r + 1)) (aCoef_nonneg (2 * r + 1))

private lemma odd_sum_split_gen {A : Finset ℕ} {n : ℕ} (f : ℕ → ℝ)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m) :
    ∑ m ∈ Finset.Icc 0 (2 * n), (rPrime A m : ℝ) * f m =
      2 * ∑ m ∈ Finset.range n, f m +
        ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℝ) * f m := by
  have hsub : Finset.range n ⊆ Finset.Icc 0 (2 * n) := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le m, by omega⟩
  have hd : ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (rPrime A m : ℝ) * f m =
      ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (excess A n m : ℝ) * f m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_sdiff, Finset.mem_range] at hm
    simp [excess, hm.2]
  have hr : ∑ m ∈ Finset.range n, (rPrime A m : ℝ) * f m =
      2 * ∑ m ∈ Finset.range n, f m +
        ∑ m ∈ Finset.range n, (excess A n m : ℝ) * f m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hge := rPrime_ge_two A hcov (by omega : m ≤ n)
    simp only [excess, hm, ↓reduceIte]
    have hcast : ((rPrime A m - 2 : ℕ) : ℝ) = (rPrime A m : ℝ) - 2 := by
      have hnat : (rPrime A m - 2 : ℕ) + 2 = rPrime A m := by omega
      have hreal : ((rPrime A m - 2 : ℕ) : ℝ) + (2 : ℝ) = (rPrime A m : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hcast]
    ring
  calc ∑ m ∈ Finset.Icc 0 (2 * n), (rPrime A m : ℝ) * f m
      = ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (rPrime A m : ℝ) * f m +
          ∑ m ∈ Finset.range n, (rPrime A m : ℝ) * f m :=
        (Finset.sum_sdiff hsub).symm
    _ = ∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (excess A n m : ℝ) * f m +
          (2 * ∑ m ∈ Finset.range n, f m +
            ∑ m ∈ Finset.range n, (excess A n m : ℝ) * f m) := by
        rw [hd, hr]
    _ = 2 * ∑ m ∈ Finset.range n, f m +
          (∑ m ∈ Finset.Icc 0 (2 * n) \ Finset.range n, (excess A n m : ℝ) * f m +
            ∑ m ∈ Finset.range n, (excess A n m : ℝ) * f m) := by ring
    _ = 2 * ∑ m ∈ Finset.range n, f m +
          ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℝ) * f m := by
        rw [Finset.sum_sdiff hsub]

private lemma odd_sum_lower_gen {A : Finset ℕ} {n : ℕ} (f : ℕ → ℝ) (M : ℝ)
    (hA : A ⊆ Finset.Icc 0 n)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m)
    (hf : ∀ m : ℕ, -M ≤ f m ∧ f m ≤ M) :
    2 * ∑ m ∈ Finset.range n, f m -
      M * (A.card : ℝ) ^ 2 - 2 * M * A.card + 2 * M * n ≤
      ∑ a ∈ A, ∑ b ∈ A, f (a + b) := by
  have hmass := sum_rPrime_weight A hA f
  simp only [nsmul_eq_mul] at hmass
  have hdiag : ∑ a ∈ A, f (2 * a) ≤ M * A.card := by
    calc ∑ a ∈ A, f (2 * a)
        ≤ ∑ _a ∈ A, M := Finset.sum_le_sum fun a _ => (hf (2 * a)).2
      _ = M * A.card := by simp [mul_comm]
  have hsplit := odd_sum_split_gen f hcov
  have hexcess_lb : -M * ((A.card : ℝ) ^ 2 + A.card - 2 * n) ≤
      ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℝ) * f m := by
    calc -M * ((A.card : ℝ) ^ 2 + A.card - 2 * n)
        = ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℝ) * (-M) := by
          rw [← Finset.sum_mul, (sum_excess hA hcov).2]
          ring
      _ ≤ ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℝ) * f m := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact mul_le_mul_of_nonneg_left (hf m).1 (Nat.cast_nonneg _)
  have hcomb : ∑ a ∈ A, ∑ b ∈ A, f (a + b) + ∑ a ∈ A, f (2 * a) =
      2 * ∑ m ∈ Finset.range n, f m +
        ∑ m ∈ Finset.Icc 0 (2 * n), (excess A n m : ℝ) * f m := by
    rw [hmass, hsplit]
  linarith

private lemma odd_sum_lower_aux {A : Finset ℕ} {n : ℕ} (x : ℝ)
    (hA : A ⊆ Finset.Icc 0 n)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m) :
    2 * ∑ m ∈ Finset.range n, H_trig (x * m) -
      (35023 : ℝ) * (A.card : ℝ) ^ 2 - 2 * 35023 * A.card + 2 * 35023 * n ≤
      ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * ‖Fsum A x (2 * r + 1)‖ ^ 2 := by
  have hgen := odd_sum_lower_gen (fun m : ℕ => H_trig (x * (m : ℝ))) 35023 hA hcov
    (fun m => H_trig_bound _)
  exact le_trans hgen (odd_sum_step1 A x)

private lemma odd_sum_lower {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Finset.Icc 0 n)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m) :
    2 * ∑ m ∈ Finset.range n, H_trig ((Real.pi / n) * m) -
      (35023 : ℝ) * (A.card : ℝ) ^ 2 - 2 * 35023 * A.card + 2 * 35023 * n ≤
      ∑ r ∈ Finset.range 8, (aCoef (2 * r + 1) : ℝ) * ‖Fsum A (Real.pi / n) (2 * r + 1)‖ ^ 2 :=
  odd_sum_lower_aux (Real.pi / n) hA hcov

private lemma even_sum_val :
    (∑ r ∈ Finset.range 8, aCoef (2 * (r + 1))) = 50488 := by decide

private lemma odd_weighted_sum_val :
    (∑ r ∈ Finset.range 8, ((2 * r + 1 : ℕ) : ℤ) * aCoef (2 * r + 1)) = 212838 := by decide

private lemma B_real_val :
    (∑ r ∈ Finset.range 8,
      4 * (aCoef (2 * r + 1) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * (22 / 7 : ℝ))) =
      256736716 / 5445 := by
  norm_num [Finset.sum_range_succ, aCoef]

private lemma odd_even_combined {A : Finset ℕ} {n : ℕ} (hn : 10 ≤ n)
    (hA : A ⊆ Finset.Icc 0 n)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m) :
    2 * ∑ m ∈ Finset.range n, H_trig ((Real.pi / n) * m) +
      2 * (50488 + 35023 : ℝ) * n - 2 * (50488 + 35023 : ℝ) * A.card ≤
      (14513 + 50488 + 35023 : ℝ) * (A.card : ℝ) ^ 2 := by
  have hcomp := freq_comparison A (Real.pi / n)
  have hodd := odd_sum_lower hA hcov
  have heven_bnd : ∀ r ∈ Finset.range 8,
      ‖Fsum A (Real.pi / n) (2 * (r + 1))‖ ^ 2 ≤ (A.card : ℝ) ^ 2 + 2 * A.card - 2 * n := by
    intro r hr
    rw [Finset.mem_range] at hr
    exact Fsum_even_norm_sq_le hA hcov (by omega) (by omega)
  have heven_sum : ∑ r ∈ Finset.range 8, (aCoef (2 * (r + 1)) : ℝ) *
      ‖Fsum A (Real.pi / n) (2 * (r + 1))‖ ^ 2 ≤
      50488 * ((A.card : ℝ) ^ 2 + 2 * A.card - 2 * n) := by
    calc ∑ r ∈ Finset.range 8, (aCoef (2 * (r + 1)) : ℝ) * ‖Fsum A (Real.pi / n) (2 * (r + 1))‖ ^ 2
        ≤ ∑ r ∈ Finset.range 8, (aCoef (2 * (r + 1)) : ℝ) * ((A.card : ℝ) ^ 2 + 2 * A.card - 2 * n) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_left (heven_bnd r (by assumption)) (aCoef_nonneg _)
      _ = (∑ r ∈ Finset.range 8, (aCoef (2 * (r + 1)) : ℝ)) *
            ((A.card : ℝ) ^ 2 + 2 * A.card - 2 * n) := (Finset.sum_mul _ _ _).symm
      _ = 50488 * ((A.card : ℝ) ^ 2 + 2 * A.card - 2 * n) := by
          congr 1
          exact_mod_cast even_sum_val
  have ha0 : (aCoef 0 : ℝ) = 14513 := by norm_num [aCoef]
  rw [ha0] at hcomp
  linarith

/-! ### Part 3: Finite sine sum and main lower bound -/

private lemma sum_sin_odd_eq {n r : ℕ} (hr : r < 8) (hn : 100 ≤ n) :
    let h : ℝ := ((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * n)
    ∑ m ∈ Finset.range n, Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) =
      Real.cos h / Real.sin h := by
  intro h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h_pos : 0 < h := by
    dsimp [h]
    positivity
  have h_lt : h < Real.pi / 2 := by
    dsimp [h]
    have hj : ((2 * r + 1 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : 2 * r + 1 ≤ 15)
    have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [div_mul_cancel₀ (((2 * r + 1 : ℕ) : ℝ) * Real.pi) (by linarith : (2 * (n : ℝ)) ≠ 0)]
  have hsin_pos : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h_pos (by linarith [Real.pi_pos])
  have hmul : 2 * Real.sin h *
      ∑ m ∈ Finset.range n, Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) =
      2 * Real.cos h := by
    rw [Finset.mul_sum]
    have hterm : ∀ m : ℕ, 2 * Real.sin h * Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) =
        Real.cos ((2 * (m : ℝ) - 1) * h) - Real.cos ((2 * (m : ℝ) + 1) * h) := by
      intro m
      have hang : ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m = (2 * (m : ℝ)) * h := by
        dsimp [h]
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hn0]
      rw [hang]
      have hc1 := Real.cos_sub ((2 * (m : ℝ)) * h) h
      have hc2 := Real.cos_add ((2 * (m : ℝ)) * h) h
      have h1 : (2 * (m : ℝ) - 1) * h = (2 * (m : ℝ)) * h - h := by ring
      have h2 : (2 * (m : ℝ) + 1) * h = (2 * (m : ℝ)) * h + h := by ring
      rw [h1, h2, hc1, hc2]
      ring
    simp only [hterm]
    have htel := Finset.sum_range_sub' (fun m : ℕ => Real.cos ((2 * (m : ℝ) - 1) * h)) n
    have hcongr : ∑ m ∈ Finset.range n,
        (Real.cos ((2 * (m : ℝ) - 1) * h) - Real.cos ((2 * (m : ℝ) + 1) * h)) =
        ∑ m ∈ Finset.range n,
          (Real.cos ((2 * (m : ℝ) - 1) * h) - Real.cos ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 2
      push_cast
      ring
    rw [hcongr, htel]
    have h0 : Real.cos ((2 * ((0 : ℕ) : ℝ) - 1) * h) = Real.cos h := by
      have : (2 * ((0 : ℕ) : ℝ) - 1) * h = -h := by ring
      rw [this, Real.cos_neg]
    have hn_cos : Real.cos ((2 * (n : ℝ) - 1) * h) = -Real.cos h := by
      have hang : (2 * (n : ℝ) - 1) * h = (r : ℝ) * (2 * Real.pi) + (Real.pi - h) := by
        dsimp [h]
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hn0]
        push_cast
        ring
      rw [hang, Real.cos_add, (cos_nat_mul_two_pi r).1, (cos_nat_mul_two_pi r).2, Real.cos_pi_sub]
      ring
    rw [h0, hn_cos]
    ring
  rw [eq_div_iff (ne_of_gt hsin_pos)]
  linarith

private lemma cot_lower_bound {h : ℝ} (h_pos : 0 < h) (h_lt : h < Real.pi / 2) :
    1 / h - h / 2 ≤ Real.cos h / Real.sin h := by
  have hcos_pos : 0 < Real.cos h :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h_lt⟩
  have hsin_pos : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi h_pos (by linarith [Real.pi_pos])
  have hsin_le : Real.sin h ≤ h := Real.sin_le (le_of_lt h_pos)
  have hcos_ge : 1 - h ^ 2 / 2 ≤ Real.cos h := Real.one_sub_sq_div_two_le_cos
  have h1 : (1 - h ^ 2 / 2) / h ≤ Real.cos h / h :=
    div_le_div_of_nonneg_right hcos_ge (le_of_lt h_pos)
  have h2 : Real.cos h / h ≤ Real.cos h / Real.sin h :=
    div_le_div_of_nonneg_left (le_of_lt hcos_pos) hsin_pos hsin_le
  have h3 : (1 - h ^ 2 / 2) / h = 1 / h - h / 2 := by
    field_simp [ne_of_gt h_pos]
  linarith

private lemma H_range_lower {n : ℕ} (hn : 100 ≤ n) :
    (256736716 / 5445 : ℝ) * n - 400000 ≤
      2 * ∑ m ∈ Finset.range n, H_trig ((Real.pi / n) * m) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 22 / 7 := by linarith [Real.pi_lt_d4]
  have hswap : 2 * ∑ m ∈ Finset.range n, H_trig ((Real.pi / n) * m) =
      ∑ r ∈ Finset.range 8, 2 * (aCoef (2 * r + 1) : ℝ) *
        ∑ m ∈ Finset.range n, Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) := by
    have hinner : ∀ r : ℕ,
        2 * (aCoef (2 * r + 1) : ℝ) *
          ∑ m ∈ Finset.range n, Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) =
        2 * ∑ m ∈ Finset.range n,
          (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * ((Real.pi / n) * m)) := by
      intro r
      rw [mul_assoc, Finset.mul_sum]
      refine congrArg (fun s : ℝ => 2 * s) (Finset.sum_congr rfl fun m _ => ?_)
      rw [mul_assoc]
    calc 2 * ∑ m ∈ Finset.range n, H_trig ((Real.pi / n) * m)
        = 2 * ∑ m ∈ Finset.range n, ∑ r ∈ Finset.range 8,
            (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * ((Real.pi / n) * m)) := by
          simp only [H_trig]
      _ = 2 * ∑ r ∈ Finset.range 8, ∑ m ∈ Finset.range n,
            (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * ((Real.pi / n) * m)) := by
          rw [Finset.sum_comm]
      _ = ∑ r ∈ Finset.range 8, 2 * ∑ m ∈ Finset.range n,
            (aCoef (2 * r + 1) : ℝ) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * ((Real.pi / n) * m)) :=
          Finset.mul_sum _ _ _
      _ = ∑ r ∈ Finset.range 8, 2 * (aCoef (2 * r + 1) : ℝ) *
            ∑ m ∈ Finset.range n, Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) :=
          Finset.sum_congr rfl fun r _ => (hinner r).symm
  have hterm_ge : ∀ r ∈ Finset.range 8,
      (4 * (aCoef (2 * r + 1) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * (22 / 7 : ℝ))) * n -
        ((2 * r + 1 : ℕ) : ℝ) * (aCoef (2 * r + 1) : ℝ) * Real.pi / (2 * n) ≤
      2 * (aCoef (2 * r + 1) : ℝ) *
        ∑ m ∈ Finset.range n, Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) := by
    intro r hr
    rw [Finset.mem_range] at hr
    let h : ℝ := ((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * n)
    have h_pos : 0 < h := by dsimp [h]; positivity
    have h_lt : h < Real.pi / 2 := by
      dsimp [h]
      have hj : ((2 * r + 1 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : 2 * r + 1 ≤ 15)
      have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [div_mul_cancel₀ (((2 * r + 1 : ℕ) : ℝ) * Real.pi) (by linarith : (2 * (n : ℝ)) ≠ 0)]
    have hsin := sum_sin_odd_eq hr hn
    have hcot := cot_lower_bound h_pos h_lt
    have ha_nonneg : (0 : ℝ) ≤ (aCoef (2 * r + 1) : ℝ) := aCoef_nonneg (2 * r + 1)
    have h1 : 2 * (aCoef (2 * r + 1) : ℝ) * (1 / h - h / 2) ≤
        2 * (aCoef (2 * r + 1) : ℝ) *
          ∑ m ∈ Finset.range n, Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / n) * m) := by
      rw [hsin]
      exact mul_le_mul_of_nonneg_left hcot (by linarith)
    have hdiv_pi : (1 : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * (22 / 7 : ℝ)) ≤
        1 / (((2 * r + 1 : ℕ) : ℝ) * Real.pi) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (le_of_lt hpi_lt) (Nat.cast_nonneg _)
    have heq_main : 2 * (aCoef (2 * r + 1) : ℝ) * (1 / h - h / 2) =
        (4 * (aCoef (2 * r + 1) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * Real.pi)) * n -
          ((2 * r + 1 : ℕ) : ℝ) * (aCoef (2 * r + 1) : ℝ) * Real.pi / (2 * n) := by
      dsimp [h]
      have hj_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
      field_simp [ne_of_gt hn_pos, ne_of_gt hpi_pos, ne_of_gt hj_pos]
      ring
    have h_cmp : (4 * (aCoef (2 * r + 1) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * (22 / 7 : ℝ))) * n ≤
        (4 * (aCoef (2 * r + 1) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * Real.pi)) * n := by
      have hsub_eq : ∀ d : ℝ, 4 * (aCoef (2 * r + 1) : ℝ) / d * n =
          4 * (aCoef (2 * r + 1) : ℝ) * n * (1 / d) := fun d => by ring
      rw [hsub_eq, hsub_eq]
      exact mul_le_mul_of_nonneg_left hdiv_pi (by positivity)
    linarith
  have hsum_all := Finset.sum_le_sum hterm_ge
  rw [← hswap] at hsum_all
  have hB : ∑ r ∈ Finset.range 8,
      (4 * (aCoef (2 * r + 1) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * (22 / 7 : ℝ))) * n =
      (256736716 / 5445 : ℝ) * n := by
    rw [← Finset.sum_mul]
    congr 1
    exact B_real_val
  have hErr : ∑ r ∈ Finset.range 8,
      ((2 * r + 1 : ℕ) : ℝ) * (aCoef (2 * r + 1) : ℝ) * Real.pi / (2 * n) ≤ 400000 := by
    have hs : ∑ r ∈ Finset.range 8,
        ((2 * r + 1 : ℕ) : ℝ) * (aCoef (2 * r + 1) : ℝ) * Real.pi / (2 * n) =
        212838 * Real.pi / (2 * n) := by
      rw [← Finset.sum_div]
      congr 1
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast odd_weighted_sum_val
    rw [hs]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hdiv_le : 212838 * Real.pi / (2 * n) ≤ 212838 * Real.pi / 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    nlinarith [Real.pi_lt_d4]
  rw [Finset.sum_sub_distrib, hB] at hsum_all
  linarith

private lemma lower_bound_basis {n : ℕ} (hn : 10 ^ 8 ≤ n) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 0 n)
    (hcov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m) :
    (218 / 100 : ℝ) * n ≤ (A.card : ℝ) ^ 2 := by
  by_cases hk : (4 : ℝ) * n ≤ (A.card : ℝ) ^ 2
  · have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · push Not at hk
    have hcomb := odd_even_combined (by omega : 10 ≤ n) hA hcov
    have hH := H_range_lower (by omega : 100 ≤ n)
    have hn_ge : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
    have hk_nonneg : (0 : ℝ) ≤ A.card := Nat.cast_nonneg A.card
    have hlin_sq : (171022 * (A.card : ℝ)) ^ 2 ≤ (35 * (n : ℝ)) ^ 2 := by
      have h1 : (171022 : ℝ) ^ 2 * 4 * (n : ℝ) ≤ 1225 * (n : ℝ) ^ 2 / 10 ^ 8 * 10 ^ 8 := by
        nlinarith
      nlinarith
    have hlin : 171022 * (A.card : ℝ) ≤ 35 * (n : ℝ) := by nlinarith
    have h400 : (400000 : ℝ) ≤ n := by linarith
    have hstep : (100024 : ℝ) * (A.card : ℝ) ^ 2 ≥
        (256736716 / 5445 + 171022 - 120 : ℝ) * n := by
      linarith
    have hconst : (218 / 100 : ℝ) * 100024 ≤ 256736716 / 5445 + 171022 - 120 := by norm_num
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

private lemma gNat_mem (n : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 n ∧ A.card = gNat n ∧
      ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m := by
  have hne : {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 n ∧ A.card = k ∧
      ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m}.Nonempty := by
    refine ⟨(Finset.Icc 0 n).card, Finset.Icc 0 n, Finset.Subset.refl _, rfl, ?_⟩
    intro m hm
    exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, m, hm, zero_add m⟩
  exact Nat.sInf_mem hne

private lemma lower_bound {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    (218 / 100 : ℝ) * n ≤ (gNat n : ℝ) ^ 2 := by
  obtain ⟨A, hA, hcard, hcov⟩ := gNat_mem n
  rw [← hcard]
  exact lower_bound_basis hn hA hcov

/-! ### Part 4: Upper bound (Kohonen 42-block construction) and non-convergence to 2 -/

private def I_list : List ℕ := [0, 5, 112, 117, 122, 127, 132, 137]
private def J_list : List ℕ := [10, 16, 22, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82, 88, 94, 100, 106]
private def K_list : List ℕ := [0, 1, 2, 3, 4, 224, 225, 226, 227, 228, 229, 367, 368, 369, 370, 371, 372]

private def memSum (L1 L2 : List ℕ) (p : ℕ) : Bool :=
  L1.any fun a => L2.any fun b => a + b == p

private def checkP (p : ℕ) : Bool :=
  memSum I_list J_list p || memSum I_list K_list p ||
    (0 < p && memSum J_list K_list p && memSum J_list K_list (p - 1))

private def checkSeg (lo len : ℕ) : Bool :=
  (List.range len).all fun k => checkP (lo + k)

private lemma seg0 : checkSeg 0 85 = true := by decide
private lemma seg1 : checkSeg 85 85 = true := by decide
private lemma seg2 : checkSeg 170 85 = true := by decide
private lemma seg3 : checkSeg 255 85 = true := by decide
private lemma seg4 : checkSeg 340 85 = true := by decide
private lemma seg5 : checkSeg 425 85 = true := by decide

private lemma mem_memSum {L1 L2 : List ℕ} {p : ℕ} (hp : memSum L1 L2 p = true) :
    ∃ a ∈ L1, ∃ b ∈ L2, a + b = p := by
  simp only [memSum, List.any_eq_true, beq_iff_eq] at hp
  exact hp

private lemma checkP_510 {p : ℕ} (hp : p < 510) :
    (∃ i ∈ I_list, ∃ j ∈ J_list, i + j = p) ∨
    (∃ i ∈ I_list, ∃ k ∈ K_list, i + k = p) ∨
    (0 < p ∧ (∃ j ∈ J_list, ∃ k ∈ K_list, j + k = p) ∧
      (∃ j ∈ J_list, ∃ k ∈ K_list, j + k = p - 1)) := by
  have hcheck : checkP p = true := by
    have hseg : ∀ lo len : ℕ, checkSeg lo len = true → lo ≤ p → p < lo + len → checkP p = true := by
      intro lo len hs hlo hhi
      simp only [checkSeg, List.all_eq_true, List.mem_range] at hs
      have hk := hs (p - lo) (by omega)
      have hadd : lo + (p - lo) = p := by omega
      rwa [hadd] at hk
    rcases lt_or_ge p 85 with h0 | h0
    · exact hseg 0 85 seg0 (Nat.zero_le p) h0
    · rcases lt_or_ge p 170 with h1 | h1
      · exact hseg 85 85 seg1 h0 h1
      · rcases lt_or_ge p 255 with h2 | h2
        · exact hseg 170 85 seg2 h1 h2
        · rcases lt_or_ge p 340 with h3 | h3
          · exact hseg 255 85 seg3 h2 h3
          · rcases lt_or_ge p 425 with h4 | h4
            · exact hseg 340 85 seg4 h3 h4
            · exact hseg 425 85 seg5 h4 hp
  simp only [checkP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with (h | h) | ⟨⟨hp0, h1⟩, h2⟩
  · left; exact mem_memSum h
  · right; left; exact mem_memSum h
  · right; right; exact ⟨hp0, mem_memSum h1, mem_memSum h2⟩

private def V_block (t : ℕ) : Finset ℕ :=
  Finset.range (t + 1)

private def H_block (t : ℕ) : Finset ℕ :=
  (Finset.range t).image (fun x => x * t)

private def S_block (t : ℕ) : Finset ℕ :=
  (Finset.range t).image (fun y => y * (t + 1))

private def shiftSet (shifts : List ℕ) (B : Finset ℕ) (t : ℕ) : Finset ℕ :=
  shifts.toFinset.biUnion (fun i => B.image (fun z => i * (t * t) + z))

private def kohonenBase (t : ℕ) : Finset ℕ :=
  shiftSet I_list (V_block t) t ∪
    (shiftSet J_list (H_block t) t ∪ shiftSet K_list (S_block t) t)

private lemma mem_shiftSet {shifts : List ℕ} {B : Finset ℕ} {t i z : ℕ}
    (hi : i ∈ shifts) (hz : z ∈ B) :
    i * (t * t) + z ∈ shiftSet shifts B t := by
  rw [shiftSet, Finset.mem_biUnion]
  exact ⟨i, List.mem_toFinset.mpr hi, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩

private lemma shiftSet_card_le (shifts : List ℕ) (B : Finset ℕ) (t : ℕ) :
    (shiftSet shifts B t).card ≤ shifts.length * B.card := by
  calc (shiftSet shifts B t).card
      ≤ ∑ _i ∈ shifts.toFinset, (B.image (fun z => _i * (t * t) + z)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ shifts.toFinset, B.card :=
        Finset.sum_le_sum fun _i _ => Finset.card_image_le
    _ = shifts.toFinset.card * B.card := by simp
    _ ≤ shifts.length * B.card := Nat.mul_le_mul_right _ (List.toFinset_card_le shifts)

private lemma kohonenBase_card_le (t : ℕ) :
    (kohonenBase t).card ≤ 42 * t + 8 := by
  have hI : I_list.length = 8 := by decide
  have hJ : J_list.length = 17 := by decide
  have hK : K_list.length = 17 := by decide
  have hV : (V_block t).card = t + 1 := Finset.card_range (t + 1)
  have hH : (H_block t).card ≤ t :=
    le_trans Finset.card_image_le (le_of_eq (Finset.card_range t))
  have hS : (S_block t).card ≤ t :=
    le_trans Finset.card_image_le (le_of_eq (Finset.card_range t))
  have c1 := shiftSet_card_le I_list (V_block t) t
  have c2 := shiftSet_card_le J_list (H_block t) t
  have c3 := shiftSet_card_le K_list (S_block t) t
  rw [hI, hV] at c1
  rw [hJ] at c2
  rw [hK] at c3
  have c2' : (shiftSet J_list (H_block t) t).card ≤ 17 * t := le_trans c2 (Nat.mul_le_mul_left 17 hH)
  have c3' : (shiftSet K_list (S_block t) t).card ≤ 17 * t := le_trans c3 (Nat.mul_le_mul_left 17 hS)
  have hu1 := Finset.card_union_le (shiftSet I_list (V_block t) t)
    (shiftSet J_list (H_block t) t ∪ shiftSet K_list (S_block t) t)
  have hu2 := Finset.card_union_le (shiftSet J_list (H_block t) t) (shiftSet K_list (S_block t) t)
  rw [kohonenBase]
  omega

private lemma kohonenBase_covers {t m : ℕ} (ht : 1 ≤ t) (hm : m < 510 * (t * t)) :
    ∃ a ∈ kohonenBase t, ∃ b ∈ kohonenBase t, a + b = m := by
  have htt_pos : 0 < t * t := Nat.mul_pos ht ht
  let p : ℕ := m / (t * t)
  let rem : ℕ := Nat.mod m (t * t)
  let q : ℕ := rem / t
  let r : ℕ := Nat.mod rem t
  have hp_lt : p < 510 := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hm)
  have hrem_lt : rem < t * t := Nat.mod_lt m htt_pos
  have hq_lt : q < t := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hrem_lt)
  have hr_lt : r < t := Nat.mod_lt rem (by omega)
  have hm_eq : p * (t * t) + q * t + r = m := by
    have h1 : t * t * p + rem = m := Nat.div_add_mod m (t * t)
    have h2 : t * q + r = rem := Nat.div_add_mod rem t
    nlinarith
  have memV : ∀ {u i : ℕ}, u < t + 1 → i ∈ I_list →
      i * (t * t) + u ∈ kohonenBase t := fun hu hi =>
    Finset.mem_union_left _ (mem_shiftSet hi (Finset.mem_range.mpr hu))
  have memH : ∀ {x j : ℕ}, x < t → j ∈ J_list →
      j * (t * t) + x * t ∈ kohonenBase t := fun hx hj =>
    Finset.mem_union_right _ (Finset.mem_union_left _
      (mem_shiftSet hj (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hx, rfl⟩)))
  have memS : ∀ {y k : ℕ}, y < t → k ∈ K_list →
      k * (t * t) + y * (t + 1) ∈ kohonenBase t := fun hy hk =>
    Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_shiftSet hk (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hy, rfl⟩)))
  rcases checkP_510 hp_lt with ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, k, hk, hik⟩ |
      ⟨hp0, ⟨j1, hj1, k1, hk1, hjk1⟩, ⟨j2, hj2, k2, hk2, hjk2⟩⟩
  · refine ⟨i * (t * t) + r, memV (by omega) hi, j * (t * t) + q * t, memH hq_lt hj, ?_⟩
    calc i * (t * t) + r + (j * (t * t) + q * t)
        = (i + j) * (t * t) + q * t + r := by ring
      _ = p * (t * t) + q * t + r := by rw [hij]
      _ = m := hm_eq
  · let y : ℕ := (q * t + r) / (t + 1)
    let u : ℕ := Nat.mod (q * t + r) (t + 1)
    have hqt_lt : q * t + r < t * (t + 1) := by nlinarith
    have hy_lt : y < t := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hqt_lt)
    have hu_lt : u < t + 1 := Nat.mod_lt (q * t + r) (by omega)
    have hyu : (t + 1) * y + u = q * t + r := Nat.div_add_mod (q * t + r) (t + 1)
    refine ⟨i * (t * t) + u, memV hu_lt hi, k * (t * t) + y * (t + 1), memS hy_lt hk, ?_⟩
    calc i * (t * t) + u + (k * (t * t) + y * (t + 1))
        = (i + k) * (t * t) + ((t + 1) * y + u) := by ring
      _ = p * (t * t) + q * t + r := by rw [hik, hyu]; ring
      _ = m := hm_eq
  · by_cases hrq : r ≤ q
    · refine ⟨j1 * (t * t) + (q - r) * t, memH (by omega) hj1,
          k1 * (t * t) + r * (t + 1), memS hr_lt hk1, ?_⟩
      have hqr : q - r + r = q := by omega
      calc j1 * (t * t) + (q - r) * t + (k1 * (t * t) + r * (t + 1))
          = (j1 + k1) * (t * t) + (q - r + r) * t + r := by ring
        _ = p * (t * t) + q * t + r := by rw [hjk1, hqr]
        _ = m := hm_eq
    · have hqr_lt : q < r := by omega
      have htr_le : r ≤ t + q := Nat.le_trans (le_of_lt hr_lt) (Nat.le_add_right t q)
      have hx_lt : t + q - r < t := Nat.sub_lt_left_of_lt_add htr_le (by omega)
      refine ⟨j2 * (t * t) + (t + q - r) * t, memH hx_lt hj2,
          k2 * (t * t) + r * (t + 1), memS hr_lt hk2, ?_⟩
      have hsub1 : p - 1 + 1 = p := Nat.sub_add_cancel hp0
      have hsub2 : t + q - r + r = t + q := Nat.sub_add_cancel htr_le
      calc j2 * (t * t) + (t + q - r) * t + (k2 * (t * t) + r * (t + 1))
          = (j2 + k2) * (t * t) + (t + q - r + r) * t + r := by ring
        _ = (p - 1) * (t * t) + (t + q) * t + r := by rw [hjk2, hsub2]
        _ = ((p - 1) + 1) * (t * t) + q * t + r := by ring
        _ = p * (t * t) + q * t + r := by rw [hsub1]
        _ = m := hm_eq

private lemma upper_bound {n : ℕ} (hn : 10 ^ 11 ≤ n) :
    (gNat n : ℝ) ^ 2 ≤ (346 / 100 : ℝ) * n := by
  let s : ℕ := Nat.sqrt (n / 510)
  let t : ℕ := s + 1
  have hs_le : s * s ≤ n / 510 := by
    have h := Nat.sqrt_le' (n / 510)
    rwa [sq] at h
  have hlt_t : n / 510 < t * t := by
    have h := Nat.lt_succ_sqrt' (n / 510)
    rwa [sq] at h
  have hn_lt : n < 510 * (t * t) := by
    have hdiv : n < 510 * (n / 510 + 1) := by omega
    have hmul : 510 * (n / 510 + 1) ≤ 510 * (t * t) := Nat.mul_le_mul_left 510 hlt_t
    exact lt_of_lt_of_le hdiv hmul
  have hs_ge : 14000 ≤ s := by
    have hdiv : 14000 ^ 2 ≤ n / 510 := by omega
    exact Nat.le_sqrt.mpr hdiv
  let A : Finset ℕ := (kohonenBase t).filter (· ≤ n)
  have hA_sub : A ⊆ Finset.Icc 0 n := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le a, ha.2⟩
  have hA_cov : ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a + b = m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨a, ha, b, hb, hab⟩ := kohonenBase_covers (by omega : 1 ≤ t) (lt_of_le_of_lt hm.2 hn_lt)
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩, b, Finset.mem_filter.mpr ⟨hb, by omega⟩, hab⟩
  have hg_le : gNat n ≤ A.card := Nat.sInf_le ⟨A, hA_sub, rfl, hA_cov⟩
  have hA_card : A.card ≤ 42 * t + 8 :=
    le_trans (Finset.card_filter_le _ _) (kohonenBase_card_le t)
  have hg_le_t : gNat n ≤ 42 * t + 8 := le_trans hg_le hA_card
  have hn_ge_s : 510 * (s * s) ≤ n := by
    have h1 : 510 * (s * s) ≤ 510 * (n / 510) := Nat.mul_le_mul_left 510 hs_le
    omega
  have hquad : 100 * (42 * t + 8) ^ 2 ≤ 346 * (510 * (s * s)) := by
    have hs_ge' : 14000 ≤ s := hs_ge
    dsimp [t]
    nlinarith
  have hnat_bnd : 100 * (gNat n) ^ 2 ≤ 346 * n := by
    have hsq : (gNat n) ^ 2 ≤ (42 * t + 8) ^ 2 := Nat.pow_le_pow_left hg_le_t 2
    nlinarith
  have hreal_bnd : (100 : ℝ) * (gNat n : ℝ) ^ 2 ≤ (346 : ℝ) * n := by
    exact_mod_cast hnat_bnd
  linarith

private lemma main_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      (218 / 100 : ℝ) * n ≤ (gNat n : ℝ) ^ 2 ∧ (gNat n : ℝ) ^ 2 ≤ (346 / 100 : ℝ) * n := by
  rw [Filter.eventually_atTop]
  refine ⟨10 ^ 11, fun n hn => ?_⟩
  exact ⟨lower_bound (by omega), upper_bound hn⟩

private lemma not_tendsto_two :
    ¬ Filter.Tendsto (fun n : ℕ => (gNat n : ℝ) / Real.sqrt n) Filter.atTop (nhds 2) := by
  intro hlim
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (19 / 10 : ℝ) < (gNat n : ℝ) / Real.sqrt n :=
    hlim.eventually (eventually_gt_nhds (by norm_num : (19 / 10 : ℝ) < 2))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (gNat n : ℝ) ^ 2 ≤ (346 / 100 : ℝ) * n :=
    main_bounds.mono fun _ hn => hn.2
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and h3)).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hgt : (19 / 10 : ℝ) * Real.sqrt n < (gNat n : ℝ) := (lt_div_iff₀ hsqrt_pos).mp hn1
  have hsq : ((19 / 10 : ℝ) * Real.sqrt n) ^ 2 < (gNat n : ℝ) ^ 2 := by nlinarith
  have hsq_eq : ((19 / 10 : ℝ) * Real.sqrt n) ^ 2 = (361 / 100 : ℝ) * n := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    ring
  linarith

end Conjectures.Erdos.P791_aux

theorem Conjectures.Erdos.P791 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let g (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 n ∧ A.card = k ∧
  ∀ m ∈ Finset.Icc 0 n, ∃ a ∈ A, ∃ b ∈ A, a+b=m};
(∀ᶠ n : ℕ in atTop, (218/100 : ℝ)*n ≤ (g n : ℝ)^2 ∧ (g n : ℝ)^2 ≤ (346/100 : ℝ)*n) ∧
  ¬ Tendsto (fun n : ℕ => (g n : ℝ)/Real.sqrt n) atTop (𝓝 2)
)) := by
  exact ⟨Conjectures.Erdos.P791_aux.main_bounds, Conjectures.Erdos.P791_aux.not_tendsto_two⟩
