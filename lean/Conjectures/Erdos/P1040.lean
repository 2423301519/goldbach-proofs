import Mathlib

/-
Original formalization by Daniel Vogel (@DanDaDaDanDan), from github.com/DanDaDaDanDan/lean at b9ed4bf90397f433f376eb427b463fcdf251c554.
Ioannis Tzachristas proved the critical-capacity and closed-set vanishing results. Subhajit Ghosh and Koushik Ramachandran proved results for capacity above one. Manjunath Krishnapur, Erik Lundberg and Koushik Ramachandran treated smooth boundaries. Tony Feng et al. studied the non-determination examples.
The classical work is by Paul Erdős, Fritz Herzog, George Piranian, Michael Fekete, Gábor Szegő and Otto Frostman. Sources include arXiv:2609.06050v1, 2604.03036, 2503.18270 and 2601.22401.
MiniMax-M78 adapted these modules for compiler 4.36 and proved the conversions to the frozen definitions of capacity and area.
The original repository license follows in capital letters with typographic quotation marks and spaced percent signs. The original notice is at github.com/DanDaDaDanDan/lean/blob/b9ed4bf90397f433f376eb427b463fcdf251c554/LICENSE .
                                 APACHE LICENSE
                           VERSION 2.0, JANUARY 2004
                        HTTP://WWW.APACHE.ORG/LICENSES/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. DEFINITIONS.

      “LICENSE” SHALL MEAN THE TERMS AND CONDITIONS FOR USE, REPRODUCTION,
      AND DISTRIBUTION AS DEFINED BY SECTIONS 1 THROUGH 9 OF THIS DOCUMENT.

      “LICENSOR” SHALL MEAN THE COPYRIGHT OWNER OR ENTITY AUTHORIZED BY
      THE COPYRIGHT OWNER THAT IS GRANTING THE LICENSE.

      “LEGAL ENTITY” SHALL MEAN THE UNION OF THE ACTING ENTITY AND ALL
      OTHER ENTITIES THAT CONTROL, ARE CONTROLLED BY, OR ARE UNDER COMMON
      CONTROL WITH THAT ENTITY. FOR THE PURPOSES OF THIS DEFINITION,
      “CONTROL” MEANS (I) THE POWER, DIRECT OR INDIRECT, TO CAUSE THE
      DIRECTION OF THE MANAGEMENT OR POLICIES OF SUCH ENTITY, WHETHER BY
      CONTRACT OR OTHERWISE, OR (II) OWNERSHIP OF FIFTY PERCENT (50 %) OR
      MORE OF THE OUTSTANDING SHARES, OR (III) BENEFICIAL OWNERSHIP OF
      SUCH ENTITY.

      “YOU” (OR “YOUR”) SHALL MEAN AN INDIVIDUAL OR LEGAL ENTITY
      EXERCISING PERMISSIONS GRANTED BY THIS LICENSE.

      “SOURCE” FORM SHALL MEAN THE PREFERRED FORM FOR MAKING MODIFICATIONS,
      INCLUDING BUT NOT LIMITED TO SOFTWARE SOURCE CODE, DOCUMENTATION
      SOURCE, AND CONFIGURATION FILES.

      “OBJECT” FORM SHALL MEAN ANY FORM RESULTING FROM MECHANICAL
      TRANSFORMATION OR TRANSLATION OF A SOURCE FORM, INCLUDING BUT
      NOT LIMITED TO COMPILED OBJECT CODE, GENERATED DOCUMENTATION,
      AND CONVERSIONS TO OTHER MEDIA TYPES.

      “WORK” SHALL MEAN THE WORK OF AUTHORSHIP, WHETHER IN SOURCE OR
      OBJECT FORM, MADE AVAILABLE UNDER THE LICENSE, AS INDICATED BY A
      COPYRIGHT NOTICE THAT IS INCLUDED IN OR ATTACHED TO THE WORK
      (AN EXAMPLE IS PROVIDED IN THE APPENDIX BELOW).

      “DERIVATIVE WORKS” SHALL MEAN ANY WORK, WHETHER IN SOURCE OR OBJECT
      FORM, THAT IS BASED ON (OR DERIVED FROM) THE WORK AND FOR WHICH THE
      EDITORIAL REVISIONS, ANNOTATIONS, ELABORATIONS, OR OTHER MODIFICATIONS
      REPRESENT, AS A WHOLE, AN ORIGINAL WORK OF AUTHORSHIP. FOR THE PURPOSES
      OF THIS LICENSE, DERIVATIVE WORKS SHALL NOT INCLUDE WORKS THAT REMAIN
      SEPARABLE FROM, OR MERELY LINK (OR BIND BY NAME) TO THE INTERFACES OF,
      THE WORK AND DERIVATIVE WORKS THEREOF.

      “CONTRIBUTION” SHALL MEAN ANY WORK OF AUTHORSHIP, INCLUDING
      THE ORIGINAL VERSION OF THE WORK AND ANY MODIFICATIONS OR ADDITIONS
      TO THAT WORK OR DERIVATIVE WORKS THEREOF, THAT IS INTENTIONALLY
      SUBMITTED TO LICENSOR FOR INCLUSION IN THE WORK BY THE COPYRIGHT OWNER
      OR BY AN INDIVIDUAL OR LEGAL ENTITY AUTHORIZED TO SUBMIT ON BEHALF OF
      THE COPYRIGHT OWNER. FOR THE PURPOSES OF THIS LICENSE, “CONTRIBUTION”
      SHALL MEAN ANY WORK OF AUTHORSHIP SUBMITTED TO LICENSOR.

      “CONTRIBUTOR” SHALL MEAN LICENSOR AND ANY INDIVIDUAL OR LEGAL ENTITY
      ON BEHALF OF WHOM A CONTRIBUTION HAS BEEN RECEIVED BY LICENSOR AND
      SUBSEQUENTLY INCORPORATED WITHIN THE WORK.

   2. GRANT OF COPYRIGHT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      COPYRIGHT LICENSE TO REPRODUCE, PREPARE DERIVATIVE WORKS OF,
      PUBLICLY DISPLAY, PUBLICLY PERFORM, SUBLICENSE, AND DISTRIBUTE THE
      WORK AND SUCH DERIVATIVE WORKS IN SOURCE OR OBJECT FORM.

   3. GRANT OF PATENT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      (EXCEPT AS STATED IN THIS SECTION) PATENT LICENSE TO MAKE, HAVE MADE,
      USE, OFFER TO SELL, SELL, IMPORT, AND OTHERWISE TRANSFER THE WORK,
      WHERE SUCH LICENSE APPLIES ONLY TO THOSE PATENT CLAIMS LICENSABLE
      BY SUCH CONTRIBUTOR THAT ARE NECESSARILY INFRINGED BY THEIR
      CONTRIBUTION(S) ALONE OR BY COMBINATION OF THEIR CONTRIBUTION(S)
      WITH THE WORK TO WHICH SUCH CONTRIBUTION(S) WAS SUBMITTED.

   4. REDISTRIBUTION. YOU MAY REPRODUCE AND DISTRIBUTE COPIES OF THE
      WORK OR DERIVATIVE WORKS THEREOF IN ANY MEDIUM, WITH OR WITHOUT
      MODIFICATIONS, AND IN SOURCE OR OBJECT FORM, PROVIDED THAT YOU
      MEET THE FOLLOWING CONDITIONS:

      (A) YOU MUST GIVE ANY OTHER RECIPIENTS OF THE WORK OR
          DERIVATIVE WORKS THEREOF A COPY OF THIS LICENSE; AND

      (B) YOU MUST CAUSE ANY MODIFIED FILES TO CARRY PROMINENT NOTICES
          STATING THAT YOU CHANGED THE FILES; AND

      (C) YOU MUST RETAIN, IN THE SOURCE FORM OF ANY DERIVATIVE WORKS
          THAT YOU DISTRIBUTE, ALL COPYRIGHT NOTICES, PATENT NOTICES,
          TRADEMARKS, AND ATTRIBUTION NOTICES FROM THE SOURCE FORM
          OF THE WORK, EXCLUDING THOSE NOTICES THAT DO NOT PERTAIN TO
          ANY PART OF THE WORK; AND

      (D) IF THE WORK INCLUDES A “NOTICE” FILE AS PART OF ITS
          DISTRIBUTION, THEN ANY DERIVATIVE WORKS THAT YOU DISTRIBUTE MUST
          INCLUDE A READABLE COPY OF THE NOTICE FILE.

   5. SUBMISSION OF CONTRIBUTIONS. UNLESS YOU EXPLICITLY STATE OTHERWISE,
      ANY CONTRIBUTION INTENTIONALLY SUBMITTED FOR INCLUSION IN THE WORK
      BY YOU TO THE LICENSOR SHALL BE UNDER THE TERMS AND CONDITIONS OF
      THIS LICENSE, WITHOUT ANY ADDITIONAL TERMS OR CONDITIONS.

   6. TRADEMARKS. THIS LICENSE DOES NOT GRANT PERMISSION TO USE THE
      WORK'S TRADE NAMES, TRADEMARKS, OR SERVICE NAMES.

   7. DISCLAIMER OF WARRANTY. UNLESS REQUIRED BY APPLICABLE LAW OR
      AGREED TO IN WRITING, LICENSOR PROVIDES THE WORK (AND EACH
      CONTRIBUTOR PROVIDES ITS CONTRIBUTIONS) ON AN “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR
      IMPLIED.

   8. LIMITATION OF LIABILITY. IN NO EVENT AND UNDER NO LEGAL THEORY,
      WHETHER IN TORT (INCLUDING NEGLIGENCE), CONTRACT, OR OTHERWISE,
      UNLESS REQUIRED BY APPLICABLE LAW, SHALL ANY CONTRIBUTOR BE LIABLE
      TO YOU FOR DAMAGES ARISING AS A RESULT OF THIS LICENSE OR OUT OF
      THE USE OR REPRODUCTION OF THE WORK.

   9. ACCEPTING WARRANTY OR ADDITIONAL LIABILITY. WHILE REDISTRIBUTING
      THE WORK OR DERIVATIVE WORKS THEREOF, YOU MAY CHOOSE TO OFFER,
      AND ACCEPT SUPPORT, WARRANTY, OR ADDITIONAL LIABILITY OBLIGATIONS.

   END OF TERMS AND CONDITIONS

-/






















open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter

namespace Jsp0863




def lemniscate {n : ℕ} (roots : Fin n → ℂ) : Set ℂ :=
  {w : ℂ | ‖∏ j : Fin n, (w - roots j)‖ < 1}

lemma isOpen_lemniscate {n : ℕ} (roots : Fin n → ℂ) : IsOpen (lemniscate roots) := by
  have hcont : Continuous (fun w : ℂ => ‖∏ j : Fin n, (w - roots j)‖) := by
    fun_prop
  exact isOpen_lt hcont continuous_const

lemma measurableSet_lemniscate {n : ℕ} (roots : Fin n → ℂ) : MeasurableSet (lemniscate roots) :=
  (isOpen_lemniscate roots).measurableSet



noncomputable def infLemniscateArea (F : Set ℂ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n) (roots : Fin n → ℂ) (_ : ∀ j, roots j ∈ F), volume (lemniscate roots)

lemma infLemniscateArea_le {F : Set ℂ} {n : ℕ} (hn : 0 < n) (roots : Fin n → ℂ)
    (hroots : ∀ j, roots j ∈ F) :
    infLemniscateArea F ≤ volume (lemniscate roots) := by
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le roots (iInf_le _ hroots)))

lemma infLemniscateArea_mono {F₁ F₂ : Set ℂ} (h : F₁ ⊆ F₂) :
    infLemniscateArea F₂ ≤ infLemniscateArea F₁ := by
  refine le_iInf fun n => le_iInf fun hn => le_iInf fun roots => le_iInf fun hroots => ?_
  exact infLemniscateArea_le hn roots (fun j => h (hroots j))

lemma infLemniscateArea_eq_zero_iff (F : Set ℂ) :
    infLemniscateArea F = 0 ↔
      ∀ a : ℝ, 0 < a →
        ∃ (n : ℕ) (_ : 0 < n) (roots : Fin n → ℂ),
          (∀ j, roots j ∈ F) ∧ volume (lemniscate roots) < ENNReal.ofReal a := by
  constructor
  · intro h0 a ha
    have hlt : infLemniscateArea F < ENNReal.ofReal a := by
      rw [h0]; exact ENNReal.ofReal_pos.mpr ha
    simp only [infLemniscateArea, iInf_lt_iff] at hlt
    rcases hlt with ⟨n, hn, roots, hroots, hvol⟩
    exact ⟨n, hn, roots, hroots, hvol⟩
  · intro h
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    rcases h (ε : ℝ) (NNReal.coe_pos.mpr hε) with ⟨n, hn, roots, hroots, hvol⟩
    refine (infLemniscateArea_le hn roots hroots).trans ?_
    rw [ENNReal.ofReal_coe_nnreal] at hvol
    exact hvol.le




noncomputable def vandermondeProd {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ‖z i - z j‖

lemma vandermondeProd_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ vandermondeProd z := by
  unfold vandermondeProd
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _


noncomputable def nthDiam (K : Set ℂ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ z : Fin n → ℂ, (∀ j, z j ∈ K) ∧
    r = (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))}


noncomputable def compactTransfiniteDiam (K : Set ℂ) : ℝ :=
  ⨅ k : ℕ, nthDiam K (k + 2)



noncomputable def transfiniteDiam (F : Set ℂ) : ℝ :=
  sSup {r : ℝ | ∃ K : Set ℂ, K ⊆ F ∧ IsCompact K ∧ K.Nonempty ∧ r = compactTransfiniteDiam K}

lemma nthDiam_nonneg {K : Set ℂ} (hK : K.Nonempty) (n : ℕ) : 0 ≤ nthDiam K n := by
  rcases hK with ⟨z₀, hz₀⟩
  by_cases hbdd : BddAbove {r : ℝ | ∃ z : Fin n → ℂ, (∀ j, z j ∈ K) ∧
      r = (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))}
  · refine le_csSup_of_le hbdd ⟨fun _ => z₀, fun _ => hz₀, rfl⟩ ?_
    exact Real.rpow_nonneg (vandermondeProd_nonneg _) _
  · rw [nthDiam, Real.sSup_of_not_bddAbove hbdd]

lemma nthDiam_bddAbove {K : Set ℂ} (hK : Bornology.IsBounded K) (n : ℕ) :
    BddAbove {r : ℝ | ∃ z : Fin n → ℂ, (∀ j, z j ∈ K) ∧
      r = (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))} := by
  rcases hK.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  let M : ℝ := 2 * max R 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right R (1 : ℝ)]
  refine ⟨M ^ (n * n), ?_⟩
  rintro r ⟨z, hz, rfl⟩
  have hvp : vandermondeProd z ≤ M ^ (n * n) := by
    have h1 : ∀ i j : Fin n, ‖z i - z j‖ ≤ M := by
      intro i j
      have hi : ‖z i‖ ≤ R := by simpa using hR (hz i)
      have hj : ‖z j‖ ≤ R := by simpa using hR (hz j)
      calc ‖z i - z j‖ ≤ ‖z i‖ + ‖z j‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hi hj
        _ ≤ max R 1 + max R 1 := add_le_add (le_max_left _ _) (le_max_left _ _)
        _ = M := by dsimp [M]; ring
    calc vandermondeProd z
        = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ‖z i - z j‖ := rfl
      _ ≤ ∏ _i : Fin n, ∏ _j ∈ Finset.univ.filter (fun j : Fin n => _i < j), M := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
          intro i _
          exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => h1 i j)
      _ ≤ ∏ _i : Fin n, M ^ n := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          rw [Finset.prod_const]
          have hcard : (Finset.univ.filter (fun j : Fin n => i < j)).card ≤ n := by
            calc (Finset.univ.filter (fun j : Fin n => i < j)).card
                ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := Fintype.card_fin n
          exact pow_le_pow_right₀ hM1 hcard
      _ = M ^ (n * n) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hexp_le : (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
    by_cases hn : n ≤ 1
    · interval_cases n <;> norm_num
    · push Not at hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      rw [div_le_one (by linarith)]
      exact hden
  have hexp_nn : 0 ≤ (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    by_cases hn : n ≤ 1
    · interval_cases n <;> norm_num
    · push Not at hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      exact div_nonneg (by norm_num) hden.le
  calc (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
      ≤ (M ^ (n * n)) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
        Real.rpow_le_rpow (vandermondeProd_nonneg z) hvp hexp_nn
    _ ≤ (M ^ (n * n)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hM1) hexp_le
    _ = M ^ (n * n) := Real.rpow_one _

lemma nthDiam_mono {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty)
    (hK₂ : Bornology.IsBounded K₂) (n : ℕ) :
    nthDiam K₁ n ≤ nthDiam K₂ n := by
  refine csSup_le ?_ ?_
  · rcases hK₁ with ⟨z₀, hz₀⟩
    exact ⟨_, fun _ => z₀, fun _ => hz₀, rfl⟩
  · rintro r ⟨z, hz, rfl⟩
    exact le_csSup (nthDiam_bddAbove hK₂ n) ⟨z, fun j => h (hz j), rfl⟩

lemma compactTransfiniteDiam_nonneg {K : Set ℂ} (hK : K.Nonempty) :
    0 ≤ compactTransfiniteDiam K := by
  unfold compactTransfiniteDiam
  exact Real.iInf_nonneg fun k => nthDiam_nonneg hK (k + 2)

lemma compactTransfiniteDiam_le_nthDiam {K : Set ℂ} (hK : K.Nonempty) {n : ℕ} (hn : 2 ≤ n) :
    compactTransfiniteDiam K ≤ nthDiam K n := by
  unfold compactTransfiniteDiam
  have hbdd : BddBelow (Set.range fun k : ℕ => nthDiam K (k + 2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact nthDiam_nonneg hK (k + 2)
  have hidx : (n - 2) + 2 = n := by omega
  have h := ciInf_le hbdd (n - 2)
  rwa [hidx] at h

lemma compactTransfiniteDiam_mono {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty)
    (hK₂ : Bornology.IsBounded K₂) :
    compactTransfiniteDiam K₁ ≤ compactTransfiniteDiam K₂ := by
  unfold compactTransfiniteDiam
  refine le_ciInf fun k => ?_
  exact le_trans (compactTransfiniteDiam_le_nthDiam hK₁ (by omega : 2 ≤ k + 2))
    (nthDiam_mono h hK₁ hK₂ (k + 2))

lemma transfiniteDiam_eq_compactTransfiniteDiam {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    transfiniteDiam K = compactTransfiniteDiam K := by
  unfold transfiniteDiam
  apply le_antisymm
  · refine csSup_le ⟨compactTransfiniteDiam K, K, Subset.rfl, hK, hne, rfl⟩ ?_
    rintro r ⟨K', hK'K, _, hK'ne, rfl⟩
    exact compactTransfiniteDiam_mono hK'K hK'ne hK.isBounded
  · refine le_csSup ?_ ⟨K, Subset.rfl, hK, hne, rfl⟩
    refine ⟨compactTransfiniteDiam K, ?_⟩
    rintro r ⟨K', hK'K, _, hK'ne, rfl⟩
    exact compactTransfiniteDiam_mono hK'K hK'ne hK.isBounded




noncomputable def logPotential (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ t : ℂ, Real.log ‖z - t‖ ∂μ


noncomputable def logInvPosENN (z t : ℂ) : ℝ≥0∞ :=
  if z = t then ⊤ else ENNReal.ofReal (max 0 (-Real.log ‖z - t‖))


noncomputable def logPosENN (z t : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (Real.log ‖z - t‖))


noncomputable def logKernelENN (D : ℝ) (z t : ℂ) : ℝ≥0∞ :=
  if z = t then ⊤ else ENNReal.ofReal (Real.log D - Real.log ‖z - t‖)


noncomputable def logKernelTrunc (D L : ℝ) (z t : ℂ) : ℝ :=
  if z = t then L else min (Real.log D - Real.log ‖z - t‖) L

lemma measurable_logInvPosENN : Measurable (fun p : ℂ × ℂ => logInvPosENN p.1 p.2) := by
  unfold logInvPosENN
  refine Measurable.ite (isClosed_diagonal.measurableSet) measurable_const ?_
  fun_prop

lemma measurable_logPosENN : Measurable (fun p : ℂ × ℂ => logPosENN p.1 p.2) := by
  unfold logPosENN
  fun_prop

lemma measurable_logKernelENN (D : ℝ) : Measurable (fun p : ℂ × ℂ => logKernelENN D p.1 p.2) := by
  unfold logKernelENN
  refine Measurable.ite (isClosed_diagonal.measurableSet) measurable_const ?_
  fun_prop

lemma continuous_logKernelTrunc (D L : ℝ) (hD : 0 < D) :
    Continuous (fun p : ℂ × ℂ => logKernelTrunc D L p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, t₀⟩
  by_cases hzt : z₀ = t₀
  · subst hzt
    have hδ : 0 < D * Real.exp (-L) := by positivity
    have hball : ∀ p : ℂ × ℂ, ‖p.1 - p.2‖ < D * Real.exp (-L) →
        logKernelTrunc D L p.1 p.2 = L := by
      intro p hp
      unfold logKernelTrunc
      split_ifs with heq
      · rfl
      · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have hlog : Real.log ‖p.1 - p.2‖ < Real.log D - L := by
          have := Real.log_lt_log hpos hp
          rwa [Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
        exact min_eq_right (by linarith)
    have hmem : {p : ℂ × ℂ | ‖p.1 - p.2‖ < D * Real.exp (-L)} ∈ 𝓝 (z₀, z₀) := by
      refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
      simpa using hδ
    exact continuousAt_const.congr (Filter.eventually_of_mem hmem fun p hp => (hball p hp).symm)
  · have hmem : {p : ℂ × ℂ | p.1 ≠ p.2} ∈ 𝓝 (z₀, t₀) :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hzt
    have hcont : ContinuousAt (fun p : ℂ × ℂ => min (Real.log D - Real.log ‖p.1 - p.2‖) L)
        (z₀, t₀) := by
      have hne : ‖z₀ - t₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzt)
      have hnorm : ContinuousAt (fun p : ℂ × ℂ => ‖p.1 - p.2‖) (z₀, t₀) := by fun_prop
      have h1 : ContinuousAt (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (z₀, t₀) :=
        ContinuousAt.comp (g := Real.log) (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖)
          (Real.continuousAt_log hne) hnorm
      exact (continuousAt_const.sub h1).min continuousAt_const
    refine hcont.congr (Filter.eventually_of_mem hmem fun p hp => ?_)
    have hp' : p.1 ≠ p.2 := hp
    simp [logKernelTrunc, hp']


noncomputable def logEnergy (μ : Measure ℂ) : EReal :=
  ((∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ.prod μ) : ℝ≥0∞) : EReal) -
    ((∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μ.prod μ) : ℝ≥0∞) : EReal)


noncomputable def mutualLogEnergy (μ ν : Measure ℂ) : EReal :=
  ((∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ.prod ν) : ℝ≥0∞) : EReal) -
    ((∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μ.prod ν) : ℝ≥0∞) : EReal)


noncomputable def toComplexMeasure {K : Set ℂ} (μ : ProbabilityMeasure K) : Measure ℂ :=
  μ.toMeasure.map ((↑) : K → ℂ)

instance isProbabilityMeasure_toComplexMeasure {K : Set ℂ} (μ : ProbabilityMeasure K) :
    IsProbabilityMeasure (toComplexMeasure μ) := by
  unfold toComplexMeasure
  infer_instance


noncomputable def robinConst (K : Set ℂ) : EReal :=
  ⨅ (μ : ProbabilityMeasure K), logEnergy (toComplexMeasure μ)


noncomputable def logCap (K : Set ℂ) : ℝ :=
  if K.Nonempty ∧ robinConst K ≠ ⊤ ∧ robinConst K ≠ ⊥ then
    Real.exp (-(robinConst K).toReal)
  else 0

lemma logCap_nonneg (K : Set ℂ) : 0 ≤ logCap K := by
  unfold logCap
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl





def extDomain (K : Set ℂ) : Set ℂ :=
  {z ∈ Kᶜ | ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)}


def polyHull (K : Set ℂ) : Set ℂ :=
  (extDomain K)ᶜ

lemma subset_polyHull (K : Set ℂ) : K ⊆ polyHull K := by
  intro z hz hmem
  exact hmem.1 hz

private lemma norm_ofReal_add_one {x : ℝ} (hx : 0 ≤ x) : ‖((x + 1 : ℝ) : ℂ)‖ = x + 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

lemma isConnected_compl_closedBall (R : ℝ) :
    IsConnected {z : ℂ | R < ‖z‖} := by
  by_cases hR : R < 0
  · have : {z : ℂ | R < ‖z‖} = Set.univ := by
      ext z; simp [lt_of_lt_of_le hR (norm_nonneg z)]
    rw [this]; exact isConnected_univ
  · push Not at hR
    have hR1 : R < ‖((R + 1 : ℝ) : ℂ)‖ := by rw [norm_ofReal_add_one hR]; linarith
    have hne : ({z : ℂ | R < ‖z‖}).Nonempty := ⟨((R + 1 : ℝ) : ℂ), hR1⟩
    refine ⟨hne, ?_⟩
    have hpath : IsPathConnected {z : ℂ | R < ‖z‖} := by
      refine ⟨((R + 1 : ℝ) : ℂ), hR1, fun z hz => ?_⟩
      set M := max (R + 1) ‖z‖
      have hM : R < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hM0 : 0 < M := lt_of_le_of_lt hR hM
      have h1 : JoinedIn {w : ℂ | R < ‖w‖} ((R + 1 : ℝ) : ℂ) (M : ℂ) := by
        refine ⟨{
          toFun := fun t => (((1 - (t : ℝ)) * (R + 1) + (t : ℝ) * M : ℝ) : ℂ)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp
        }, fun t => ?_⟩
        change R < ‖(((1 - (t : ℝ)) * (R + 1) + (t : ℝ) * M : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_eq_abs]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hval : R < (1 - (t : ℝ)) * (R + 1) + (t : ℝ) * M := by
          have : R + 1 ≤ M := le_max_left _ _
          nlinarith
        rw [abs_of_pos (lt_of_le_of_lt hR hval)]
        exact hval
      have h2 : JoinedIn {w : ℂ | R < ‖w‖} (M : ℂ) (M * Complex.exp (Complex.arg z * Complex.I)) := by
        refine ⟨{
          toFun := fun t => (M : ℂ) * Complex.exp (((t : ℝ) * Complex.arg z : ℝ) * Complex.I)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp
        }, fun t => ?_⟩
        change R < ‖(M : ℂ) * Complex.exp (((t : ℝ) * Complex.arg z : ℝ) * Complex.I)‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hM
      have h3 : JoinedIn {w : ℂ | R < ‖w‖} (M * Complex.exp (Complex.arg z * Complex.I)) z := by
        have hz_polar : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z :=
          Complex.norm_mul_exp_arg_mul_I z
        refine ⟨{
          toFun := fun t => (((1 - (t : ℝ)) * M + (t : ℝ) * ‖z‖ : ℝ) : ℂ) *
            Complex.exp (Complex.arg z * Complex.I)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp [hz_polar]
        }, fun t => ?_⟩
        change R < ‖(((1 - (t : ℝ)) * M + (t : ℝ) * ‖z‖ : ℝ) : ℂ) *
          Complex.exp (Complex.arg z * Complex.I)‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hval : R < (1 - (t : ℝ)) * M + (t : ℝ) * ‖z‖ := by
          have hMz : ‖z‖ ≤ M := le_max_right _ _
          have hz_gt : R < ‖z‖ := hz
          nlinarith
        rw [abs_of_pos (lt_of_le_of_lt hR hval)]
        exact hval
      exact (h1.trans h2).trans h3
    exact hpath.isConnected.isPreconnected

lemma extDomain_eq_connectedComponentIn {K : Set ℂ} {R : ℝ} (hKR : K ⊆ closedBall (0 : ℂ) R)
    {w₀ : ℂ} (hw₀ : R < ‖w₀‖) :
    extDomain K = connectedComponentIn Kᶜ w₀ := by
  have hsub : {z : ℂ | R < ‖z‖} ⊆ Kᶜ := by
    intro z hz hK
    have hle : ‖z‖ ≤ R := by simpa using hKR hK
    have hgt : R < ‖z‖ := hz
    linarith
  have hw₀_mem : w₀ ∈ Kᶜ := hsub hw₀
  have hcomp_sub : {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn Kᶜ w₀ :=
    (isConnected_compl_closedBall R).isPreconnected.subset_connectedComponentIn hw₀ hsub
  have hunbdd_w₀ : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ w₀) := by
    intro hbdd
    rcases hbdd.subset_closedBall (0 : ℂ) with ⟨M, hM⟩
    set S := max (max R M) 0
    have hS0 : 0 ≤ S := le_max_right _ _
    have hSR : R ≤ S := le_trans (le_max_left R M) (le_max_left _ _)
    have hSM : M ≤ S := le_trans (le_max_right R M) (le_max_left _ _)
    have hpt : ((S + 1 : ℝ) : ℂ) ∈ {z : ℂ | R < ‖z‖} := by
      change R < ‖((S + 1 : ℝ) : ℂ)‖
      rw [norm_ofReal_add_one hS0]
      linarith
    have hle : ‖((S + 1 : ℝ) : ℂ)‖ ≤ M := by simpa using hM (hcomp_sub hpt)
    rw [norm_ofReal_add_one hS0] at hle
    linarith
  ext z
  constructor
  · rintro ⟨hzK, hunbdd⟩
    have hnot : ¬ connectedComponentIn Kᶜ z ⊆ closedBall (0 : ℂ) R := fun h =>
      hunbdd (isBounded_closedBall.subset h)
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨u, hu_comp, hu_not⟩
    have hu_gt : R < ‖u‖ := by
      simp only [mem_closedBall_zero_iff, not_le] at hu_not
      exact hu_not
    have hu_in_w₀ : u ∈ connectedComponentIn Kᶜ w₀ := hcomp_sub hu_gt
    have heq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w₀ :=
      (connectedComponentIn_eq hu_comp).trans (connectedComponentIn_eq hu_in_w₀).symm
    rw [← heq]
    exact mem_connectedComponentIn hzK
  · intro hz
    have hzK : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ w₀ hz
    have heq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w₀ :=
      (connectedComponentIn_eq hz).symm
    exact ⟨hzK, heq ▸ hunbdd_w₀⟩

lemma isOpen_extDomain {K : Set ℂ} (hK : IsCompact K) : IsOpen (extDomain K) := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  have hR0 : R < ‖(((max R 0) + 1 : ℝ) : ℂ)‖ := by
    rw [norm_ofReal_add_one (le_max_right R 0)]
    linarith [le_max_left R 0]
  rw [extDomain_eq_connectedComponentIn hR hR0]
  exact hK.isClosed.isOpen_compl.connectedComponentIn

lemma isConnected_extDomain {K : Set ℂ} (hK : Bornology.IsBounded K) :
    IsConnected (extDomain K) := by
  rcases hK.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  have hR0 : R < ‖(((max R 0) + 1 : ℝ) : ℂ)‖ := by
    rw [norm_ofReal_add_one (le_max_right R 0)]
    linarith [le_max_left R 0]
  rw [extDomain_eq_connectedComponentIn hR hR0]
  have hw₀ : (((max R 0) + 1 : ℝ) : ℂ) ∈ Kᶜ := by
    intro hmem
    have hle : ‖(((max R 0) + 1 : ℝ) : ℂ)‖ ≤ R := by simpa using hR hmem
    linarith
  exact ⟨⟨_, mem_connectedComponentIn hw₀⟩, isPreconnected_connectedComponentIn⟩

lemma polyHull_subset_closedBall {K : Set ℂ} {R : ℝ} (hKR : K ⊆ closedBall (0 : ℂ) R) :
    polyHull K ⊆ closedBall (0 : ℂ) R := by
  intro z hz
  by_contra hnot
  simp only [mem_closedBall_zero_iff, not_le] at hnot
  apply hz
  rw [extDomain_eq_connectedComponentIn hKR hnot]
  refine mem_connectedComponentIn fun hK => ?_
  have hle : ‖z‖ ≤ R := by simpa using hKR hK
  linarith

lemma isCompact_polyHull {K : Set ℂ} (hK : IsCompact K) : IsCompact (polyHull K) := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    (isOpen_extDomain hK).isClosed_compl (polyHull_subset_closedBall hR)

lemma frontier_polyHull_subset {K : Set ℂ} (hK : IsCompact K) :
    frontier (polyHull K) ⊆ K := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  set w₀ : ℂ := (((max R 0) + 1 : ℝ) : ℂ)
  have hR0 : R < ‖w₀‖ := by
    rw [norm_ofReal_add_one (le_max_right R 0)]
    linarith [le_max_left R 0]
  have hΩ : extDomain K = connectedComponentIn Kᶜ w₀ :=
    extDomain_eq_connectedComponentIn hR hR0
  intro z hz
  change z ∈ frontier (extDomain K)ᶜ at hz
  rw [frontier_compl] at hz
  have hz_cl : z ∈ closure (extDomain K) := hz.1
  have hz_not : z ∉ extDomain K := by
    intro hmem
    have h2 : z ∉ interior (extDomain K) := hz.2
    rw [(isOpen_extDomain hK).interior_eq] at h2
    exact h2 hmem
  by_contra hzK
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen z hzK with ⟨ε, hε, hball⟩
  rcases Metric.mem_closure_iff.mp hz_cl ε hε with ⟨y, hyΩ, hyz⟩
  have hy_ball : y ∈ ball z ε := by simpa [dist_comm] using hyz
  have hball_sub : ball z ε ⊆ connectedComponentIn Kᶜ y :=
    (convex_ball z ε).isPreconnected.subset_connectedComponentIn hy_ball hball
  have hy_in : y ∈ connectedComponentIn Kᶜ w₀ := hΩ ▸ hyΩ
  have heq : connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ w₀ :=
    (connectedComponentIn_eq hy_in).symm
  have hz_in : z ∈ extDomain K := by
    rw [hΩ, ← heq]
    exact hball_sub (mem_ball_self hε)
  exact hz_not hz_in



lemma volume_ball_complex (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    volume (ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul (le_of_lt Real.pi_pos), ENNReal.ofReal_pow hr,
    mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm


theorem infLemniscateArea_eq_zero_of_not_isBounded {F : Set ℂ} (hF : ¬ Bornology.IsBounded F) :
    infLemniscateArea F = 0 := by
  rw [infLemniscateArea_eq_zero_iff]
  intro a ha
  have hne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hF (h ▸ Bornology.isBounded_empty)
  rcases hne with ⟨p, hp⟩
  set D₀ : ℝ := max 3 (1 + Real.sqrt (2 * Real.pi / a) + 1)
  have hD₀_gt : 2 < D₀ := by
    have : (3 : ℝ) ≤ D₀ := le_max_left _ _
    linarith
  have hnot : ¬ F ⊆ closedBall p D₀ := fun h => hF (isBounded_closedBall.subset h)
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨q, hq, hqp⟩
  simp only [mem_closedBall, not_le] at hqp
  set D : ℝ := dist q p
  have hD_gt : 2 < D := lt_trans hD₀_gt hqp
  have hD1_pos : 0 < D - 1 := by linarith
  let roots : Fin 2 → ℂ := ![p, q]
  refine ⟨2, by omega, roots, fun j => by fin_cases j <;> assumption, ?_⟩
  have hsub : lemniscate roots ⊆ ball p (D - 1)⁻¹ ∪ ball q (D - 1)⁻¹ := by
    intro z hz
    simp only [lemniscate, Set.mem_ofPred_eq, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul, roots] at hz
    have htri : D ≤ ‖z - p‖ + ‖z - q‖ := by
      have : D = ‖q - p‖ := dist_eq_norm q p
      rw [this]
      calc ‖q - p‖ = ‖(z - p) - (z - q)‖ := by ring_nf
        _ ≤ ‖z - p‖ + ‖z - q‖ := norm_sub_le _ _
    by_cases hle : ‖z - p‖ ≤ ‖z - q‖
    · left
      have hzp1 : ‖z - p‖ < 1 := by
        by_contra h1
        push Not at h1
        have hzq1 : 1 ≤ ‖z - q‖ := le_trans h1 hle
        nlinarith [norm_nonneg (z - p), norm_nonneg (z - q)]
      have hzq_gt : D - 1 < ‖z - q‖ := by linarith
      rw [mem_ball, dist_eq_norm]
      have hzq_pos : 0 < ‖z - q‖ := lt_trans hD1_pos hzq_gt
      calc ‖z - p‖ < 1 / ‖z - q‖ := (lt_div_iff₀ hzq_pos).mpr hz
        _ < 1 / (D - 1) := one_div_lt_one_div_of_lt hD1_pos hzq_gt
        _ = (D - 1)⁻¹ := one_div _
    · right
      push Not at hle
      have hzq1 : ‖z - q‖ < 1 := by
        by_contra h1
        push Not at h1
        have hzp1 : 1 ≤ ‖z - p‖ := le_trans h1 hle.le
        nlinarith [norm_nonneg (z - p), norm_nonneg (z - q)]
      have hzp_gt : D - 1 < ‖z - p‖ := by linarith
      rw [mem_ball, dist_eq_norm]
      have hzp_pos : 0 < ‖z - p‖ := lt_trans hD1_pos hzp_gt
      calc ‖z - q‖ < 1 / ‖z - p‖ := (lt_div_iff₀ hzp_pos).mpr (by rwa [mul_comm])
        _ < 1 / (D - 1) := one_div_lt_one_div_of_lt hD1_pos hzp_gt
        _ = (D - 1)⁻¹ := one_div _
  have hvol_le : volume (lemniscate roots) ≤
      ENNReal.ofReal (2 * Real.pi * ((D - 1)⁻¹) ^ 2) := by
    calc volume (lemniscate roots)
        ≤ volume (ball p (D - 1)⁻¹ ∪ ball q (D - 1)⁻¹) := measure_mono hsub
      _ ≤ volume (ball p (D - 1)⁻¹) + volume (ball q (D - 1)⁻¹) := measure_union_le _ _
      _ = ENNReal.ofReal (Real.pi * ((D - 1)⁻¹) ^ 2) +
            ENNReal.ofReal (Real.pi * ((D - 1)⁻¹) ^ 2) := by
          rw [volume_ball_complex p _ (inv_nonneg.mpr hD1_pos.le),
              volume_ball_complex q _ (inv_nonneg.mpr hD1_pos.le)]
      _ = ENNReal.ofReal (2 * Real.pi * ((D - 1)⁻¹) ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine lt_of_le_of_lt hvol_le (ENNReal.ofReal_lt_ofReal_iff ha |>.mpr ?_)
  have hD1_gt : Real.sqrt (2 * Real.pi / a) < D - 1 := by
    have : 1 + Real.sqrt (2 * Real.pi / a) + 1 ≤ D₀ := le_max_right _ _
    linarith
  have hsq : 2 * Real.pi / a < (D - 1) ^ 2 := by
    have hnn : 0 ≤ 2 * Real.pi / a := by positivity
    calc 2 * Real.pi / a = (Real.sqrt (2 * Real.pi / a)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < (D - 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * Real.pi / a)]
  have hinv : 2 * Real.pi / (D - 1) ^ 2 < a := by
    rw [div_lt_iff₀ (sq_pos_of_pos hD1_pos)]
    have := (div_lt_iff₀ ha).mp hsq
    linarith
  simpa [div_eq_mul_inv, inv_pow] using hinv

end Jsp0863



















open scoped ENNReal NNReal Topology RealInnerProductSpace ComplexConjugate CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

lemma mutualLogEnergy_self (μ : Measure ℂ) : mutualLogEnergy μ μ = logEnergy μ := rfl



lemma ae_norm_sub_le_of_support_closedBall
    (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), ‖p.1 - p.2‖ ≤ 2 * max R 1 := by
  have h1 : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.1 ∈ closedBall (0 : ℂ) R :=
    Measure.quasiMeasurePreserving_fst.ae (by rwa [ae_iff])
  have h2 : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.2 ∈ closedBall (0 : ℂ) R :=
    Measure.quasiMeasurePreserving_snd.ae (by rwa [ae_iff])
  filter_upwards [h1, h2] with p hp1 hp2
  have a1 : ‖p.1‖ ≤ R := by simpa using hp1
  have a2 : ‖p.2‖ ≤ R := by simpa using hp2
  calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add a1 a2
    _ ≤ max R 1 + max R 1 := add_le_add (le_max_left _ _) (le_max_left _ _)
    _ = 2 * max R 1 := by ring



lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    intro x y hx hxy
    have hstep : 1 - Real.exp (-(y - x)) ≤ y - x := by
      have := Real.add_one_le_exp (-(y - x))
      linarith
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfactor : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [hfactor]
    have hnn : 0 ≤ 1 - Real.exp (-(y - x)) := by
      have : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
        ≤ 1 * (1 - Real.exp (-(y - x))) := mul_le_mul_of_nonneg_right hexp_le hnn
      _ = 1 - Real.exp (-(y - x)) := one_mul _
      _ ≤ y - x := hstep
  rcases le_total a b with hab | hba
  · have hpos : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
      have : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonneg hpos, abs_of_nonpos (by linarith), neg_sub]
    exact h1 ha hab
  · have hneg : Real.exp (-a) - Real.exp (-b) ≤ 0 := by
      have : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonpos hneg, neg_sub, abs_of_nonneg (by linarith)]
    exact h1 hb hba


noncomputable def frullaniKernel (M r : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)

lemma frullaniIntegrand_norm_le {r s : ℝ} (hs : 0 < s) :
    ‖(Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)‖ ≤ |r ^ 2 - 1| / 2 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
  have hbound : |Real.exp (-(s * r ^ 2)) - Real.exp (-s)| ≤ |s * r ^ 2 - s| :=
    abs_exp_neg_sub_exp_neg_le (by positivity) hs.le
  have hrew : -s * r ^ 2 = -(s * r ^ 2) := by ring
  rw [hrew]
  calc |Real.exp (-(s * r ^ 2)) - Real.exp (-s)| / (2 * s)
      ≤ |s * r ^ 2 - s| / (2 * s) := div_le_div_of_nonneg_right hbound (by positivity)
    _ = (s * |r ^ 2 - 1|) / (2 * s) := by
        rw [show s * r ^ 2 - s = s * (r ^ 2 - 1) by ring, abs_mul, abs_of_pos hs]
    _ = |r ^ 2 - 1| / 2 := by field_simp [hs.ne']

lemma integrableOn_frullaniIntegrand (M r : ℝ) :
    IntegrableOn (fun s : ℝ => (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s))
      (Set.Ioc 0 M) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := |r ^ 2 - 1| / 2))
    ?_ ?_
  · exact (by fun_prop : Measurable fun s : ℝ =>
      (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact frullaniIntegrand_norm_le hs.1

private lemma pos_of_mem_uIcc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Set.uIcc a b) :
    0 < u :=
  lt_of_lt_of_le (lt_min ha hb) hu.1

set_option maxHeartbeats 3000000 in
lemma frullaniKernel_eq_sub_integral {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    frullaniKernel M r =
      -Real.log r - (1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by
  have hcont_exp : ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id (fun u hu => ne_of_gt hu)
  have hint_ivl : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume a b := by
    intro a b ha hb
    exact (hcont_exp.mono (fun u hu => pos_of_mem_uIcc ha hb hu)).intervalIntegrable
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < M →
      ∫ s in ε..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s) =
        (1 / 2 : ℝ) * ((∫ u in (r ^ 2 * ε)..ε, Real.exp (-u) / u) -
          (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)) := by
    intro ε hε hεM
    have hsplit : ∫ s in ε..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s) =
        (1 / 2 : ℝ) * ((∫ s in ε..M, Real.exp (-s * r ^ 2) / s) -
          (∫ s in ε..M, Real.exp (-s) / s)) := by
      have h1 : IntervalIntegrable (fun s : ℝ => Real.exp (-s * r ^ 2) / s) volume ε M :=
        (ContinuousOn.div (by fun_prop) continuousOn_id
          (fun s hs => (pos_of_mem_uIcc hε hM hs).ne')).intervalIntegrable
      have h2 : IntervalIntegrable (fun s : ℝ => Real.exp (-s) / s) volume ε M :=
        hint_ivl ε M hε hM
      rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    rw [hsplit]
    congr 1
    have hsubst : ∫ s in ε..M, Real.exp (-s * r ^ 2) / s =
        ∫ u in (r ^ 2 * ε)..(r ^ 2 * M), Real.exp (-u) / u := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun u : ℝ => Real.exp (-u) / u) (a := ε) (b := M) (c := r ^ 2)
        (by positivity : r ^ 2 ≠ 0)
      have hrew : (fun s : ℝ => Real.exp (-s * r ^ 2) / s) =
          fun s : ℝ => r ^ 2 * (Real.exp (-(r ^ 2 * s)) / (r ^ 2 * s)) := by
        ext s
        have hr2 : r ^ 2 ≠ 0 := by positivity
        rw [show -s * r ^ 2 = -(r ^ 2 * s) by ring]
        field_simp [hr2]
      rw [hrew, intervalIntegral.integral_const_mul, hcomp, smul_eq_mul]
      field_simp [show r ^ 2 ≠ 0 by positivity]
    rw [hsubst]
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_ivl (r ^ 2 * ε) ε (by positivity) hε) (hint_ivl ε M hε hM)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_ivl (r ^ 2 * ε) (r ^ 2 * M) (by positivity) (by positivity))
      (hint_ivl (r ^ 2 * M) M (by positivity) hM)
    linarith
  have hLHS : Tendsto (fun n : ℕ =>
      ∫ s in (M / ((n : ℝ) + 2))..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s))
      atTop (𝓝 (frullaniKernel M r)) := by
    have hlim : Tendsto (fun n : ℕ => M / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hEq : ∀ n : ℕ,
        ∫ s in (M / ((n : ℝ) + 2))..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s) =
          ∫ s in Set.Ioc 0 M, (Set.Ioc (M / ((n : ℝ) + 2)) M).indicator
            (fun s : ℝ => (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)) s := by
      intro n
      have hle : M / ((n : ℝ) + 2) ≤ M := div_le_self hM.le (by linarith)
      rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        Set.indicator_indicator, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by positivity))]
    simp_rw [hEq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => |r ^ 2 - 1| / 2) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      exact ((by fun_prop : Measurable fun s : ℝ =>
        (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)).indicator measurableSet_Ioc).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hmem : s ∈ Set.Ioc (M / ((n : ℝ) + 2)) M
      · rw [Set.indicator_of_mem hmem]; exact frullaniIntegrand_norm_le hs.1
      · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hev : ∀ᶠ n : ℕ in atTop, M / ((n : ℝ) + 2) < s :=
        (tendsto_order.mp hlim).2 s hs.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hmem : s ∈ Set.Ioc (M / ((n : ℝ) + 2)) M := ⟨hn, hs.2⟩
      exact (Set.indicator_of_mem hmem
        (fun s : ℝ => (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s))).symm
  have hRHS : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * ((∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)),
        Real.exp (-u) / u) - (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)))
      atTop (𝓝 (-Real.log r - (1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)) := by
    have hlim0 : Tendsto (fun n : ℕ => M / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    suffices h1 : Tendsto (fun n : ℕ =>
        ∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)), Real.exp (-u) / u)
        atTop (𝓝 (-2 * Real.log r)) by
      have h2 := (h1.sub (tendsto_const_nhds (x := ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u))).const_mul (1 / 2 : ℝ)
      have heq_lim : (1 / 2 : ℝ) * (-2 * Real.log r - ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u) =
          -Real.log r - (1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by ring
      rwa [heq_lim] at h2
    have hdiff : ∀ n : ℕ,
        |(∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)), Real.exp (-u) / u) -
          (-2 * Real.log r)| ≤ |1 - r ^ 2| * (M / ((n : ℝ) + 2)) := by
      intro n
      set ε := M / ((n : ℝ) + 2)
      have hε : 0 < ε := by positivity
      have hr2ε : 0 < r ^ 2 * ε := by positivity
      have hlog_eq : ∫ u in (r ^ 2 * ε)..ε, (1 : ℝ) / u = -2 * Real.log r := by
        have hzero : (0 : ℝ) ∉ Set.uIcc (r ^ 2 * ε) ε :=
          fun h0 => (pos_of_mem_uIcc hr2ε hε h0).ne' rfl
        rw [integral_one_div hzero, Real.log_div hε.ne' hr2ε.ne',
          Real.log_mul (by positivity) hε.ne', Real.log_pow]
        ring
      have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume (r ^ 2 * ε) ε :=
        hint_ivl (r ^ 2 * ε) ε hr2ε hε
      have hint2 : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u) volume (r ^ 2 * ε) ε :=
        (ContinuousOn.div continuousOn_const continuousOn_id
          (fun u hu => (pos_of_mem_uIcc hr2ε hε hu).ne')).intervalIntegrable
      rw [← hlog_eq, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := r ^ 2 * ε) (b := ε) (f := fun u : ℝ => Real.exp (-u) / u - 1 / u) fun u hu => by
        have hu_pos : 0 < u := pos_of_mem_uIcc hr2ε hε (Set.uIoc_subset_uIcc hu)
        rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hu_pos, div_le_one hu_pos]
        have h1 := abs_exp_neg_sub_exp_neg_le hu_pos.le le_rfl
        simpa [Real.exp_zero, abs_of_pos hu_pos] using h1
      rw [Real.norm_eq_abs] at hnorm
      calc |(∫ u in (r ^ 2 * ε)..ε, (Real.exp (-u) / u - 1 / u))|
          ≤ 1 * |ε - r ^ 2 * ε| := hnorm
        _ = |1 - r ^ 2| * ε := by
            rw [one_mul, show ε - r ^ 2 * ε = (1 - r ^ 2) * ε by ring, abs_mul, abs_of_pos hε]
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have h0 : Tendsto (fun n : ℕ => |1 - r ^ 2| * (M / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using hlim0.const_mul |1 - r ^ 2|
    rcases (Metric.tendsto_atTop.mp h0) δ hδ with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hdiff n
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact lt_of_le_of_lt h1 h2
  have hEq_n : ∀ n : ℕ,
      (∫ s in (M / ((n : ℝ) + 2))..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)) =
        (1 / 2 : ℝ) * ((∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)),
          Real.exp (-u) / u) - (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)) := by
    intro n
    refine h_eps _ (by positivity) ?_
    exact div_lt_self hM (by linarith)
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n => (hEq_n n).symm)

lemma frullaniKernel_bounds_of_le_one {M r : ℝ} (hM : 0 < M) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ frullaniKernel M r ∧ frullaniKernel M r ≤ -Real.log r := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  constructor
  · unfold frullaniKernel
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    have hexp : Real.exp (-s) ≤ Real.exp (-s * r ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    exact div_nonneg (by linarith) (by linarith [hs.1])
  · rw [frullaniKernel_eq_sub_integral hM hr0]
    have hle : r ^ 2 * M ≤ M := by nlinarith
    have hnn : 0 ≤ ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by
      refine intervalIntegral.integral_nonneg hle fun u hu => ?_
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      exact div_nonneg (Real.exp_pos _).le hu_pos.le
    linarith

lemma frullaniKernel_bounds_of_one_le {M r : ℝ} (hM : 0 < M) (hr1 : 1 ≤ r) :
    -Real.log r ≤ frullaniKernel M r ∧ frullaniKernel M r ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  constructor
  · rw [frullaniKernel_eq_sub_integral hM hr0, intervalIntegral.integral_symm M (r ^ 2 * M)]
    have hle : M ≤ r ^ 2 * M := by nlinarith
    have hnn : 0 ≤ ∫ u in M..(r ^ 2 * M), Real.exp (-u) / u := by
      refine intervalIntegral.integral_nonneg hle fun u hu => ?_
      have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
      exact div_nonneg (Real.exp_pos _).le hu_pos.le
    linarith
  · unfold frullaniKernel
    refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
    have hexp : Real.exp (-s * r ^ 2) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.1])

lemma abs_frullaniKernel_le_abs_log {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    |frullaniKernel M r| ≤ |Real.log r| := by
  rcases le_total r 1 with hr1 | hr1
  · have ⟨h1, h2⟩ := frullaniKernel_bounds_of_le_one hM hr hr1
    have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
    rw [abs_of_nonneg h1, abs_of_nonpos hlog]
    exact h2
  · have ⟨h1, h2⟩ := frullaniKernel_bounds_of_one_le hM hr1
    have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
    rw [abs_of_nonpos h2, abs_of_nonneg hlog]
    linarith

lemma tendsto_frullaniKernel {r : ℝ} (hr : 0 < r) :
    Tendsto (fun M : ℝ => frullaniKernel M r) atTop (𝓝 (-Real.log r)) := by
  have hbound : ∀ M : ℝ, 0 < M →
      |frullaniKernel M r - (-Real.log r)| ≤ Real.exp (-(min 1 (r ^ 2)) * M) * |Real.log r| := by
    intro M hM
    rw [frullaniKernel_eq_sub_integral hM hr]
    have hsimp : -Real.log r - (1 / 2 : ℝ) * (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u) -
        -Real.log r = -(1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by ring
    rw [hsimp, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rcases le_total r 1 with hr1 | hr1
    · have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hle : r ^ 2 * M ≤ M := by nlinarith
      have hmin : min 1 (r ^ 2) = r ^ 2 := min_eq_right hr2
      rw [hmin]
      have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume (r ^ 2 * M) M :=
        (ContinuousOn.div (by fun_prop) continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc (by positivity) hM hu).ne')).intervalIntegrable
      have hint2 : IntervalIntegrable (fun u : ℝ => Real.exp (-(r ^ 2 * M)) / u) volume (r ^ 2 * M) M :=
        (ContinuousOn.div continuousOn_const continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc (by positivity) hM hu).ne')).intervalIntegrable
      have hnn : 0 ≤ ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u :=
        intervalIntegral.integral_nonneg hle fun u hu =>
          div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le (by positivity) hu.1).le
      rw [abs_of_nonneg hnn]
      have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 fun u hu => by
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.1])) hu_pos.le
      have heval : ∫ u in (r ^ 2 * M)..M, Real.exp (-(r ^ 2 * M)) / u =
          Real.exp (-(r ^ 2 * M)) * (-2 * Real.log r) := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) hM,
          Real.log_div hM.ne' (by positivity), Real.log_mul (by positivity) hM.ne', Real.log_pow]
        ring
      rw [heval] at hmono
      have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
      rw [abs_of_nonpos hlog, show -(r ^ 2) * M = -(r ^ 2 * M) by ring]
      linarith
    · have hr2 : 1 ≤ r ^ 2 := by nlinarith
      have hle : M ≤ r ^ 2 * M := by nlinarith
      have hmin : min 1 (r ^ 2) = 1 := min_eq_left hr2
      rw [hmin, intervalIntegral.integral_symm M (r ^ 2 * M), abs_neg]
      have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume M (r ^ 2 * M) :=
        (ContinuousOn.div (by fun_prop) continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc hM (by positivity) hu).ne')).intervalIntegrable
      have hint2 : IntervalIntegrable (fun u : ℝ => Real.exp (-M) / u) volume M (r ^ 2 * M) :=
        (ContinuousOn.div continuousOn_const continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc hM (by positivity) hu).ne')).intervalIntegrable
      have hnn : 0 ≤ ∫ u in M..(r ^ 2 * M), Real.exp (-u) / u :=
        intervalIntegral.integral_nonneg hle fun u hu =>
          div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le hM hu.1).le
      rw [abs_of_nonneg hnn]
      have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 fun u hu => by
        have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.1])) hu_pos.le
      have heval : ∫ u in M..(r ^ 2 * M), Real.exp (-M) / u =
          Real.exp (-M) * (2 * Real.log r) := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hM (by positivity),
          Real.log_div (by positivity) hM.ne', Real.log_mul (by positivity) hM.ne', Real.log_pow]
        ring
      rw [heval] at hmono
      have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
      rw [abs_of_nonneg hlog, show -(1 : ℝ) * M = -M by ring]
      linarith
  have hc_pos : 0 < min 1 (r ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hr)
  have hlim : Tendsto (fun M : ℝ => Real.exp (-(min 1 (r ^ 2)) * M) * |Real.log r|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -(min 1 (r ^ 2)) * M) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const |Real.log r|
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hM)
  have h1 := hbound M hMpos
  have h2 := hM₀ M (le_trans (le_max_left _ _) hM)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 h2




noncomputable def charFun (μ : Measure ℂ) (v : ℂ) : ℂ :=
  ∫ z : ℂ, Complex.exp (Complex.I * (⟪z, v⟫ : ℂ)) ∂μ

lemma continuous_charFun (μ : Measure ℂ) [IsFiniteMeasure μ] : Continuous (charFun μ) := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro v
    exact (by fun_prop : Continuous fun z : ℂ =>
      Complex.exp (Complex.I * (⟪z, v⟫ : ℂ))).aestronglyMeasurable
  · intro v
    refine Filter.Eventually.of_forall fun z => ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · refine Filter.Eventually.of_forall fun z => by fun_prop

lemma integrable_rexp_neg_mul_sq_norm_complex {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℂ => Real.exp (-a * ‖v‖ ^ 2)) volume := by
  have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (a : ℂ)) (by simp [ha]) 0 (0 : ℂ)
  refine h1.norm.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma gaussian_fourier_complex {s : ℝ} (hs : 0 < s) (w : ℂ) :
    Real.exp (-s * ‖w‖ ^ 2) =
      (4 * Real.pi * s)⁻¹ *
        (∫ v : ℂ, Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
          Complex.I * (⟪w, v⟫ : ℂ))).re := by
  have hb : 0 < ((((4 * s)⁻¹ : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]
    positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I w
  have hdim : (Module.finrank ℝ ℂ / 2 : ℂ) = 1 := by
    rw [Complex.finrank_real_complex]
    norm_num
  rw [hdim, Complex.cpow_one] at h
  have hpi : (Real.pi : ℂ) / (((4 * s)⁻¹ : ℝ) : ℂ) = ((4 * Real.pi * s : ℝ) : ℂ) := by
    push_cast
    field_simp [hs.ne']
  have hexp : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (((4 * s)⁻¹ : ℝ) : ℂ)) =
      ((-s * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.I_sq]
    push_cast
    field_simp [hs.ne']
  rw [hpi, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  rw [h, Complex.ofReal_re]
  field_simp [hs.ne', Real.pi_ne_zero]


noncomputable def heatDiff (μ₁ μ₂ : Measure ℂ) (s : ℝ) : ℝ :=
  (∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) +
  (∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) -
  2 * (∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂))

lemma heatDiff_eq_fourier (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {s : ℝ} (hs : 0 < s) :
    heatDiff μ₁ μ₂ s =
      (4 * Real.pi * s)⁻¹ *
        ∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 := by
  have hgauss : Integrable (fun v : ℂ => Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_complex (by positivity)
  have hpair : ∀ (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂) =
        (4 * Real.pi * s)⁻¹ *
          ∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun ν₁ v * conj (charFun ν₂ v)).re := by
    intro ν₁ ν₂ _ _
    have hrew : ∀ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) =
        (4 * Real.pi * s)⁻¹ *
          ∫ v : ℂ, (Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
            Complex.I * (⟪p.1 - p.2, v⟫ : ℂ))).re := by
      intro p
      rw [gaussian_fourier_complex hs (p.1 - p.2)]
      congr 1
      have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := ℂ) (b := (((4 * s)⁻¹ : ℝ) : ℂ)) (by simp; positivity) Complex.I (p.1 - p.2)
      exact (Complex.reCLM.integral_comp_comm hint).symm
    simp_rw [hrew]
    rw [integral_const_mul]
    congr 1
    let gfun : (ℂ × ℂ) → ℂ → ℝ := fun p v =>
      (Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
        Complex.I * (⟪p.1 - p.2, v⟫ : ℂ))).re
    have hprod_int : Integrable (Function.uncurry gfun) ((ν₁.prod ν₂).prod volume) := by
      have hdom : Integrable (fun q : (ℂ × ℂ) × ℂ => Real.exp (-(4 * s)⁻¹ * ‖q.2‖ ^ 2))
          ((ν₁.prod ν₂).prod volume) := hgauss.comp_snd (ν₁.prod ν₂)
      refine Integrable.mono' hdom ?_ ?_
      · exact (by fun_prop : Continuous fun q : (ℂ × ℂ) × ℂ =>
          (Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖q.2‖ : ℂ) ^ 2 +
            Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))).re).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun q => ?_
        simp only [Function.uncurry, gfun]
        calc ‖(Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖q.2‖ : ℂ) ^ 2 +
                Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))).re‖
            ≤ ‖Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖q.2‖ : ℂ) ^ 2 +
                Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))‖ := Complex.abs_re_le_norm _
          _ = Real.exp (-(4 * s)⁻¹ * ‖q.2‖ ^ 2) := by
              rw [Complex.norm_exp]
              congr 1
              rw [Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
                Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
              ring
    change ∫ p : ℂ × ℂ, ∫ v : ℂ, gfun p v ∂volume ∂(ν₁.prod ν₂) = _
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hsplit_v : ∀ p : ℂ × ℂ, gfun p v =
        Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) *
          (Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
            conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))).re := by
      intro p
      dsimp [gfun]
      rw [Complex.exp_add, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.re_ofReal_mul]
      congr 2
      have hsub_inn : (v * conj (p.1 - p.2)).re = (v * conj p.1).re - (v * conj p.2).re := by
        rw [map_sub, mul_sub, Complex.sub_re]
      change Complex.exp (Complex.I * ((v * conj (p.1 - p.2)).re : ℂ)) =
        Complex.exp (Complex.I * ((v * conj p.1).re : ℂ)) *
          conj (Complex.exp (Complex.I * ((v * conj p.2).re : ℂ)))
      rw [hsub_inn, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg]
      congr 1
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp_rw [hsplit_v]
    rw [integral_const_mul]
    congr 1
    have hint_c : Integrable (fun p : ℂ × ℂ =>
        Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
          conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))) (ν₁.prod ν₂) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (by fun_prop : Continuous fun p : ℂ × ℂ =>
          Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
            conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun p => ?_
        rw [norm_mul, RCLike.norm_conj, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre_comm := Complex.reCLM.integral_comp_comm hint_c
    change (∫ p : ℂ × ℂ, (Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
      conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))).re ∂(ν₁.prod ν₂)) =
      (∫ p : ℂ × ℂ, Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
        conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ))) ∂(ν₁.prod ν₂)).re at hre_comm
    rw [hre_comm]
    congr 1
    rw [integral_prod_mul (f := fun z : ℂ => Complex.exp (Complex.I * (⟪z, v⟫ : ℂ)))
      (g := fun t : ℂ => conj (Complex.exp (Complex.I * (⟪t, v⟫ : ℂ))))]
    congr 1
    exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (by fun_prop : Continuous fun t : ℂ => Complex.exp (Complex.I * (⟪t, v⟫ : ℂ))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])))
  unfold heatDiff
  rw [hpair μ₁ μ₁, hpair μ₂ μ₂, hpair μ₁ μ₂]
  have hint_g : ∀ (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      Integrable (fun v : ℂ => Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) *
        (charFun ν₁ v * conj (charFun ν₂ v)).re) volume := by
    intro ν₁ ν₂ _ _
    have hcf_bdd : ∀ (ν : Measure ℂ) [IsFiniteMeasure ν] (v : ℂ),
        ‖charFun ν v‖ ≤ (ν Set.univ).toReal := by
      intro ν _ v
      calc ‖charFun ν v‖ ≤ ∫ _z : ℂ, (1 : ℝ) ∂ν := by
            refine norm_integral_le_of_norm_le (integrable_const 1) (Filter.Eventually.of_forall fun z => ?_)
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        _ = (ν Set.univ).toReal := by simp [Measure.real]
    refine Integrable.mono' (hgauss.const_mul ((ν₁ Set.univ).toReal * (ν₂ Set.univ).toReal)) ?_ ?_
    · exact ((by fun_prop : Continuous fun v : ℂ => Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2)).mul
        (Complex.continuous_re.comp ((continuous_charFun ν₁).mul
          (Complex.continuous_conj.comp (continuous_charFun ν₂))))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ((ν₁ Set.univ).toReal * _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ‖(charFun ν₁ v * conj (charFun ν₂ v)).re‖
          ≤ ‖charFun ν₁ v * conj (charFun ν₂ v)‖ := Complex.abs_re_le_norm _
        _ = ‖charFun ν₁ v‖ * ‖charFun ν₂ v‖ := by rw [norm_mul, RCLike.norm_conj]
        _ ≤ (ν₁ Set.univ).toReal * (ν₂ Set.univ).toReal :=
            mul_le_mul (hcf_bdd ν₁ v) (hcf_bdd ν₂ v) (norm_nonneg _) ENNReal.toReal_nonneg
  have hcomb : (4 * Real.pi * s)⁻¹ *
      (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₁ v)).re) +
    (4 * Real.pi * s)⁻¹ *
      (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₂ v * conj (charFun μ₂ v)).re) -
    2 * ((4 * Real.pi * s)⁻¹ *
      (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₂ v)).re)) =
    (4 * Real.pi * s)⁻¹ *
      ((∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₁ v)).re) +
       (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₂ v * conj (charFun μ₂ v)).re) -
       (∫ v : ℂ, 2 * (Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₂ v)).re))) := by
    rw [integral_const_mul]; ring
  rw [hcomb]
  congr 1
  rw [← integral_add (hint_g μ₁ μ₁) (hint_g μ₂ μ₂)]
  have h12 : Integrable (fun v : ℂ =>
      Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₁ v)).re +
      Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₂ v * conj (charFun μ₂ v)).re) volume :=
    (hint_g μ₁ μ₁).add (hint_g μ₂ μ₂)
  rw [← integral_sub h12 ((hint_g μ₁ μ₂).const_mul 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  have hnorm_sq : ∀ a b : ℂ, ‖a - b‖ ^ 2 =
      (a * conj a).re + (b * conj b).re - 2 * (a * conj b).re := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.mul_conj, Complex.normSq_apply]
  rw [hnorm_sq (charFun μ₁ v) (charFun μ₂ v)]
  ring

lemma heatDiff_nonneg (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {s : ℝ} (hs : 0 < s) : 0 ≤ heatDiff μ₁ μ₂ s := by
  rw [heatDiff_eq_fourier μ₁ μ₂ hs]
  refine mul_nonneg (by positivity) ?_
  exact integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)



lemma continuous_heatDiff (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    ContinuousOn (heatDiff μ₁ μ₂) (Set.Ioi 0) := by
  have hcont_pair : ∀ (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ContinuousOn (fun s : ℝ => ∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂))
        (Set.Ioi 0) := by
    intro ν₁ ν₂ _ _
    refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro s _
      exact (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
    · intro s hs
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sq_nonneg _)
    · refine Filter.Eventually.of_forall fun p => ?_
      exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).continuousOn
  unfold heatDiff
  exact ((hcont_pair μ₁ μ₁).add (hcont_pair μ₂ μ₂)).sub ((hcont_pair μ₁ μ₂).const_mul 2)

lemma frullani_quadratic_eq_integral_heatDiff
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {R M : ℝ} (_hM : 0 < M)
    (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    (∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(μ₁.prod μ₁)) +
    (∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(μ₂.prod μ₂)) -
    2 * (∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(μ₁.prod μ₂)) =
      ∫ s in Set.Ioc 0 M, heatDiff μ₁ μ₂ s / (2 * s) := by
  let D : ℝ := 2 * max R 1
  have hpair : ∀ (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      ν₁ (closedBall (0 : ℂ) R)ᶜ = 0 → ν₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
      ∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(ν₁.prod ν₂) =
        ∫ s in Set.Ioc 0 M,
          ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s) := by
    intro ν₁ ν₂ _ _ hs₁ hs₂
    have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hs₁ hs₂
    let ffun : (ℂ × ℂ) → ℝ → ℝ := fun p s =>
      (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)
    have hprod_int : Integrable (Function.uncurry ffun)
        ((ν₁.prod ν₂).prod (volume.restrict (Set.Ioc 0 M))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 M)) :=
        ⟨by simp⟩
      refine Integrable.mono' (integrable_const ((D ^ 2 + 1) / 2)) ?_ ?_
      · exact (by fun_prop : Measurable fun q : (ℂ × ℂ) × ℝ =>
          (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)).aestronglyMeasurable
      · have h1 : ∀ᵐ q : (ℂ × ℂ) × ℝ ∂((ν₁.prod ν₂).prod (volume.restrict (Set.Ioc 0 M))),
            ‖q.1.1 - q.1.2‖ ≤ D := Measure.quasiMeasurePreserving_fst.ae hae
        have h2 : ∀ᵐ q : (ℂ × ℂ) × ℝ ∂((ν₁.prod ν₂).prod (volume.restrict (Set.Ioc 0 M))),
            q.2 ∈ Set.Ioc 0 M := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [h1, h2] with q hp hs
        simp only [Function.uncurry, ffun]
        calc ‖(Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)‖
            ≤ |‖q.1.1 - q.1.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
          _ ≤ (‖q.1.1 - q.1.2‖ ^ 2 + 1) / 2 := by
              gcongr
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
          _ ≤ (D ^ 2 + 1) / 2 := by gcongr
    change (∫ p : ℂ × ℂ, (∫ s in Set.Ioc 0 M, ffun p s) ∂(ν₁.prod ν₂)) = _
    rw [integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    dsimp [ffun]
    rw [integral_div, integral_sub]
    · simp only [integral_const, probReal_univ, one_smul]
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) (sq_nonneg _)
    · exact integrable_const _
  have hint_s : ∀ (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      ν₁ (closedBall (0 : ℂ) R)ᶜ = 0 → ν₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
      IntegrableOn (fun s : ℝ =>
        ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s))
        (Set.Ioc 0 M) volume := by
    intro ν₁ ν₂ _ _ hs₁ hs₂
    have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hs₁ hs₂
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (D ^ 2 + 1) / 2))
      ?_ ?_
    · have hcont : ContinuousOn (fun s : ℝ =>
          ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s))
          (Set.Ioi 0) := by
        have hc1 : ContinuousOn (fun s : ℝ =>
            ∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) (Set.Ioi 0) := by
          refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
            (fun s _ => (by fun_prop : Continuous fun p : ℂ × ℂ =>
              Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable)
            (fun s hs => Filter.Eventually.of_forall fun p => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sq_nonneg _))
            (integrable_const 1)
            (Filter.Eventually.of_forall fun p =>
              (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).continuousOn)
        exact (hc1.sub (by fun_prop)).div (by fun_prop) (fun s hs => by linarith [Set.mem_Ioi.mp hs])
      exact (hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hrew : ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s) =
          ∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂) := by
        rw [integral_div, integral_sub]
        · simp only [integral_const, probReal_univ, one_smul]
        · refine Integrable.mono' (integrable_const (1 : ℝ))
            (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) (sq_nonneg _))
        · exact integrable_const _
      rw [hrew]
      calc ‖∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂)‖
          ≤ ∫ _p : ℂ × ℂ, (D ^ 2 + 1) / 2 ∂(ν₁.prod ν₂) := by
            refine norm_integral_le_of_norm_le (integrable_const _) ?_
            filter_upwards [hae] with p hp
            calc ‖(Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
                ≤ |‖p.1 - p.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
              _ ≤ (‖p.1 - p.2‖ ^ 2 + 1) / 2 := by
                  gcongr
                  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
              _ ≤ (D ^ 2 + 1) / 2 := by gcongr
        _ = (D ^ 2 + 1) / 2 := by simp
  rw [hpair μ₁ μ₁ hsupp₁ hsupp₁, hpair μ₂ μ₂ hsupp₂ hsupp₂, hpair μ₁ μ₂ hsupp₁ hsupp₂,
    ← integral_const_mul,
    ← integral_add (hint_s μ₁ μ₁ hsupp₁ hsupp₁) (hint_s μ₂ μ₂ hsupp₂ hsupp₂)]
  have h12 : IntegrableOn (fun s : ℝ =>
      ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s) +
      ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s))
      (Set.Ioc 0 M) volume := (hint_s μ₁ μ₁ hsupp₁ hsupp₁).add (hint_s μ₂ μ₂ hsupp₂ hsupp₂)
  rw [← integral_sub h12 ((hint_s μ₁ μ₂ hsupp₁ hsupp₂).const_mul 2)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  unfold heatDiff
  ring



lemma lintegral_logPosENN_lt_top (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂) < ⊤ := by
  let D : ℝ := 2 * max R 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hae : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), logPosENN p.1 p.2 ≤ ENNReal.ofReal (Real.log D) := by
    filter_upwards [ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hsupp₁ hsupp₂] with p hdist
    unfold logPosENN
    refine ENNReal.ofReal_le_ofReal (max_le (Real.log_nonneg hD) ?_)
    by_cases h0 : ‖p.1 - p.2‖ = 0
    · rw [h0, Real.log_zero]; exact Real.log_nonneg hD
    · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hdist
  calc ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)
      ≤ ∫⁻ _p : ℂ × ℂ, ENNReal.ofReal (Real.log D) ∂(ν₁.prod ν₂) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (Real.log D) * (ν₁.prod ν₂) Set.univ := by rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma ereal_coe_ennreal_sub_ne_bot (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (a : EReal) - (b : EReal) ≠ ⊥ := by
  by_cases ha : a = ⊤
  · subst ha
    have hb_eq : (b : EReal) = ((b.toReal : ℝ) : EReal) := by
      rw [← EReal.coe_ennreal_toReal hb]
    rw [EReal.coe_ennreal_top, hb_eq]
    simp
  · have ha_eq : (a : EReal) = ((a.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal ha).symm
    have hb_eq : (b : EReal) = ((b.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hb).symm
    rw [ha_eq, hb_eq, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _

private lemma ereal_coe_ennreal_sub_eq_top_iff (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (a : EReal) - (b : EReal) = ⊤ ↔ a = ⊤ := by
  have hb_eq : (b : EReal) = ((b.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hb).symm
  by_cases ha : a = ⊤
  · subst ha
    rw [EReal.coe_ennreal_top, hb_eq]
    simp
  · have ha_eq : (a : EReal) = ((a.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal ha).symm
    rw [ha_eq, hb_eq, ← EReal.coe_sub]
    simp [ha]
    exact EReal.coe_ne_top _

lemma mutualLogEnergy_ne_bot (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    mutualLogEnergy ν₁ ν₂ ≠ ⊥ :=
  ereal_coe_ennreal_sub_ne_bot _ (lintegral_logPosENN_lt_top ν₁ ν₂ hsupp₁ hsupp₂).ne

lemma logEnergy_ne_bot (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) :
    logEnergy μ ≠ ⊥ :=
  mutualLogEnergy_ne_bot μ μ hsupp hsupp

lemma integrable_log_norm_of_mutualLogEnergy_ne_top
    (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin : mutualLogEnergy ν₁ ν₂ ≠ ⊤) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν₁.prod ν₂) ∧
    (∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.1 ≠ p.2) ∧
    (mutualLogEnergy ν₁ ν₂).toReal = -∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂(ν₁.prod ν₂) := by
  have hpos_lt := lintegral_logPosENN_lt_top ν₁ ν₂ hsupp₁ hsupp₂
  have hinv_ne_top : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂) ≠ ⊤ := by
    intro htop
    apply hfin
    unfold mutualLogEnergy
    exact (ereal_coe_ennreal_sub_eq_top_iff _ hpos_lt.ne).mpr htop
  have hinv_lt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂) < ⊤ := hinv_ne_top.lt_top
  have hae_ne : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.1 ≠ p.2 := by
    filter_upwards [ae_lt_top measurable_logInvPosENN hinv_ne_top] with p hp
    intro heq
    simp [logInvPosENN, heq] at hp
  have hint_pos : Integrable (fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)) (ν₁.prod ν₂) := by
    refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ p : ℂ × ℂ, ‖max 0 (Real.log ‖p.1 - p.2‖)‖ₑ = logPosENN p.1 p.2 := fun p => by
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]; rfl
    simp_rw [hrew]
    exact hpos_lt
  have hint_neg : Integrable (fun p : ℂ × ℂ => max 0 (-Real.log ‖p.1 - p.2‖)) (ν₁.prod ν₂) := by
    refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => max 0 (-Real.log ‖p.1 - p.2‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂),
        ‖max 0 (-Real.log ‖p.1 - p.2‖)‖ₑ = logInvPosENN p.1 p.2 := by
      filter_upwards [hae_ne] with p hp
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]
      simp [logInvPosENN, hp]
    rw [lintegral_congr_ae hrew]
    exact hinv_lt
  have hlog_eq : (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) =
      fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖) - max 0 (-Real.log ‖p.1 - p.2‖) := by
    ext p
    rcases le_total 0 (Real.log ‖p.1 - p.2‖) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  have hint : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν₁.prod ν₂) := by
    rw [hlog_eq]; exact hint_pos.sub hint_neg
  refine ⟨hint, hae_ne, ?_⟩
  unfold mutualLogEnergy
  have h1 : (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)).toReal =
      ∫ p : ℂ × ℂ, max 0 (-Real.log ‖p.1 - p.2‖) ∂(ν₁.prod ν₂) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun p : ℂ × ℂ => max 0 (-Real.log ‖p.1 - p.2‖))
      (Filter.Eventually.of_forall fun _ => le_max_left _ _)
      hint_neg.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne] with p hp
    simp [logInvPosENN, hp]
  have h2 : (∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)).toReal =
      ∫ p : ℂ × ℂ, max 0 (Real.log ‖p.1 - p.2‖) ∂(ν₁.prod ν₂) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖))
      (Filter.Eventually.of_forall fun _ => le_max_left _ _)
      hint_pos.aestronglyMeasurable]
    rfl
  rw [← EReal.coe_ennreal_toReal hinv_ne_top, ← EReal.coe_ennreal_toReal hpos_lt.ne,
    ← EReal.coe_sub, EReal.toReal_coe, h1, h2]
  have hsub := integral_sub hint_pos hint_neg
  change (∫ p : ℂ × ℂ, (max 0 (Real.log ‖p.1 - p.2‖) - max 0 (-Real.log ‖p.1 - p.2‖)) ∂(ν₁.prod ν₂)) = _ at hsub
  rw [← hlog_eq] at hsub
  linarith

lemma tendsto_integral_frullaniKernel
    (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin : mutualLogEnergy ν₁ ν₂ ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(ν₁.prod ν₂))
      atTop (𝓝 (mutualLogEnergy ν₁ ν₂).toReal) := by
  obtain ⟨hint, hae_ne, hval⟩ := integrable_log_norm_of_mutualLogEnergy_ne_top ν₁ ν₂ hsupp₁ hsupp₂ hfin
  rw [hval, ← integral_neg]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun p : ℂ × ℂ => |Real.log ‖p.1 - p.2‖|) ?_ hint.norm ?_ ?_
  · intro n
    have hmeas : Measurable (fun p : ℂ × ℂ => frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) := by
      unfold frullaniKernel
      have h1 : Measurable (fun q : (ℂ × ℂ) × ℝ =>
          (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)) := by fun_prop
      exact h1.stronglyMeasurable.integral_prod_right.measurable
    exact hmeas.aestronglyMeasurable
  · intro n
    filter_upwards [hae_ne] with p hp
    rw [Real.norm_eq_abs]
    exact abs_frullaniKernel_le_abs_log (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
  · filter_upwards [hae_ne] with p hp
    exact (tendsto_frullaniKernel (norm_pos_iff.mpr (sub_ne_zero.mpr hp))).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)





theorem mutualLogEnergy_ne_top_and_le
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin₁ : logEnergy μ₁ ≠ ⊤) (hfin₂ : logEnergy μ₂ ≠ ⊤) :
    mutualLogEnergy μ₁ μ₂ ≠ ⊤ ∧
      2 * (mutualLogEnergy μ₁ μ₂).toReal ≤ (logEnergy μ₁).toReal + (logEnergy μ₂).toReal := by
  have hstep : ∀ n : ℕ,
      2 * (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₂)) ≤
        (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁)) +
        (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂)) := by
    intro n
    have hq := frullani_quadratic_eq_integral_heatDiff μ₁ μ₂ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      hsupp₁ hsupp₂
    have hnn : 0 ≤ ∫ s in Set.Ioc 0 ((n : ℝ) + 1), heatDiff μ₁ μ₂ s / (2 * s) :=
      setIntegral_nonneg measurableSet_Ioc fun s hs =>
        div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1])
    linarith
  have hlim₁ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁))
      atTop (𝓝 (logEnergy μ₁).toReal) :=
    tendsto_integral_frullaniKernel μ₁ μ₁ hsupp₁ hsupp₁ hfin₁
  have hlim₂ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂))
      atTop (𝓝 (logEnergy μ₂).toReal) :=
    tendsto_integral_frullaniKernel μ₂ μ₂ hsupp₂ hsupp₂ hfin₂
  have hpos_lt := lintegral_logPosENN_lt_top μ₁ μ₂ hsupp₁ hsupp₂
  have hinv_lt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ₁.prod μ₂) < ⊤ := by
    have hpos_int : Integrable (fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)) (μ₁.prod μ₂) := by
      refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [Real.enorm_eq_ofReal (le_max_left _ _)]
      exact hpos_lt
    have hpt_le : ∀ n : ℕ, ∀ p : ℂ × ℂ,
        max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) ≤
          frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ + max 0 (Real.log ‖p.1 - p.2‖) := by
      intro n p
      rcases le_total ‖p.1 - p.2‖ 1 with h1 | h1
      · have hnn : 0 ≤ frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ := by
          unfold frullaniKernel
          refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
          have : ‖p.1 - p.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.1 - p.2)]
          exact div_nonneg (by linarith [Real.exp_le_exp.mpr (show -s ≤ -s * ‖p.1 - p.2‖ ^ 2 by nlinarith [hs.1])])
            (by linarith [hs.1])
        rw [max_eq_right hnn]
        linarith [le_max_left (0 : ℝ) (Real.log ‖p.1 - p.2‖)]
      · have ⟨hlo, hhi⟩ := frullaniKernel_bounds_of_one_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) h1
        rw [max_eq_left hhi, max_eq_right (Real.log_nonneg h1)]
        linarith
    have hlim_pt : ∀ p : ℂ × ℂ,
        logInvPosENN p.1 p.2 ≤ liminf (fun n : ℕ =>
          ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖))) atTop := by
      intro p
      by_cases heq : p.1 = p.2
      · simp only [logInvPosENN, heq, ↓reduceIte, sub_self, norm_zero]
        suffices htop : Tendsto (fun n : ℕ => frullaniKernel ((n : ℝ) + 1) 0) atTop atTop by
          have h1 : Tendsto (fun n : ℕ =>
              ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) 0))) atTop (𝓝 ⊤) := by
            rw [ENNReal.tendsto_nhds_top_iff_nnreal]
            intro b
            filter_upwards [(tendsto_atTop.mp htop) ((b : ℝ) + 1)] with n hn
            have hlt : (b : ℝ) < max 0 (frullaniKernel ((n : ℝ) + 1) 0) :=
              lt_of_lt_of_le (by linarith) (hn.trans (le_max_right _ _))
            exact (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mpr (by simpa using hlt)
          exact le_of_eq h1.liminf_eq.symm
        have hlb : ∀ n : ℕ, ((1 - Real.exp (-1)) / 2) * Real.log ((n : ℝ) + 1) ≤
            frullaniKernel ((n : ℝ) + 1) 0 := by
          intro n
          unfold frullaniKernel
          have hsub : Set.Ioc (1 : ℝ) ((n : ℝ) + 1) ⊆ Set.Ioc 0 ((n : ℝ) + 1) :=
            Set.Ioc_subset_Ioc_left (by norm_num)
          have hnonneg_on : ∀ s ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
              0 ≤ (Real.exp (-s * 0 ^ 2) - Real.exp (-s)) / (2 * s) := fun s hs => by
            simp only [sq, mul_zero, Real.exp_zero]
            have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
            exact div_nonneg (by linarith) (by linarith [hs.1])
          calc ((1 - Real.exp (-1)) / 2) * Real.log ((n : ℝ) + 1)
              = ∫ s in (1 : ℝ)..((n : ℝ) + 1), ((1 - Real.exp (-1)) / 2) * s⁻¹ := by
                rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by positivity)]
                simp
            _ = ∫ s in Set.Ioc (1 : ℝ) ((n : ℝ) + 1), ((1 - Real.exp (-1)) / 2) * s⁻¹ :=
                intervalIntegral.integral_of_le (by linarith)
            _ ≤ ∫ s in Set.Ioc (1 : ℝ) ((n : ℝ) + 1),
                  (Real.exp (-s * 0 ^ 2) - Real.exp (-s)) / (2 * s) := by
                refine setIntegral_mono_on ?_ ((integrableOn_frullaniIntegrand _ _).mono_set hsub)
                  measurableSet_Ioc fun s hs => ?_
                · have hcont : ContinuousOn (fun s : ℝ => ((1 - Real.exp (-1)) / 2) * s⁻¹)
                      (Set.Icc 1 ((n : ℝ) + 1)) :=
                    continuousOn_const.mul (continuousOn_inv₀.mono fun s hs =>
                      ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))
                  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
                · simp only [sq, mul_zero, Real.exp_zero]
                  have hexp : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [hs.1])
                  have hs0 : 0 < s := by linarith [hs.1]
                  rw [div_eq_mul_inv (1 - Real.exp (-s)), mul_inv, ← mul_assoc, div_eq_mul_inv]
                  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hs0.le)
                  exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
            _ ≤ ∫ s in Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
                  (Real.exp (-s * 0 ^ 2) - Real.exp (-s)) / (2 * s) :=
                setIntegral_mono_set (integrableOn_frullaniIntegrand _ _)
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hnonneg_on s hs)
                  (Filter.Eventually.of_forall hsub)
        have hc : 0 < (1 - Real.exp (-1)) / 2 := by
          have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          linarith
        refine tendsto_atTop_mono hlb ?_
        exact Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      · simp only [logInvPosENN, heq, ↓reduceIte]
        have h1 : Tendsto (fun n : ℕ =>
            ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)))
            atTop (𝓝 (ENNReal.ofReal (max 0 (-Real.log ‖p.1 - p.2‖)))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          exact (continuous_const.max continuous_id).continuousAt.tendsto.comp
            ((tendsto_frullaniKernel (norm_pos_iff.mpr (sub_ne_zero.mpr heq))).comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        exact le_of_eq h1.liminf_eq.symm
    have hfatou : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ₁.prod μ₂) ≤
        liminf (fun n : ℕ => ∫⁻ p : ℂ × ℂ,
          ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)) ∂(μ₁.prod μ₂)) atTop := by
      refine le_trans (lintegral_mono hlim_pt) ?_
      refine lintegral_liminf_le fun n => ?_
      have hmeas : Measurable (fun p : ℂ × ℂ => frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) := by
        unfold frullaniKernel
        exact (by fun_prop : Measurable fun q : (ℂ × ℂ) × ℝ =>
          (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)).stronglyMeasurable.integral_prod_right.measurable
      exact ENNReal.measurable_ofReal.comp (measurable_const.max hmeas)
    have hbdd_seq : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖))
          ∂(μ₁.prod μ₂) ≤ ENNReal.ofReal C := by
      set B := ((logEnergy μ₁).toReal + (logEnergy μ₂).toReal) / 2 + 1 +
        ∫ p : ℂ × ℂ, max 0 (Real.log ‖p.1 - p.2‖) ∂(μ₁.prod μ₂)
      refine ⟨B, ?_⟩
      have hev : ∀ᶠ n : ℕ in atTop,
          (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁)) +
          (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂)) ≤
          (logEnergy μ₁).toReal + (logEnergy μ₂).toReal + 2 :=
        ((tendsto_order.mp (hlim₁.add hlim₂)).2 _ (by linarith)).mono fun _ h => h.le
      filter_upwards [hev] with n hn
      have hint_f : Integrable (fun p : ℂ × ℂ => frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)
          (μ₁.prod μ₂) := by
        let D : ℝ := 2 * max R 1
        have hae := ae_norm_sub_le_of_support_closedBall μ₁ μ₂ hsupp₁ hsupp₂
        refine Integrable.mono' (integrable_const (((n : ℝ) + 1) * ((D ^ 2 + 1) / 2))) ?_ ?_
        · unfold frullaniKernel
          exact (by fun_prop : Measurable fun q : (ℂ × ℂ) × ℝ =>
            (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)).stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
        · filter_upwards [hae] with p hp
          unfold frullaniKernel
          calc ‖∫ s in Set.Ioc 0 ((n : ℝ) + 1), (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
              ≤ ∫ _s in Set.Ioc 0 ((n : ℝ) + 1), (D ^ 2 + 1) / 2 := by
                refine norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                calc ‖(Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
                    ≤ |‖p.1 - p.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
                  _ ≤ (‖p.1 - p.2‖ ^ 2 + 1) / 2 := by
                      gcongr; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
                  _ ≤ (D ^ 2 + 1) / 2 := by gcongr
            _ = ((n : ℝ) + 1) * ((D ^ 2 + 1) / 2) := by
                simp [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hint_max : Integrable (fun p : ℂ × ℂ => max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖))
          (μ₁.prod μ₂) := (integrable_const 0).sup hint_f
      rw [← ofReal_integral_eq_lintegral_ofReal hint_max (Filter.Eventually.of_forall fun _ => le_max_left _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_int : ∫ p : ℂ × ℂ, max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) ∂(μ₁.prod μ₂) ≤
          (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₂)) +
          (∫ p : ℂ × ℂ, max 0 (Real.log ‖p.1 - p.2‖) ∂(μ₁.prod μ₂)) := by
        rw [← integral_add hint_f hpos_int]
        exact integral_mono hint_max (hint_f.add hpos_int) (hpt_le n)
      have hst := hstep n
      have hle_B : ∫ p : ℂ × ℂ, max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) ∂(μ₁.prod μ₂) ≤ B := by
        dsimp only [B]; linarith
      exact hle_B
    rcases hbdd_seq with ⟨C, hC⟩
    have hle_C : liminf (fun n : ℕ => ∫⁻ p : ℂ × ℂ,
        ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)) ∂(μ₁.prod μ₂)) atTop ≤
        ENNReal.ofReal C :=
      Filter.liminf_le_of_frequently_le' hC.frequently
    exact lt_of_le_of_lt (hfatou.trans hle_C) ENNReal.ofReal_lt_top
  have hmut_ne_top : mutualLogEnergy μ₁ μ₂ ≠ ⊤ := by
    unfold mutualLogEnergy
    intro htop
    exact hinv_lt.ne ((ereal_coe_ennreal_sub_eq_top_iff _ hpos_lt.ne).mp htop)
  refine ⟨hmut_ne_top, ?_⟩
  have hlim₁₂ := tendsto_integral_frullaniKernel μ₁ μ₂ hsupp₁ hsupp₂ hmut_ne_top
  exact le_of_tendsto_of_tendsto (hlim₁₂.const_mul 2) (hlim₁.add hlim₂) (Filter.Eventually.of_forall hstep)


theorem measure_eq_of_charFun_eq
    (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hcf : ∀ v : ℂ, charFun μ₁ v = charFun μ₂ v) :
    μ₁ = μ₂ := by
  let K : Set ℂ := closedBall (0 : ℂ) (max R 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK₁ : μ₁ Kᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (closedBall_subset_closedBall (le_max_left R 1))) hsupp₁
  have hK₂ : μ₂ Kᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (closedBall_subset_closedBall (le_max_left R 1))) hsupp₂
  let e : ℂ → C(K, ℂ) := fun v =>
    ⟨fun z => Complex.exp (Complex.I * (⟪(z : ℂ), v⟫ : ℂ)), by fun_prop⟩
  let A : StarSubalgebra ℂ C(K, ℂ) := StarAlgebra.adjoin ℂ (Set.range e)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : ℂ) - (y : ℂ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
    set v : ℂ := ((‖(x : ℂ) - (y : ℂ)‖ ^ 2)⁻¹ : ℝ) • ((x : ℂ) - (y : ℂ))
    refine ⟨e v, ⟨e v, StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range e) ⟨v, rfl⟩, rfl⟩, ?_⟩
    intro heq
    have hdiff : ⟪(x : ℂ) - (y : ℂ), v⟫ = 1 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hne]
    have hratio : Complex.exp (Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      have h1 : Complex.exp (Complex.I * (⟪(x : ℂ), v⟫ : ℂ)) =
          Complex.exp (Complex.I * (⟪(y : ℂ), v⟫ : ℂ)) := heq
      rw [← hdiff, inner_sub_left, Complex.ofReal_sub, mul_sub, Complex.exp_sub, h1,
        div_self (Complex.exp_ne_zero _)]
    rw [Complex.ofReal_one, mul_one, Complex.exp_eq_one_iff] at hratio
    rcases hratio with ⟨n, hn⟩
    have hre : (1 : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have := congr_arg Complex.im hn
      simp only [Complex.I_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero, mul_one, add_zero, zero_mul,
        Complex.re_ofNat, Complex.im_ofNat] at this
      have h2pi : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by simp [Complex.mul_re]
      rwa [h2pi] at this
    have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
    rcases Int.lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
      nlinarith
    · norm_num at hre
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let intK : Measure ℂ → C(K, ℂ) → ℂ := fun μ g =>
    ∫ z : ℂ, (if h : z ∈ K then g ⟨z, h⟩ else 0) ∂μ
  have hlin_int : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ] (g : C(K, ℂ)),
      Integrable (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) μ := by
    intro μ _ g
    refine Integrable.mono' (integrable_const ‖g‖) ?_ ?_
    · have hmeasK : MeasurableSet K := isClosed_closedBall.measurableSet
      have hcont : ContinuousOn (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) K := by
        intro z hz
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        rcases Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := ⟨z, hz⟩)) ε hε with ⟨δ, hδ, hball⟩
        refine ⟨δ, hδ, fun x hx hxz => ?_⟩
        simp only [hx, hz, ↓reduceDIte]
        exact hball (by simpa [Subtype.dist_eq] using hxz)
      have hEq : (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) =
          K.indicator (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) := by
        ext z; by_cases hz : z ∈ K <;> simp [hz]
      rw [hEq]
      exact (aestronglyMeasurable_indicator_iff hmeasK).mpr (hcont.aestronglyMeasurable hmeasK)
    · refine Filter.Eventually.of_forall fun z => ?_
      split_ifs with hz
      · exact g.norm_coe_le_norm ⟨z, hz⟩
      · rw [norm_zero]; exact norm_nonneg g
  have hint_eq_on_A : ∀ g : C(K, ℂ), g ∈ A → intK μ₁ g = intK μ₂ g := by
    have hgen : ∀ v : ℂ, intK μ₁ (e v) = intK μ₂ (e v) := by
      intro v
      have h1 : intK μ₁ (e v) = charFun μ₁ v := by
        unfold intK charFun
        refine integral_congr_ae ?_
        have hmem : ∀ᵐ z ∂μ₁, z ∈ K := by rwa [ae_iff]
        filter_upwards [hmem] with z hz
        simp [hz, e]
      have h2 : intK μ₂ (e v) = charFun μ₂ v := by
        unfold intK charFun
        refine integral_congr_ae ?_
        have hmem : ∀ᵐ z ∂μ₂, z ∈ K := by rwa [ae_iff]
        filter_upwards [hmem] with z hz
        simp [hz, e]
      rw [h1, h2, hcf v]
    let S : StarSubalgebra ℂ C(K, ℂ) :=
      { toSubalgebra :=
          { carrier := (Submodule.span ℂ (Set.range e) : Set C(K, ℂ))
            mul_mem' := by
              intro f g hf hg
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
              · rintro _ ⟨v, rfl⟩
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
                · rintro _ ⟨w, rfl⟩
                  have hmul : e v * e w = e (v + w) := by
                    ext z
                    change Complex.exp (Complex.I * (⟪(z : ℂ), v⟫ : ℂ)) *
                        Complex.exp (Complex.I * (⟪(z : ℂ), w⟫ : ℂ)) =
                      Complex.exp (Complex.I * (⟪(z : ℂ), v + w⟫ : ℂ))
                    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
                  rw [hmul]
                  exact Submodule.subset_span ⟨v + w, rfl⟩
                · simp
                · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
                · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
              · simp
              · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
              · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
            one_mem' := by
              have h1 : (1 : C(K, ℂ)) = e 0 := by ext z; simp [e]
              rw [h1]
              exact Submodule.subset_span ⟨0, rfl⟩
            zero_mem' := Submodule.zero_mem _, add_mem' := Submodule.add_mem _
            algebraMap_mem' := fun c => by
              have hc : algebraMap ℂ C(K, ℂ) c = c • e 0 := by ext z; simp [e]
              rw [hc]
              exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩) }
        star_mem' := by
          intro f hf
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
          · rintro _ ⟨v, rfl⟩
            have hst : star (e v) = e (-v) := by
              ext z
              simp only [ContinuousMap.coe_star, Pi.star_apply, Complex.star_def, e,
                ContinuousMap.coe_mk, ← Complex.exp_conj, map_mul, Complex.conj_I,
                Complex.conj_ofReal, inner_neg_right, Complex.ofReal_neg, mul_neg, neg_mul]
            rw [hst]
            exact Submodule.subset_span ⟨-v, rfl⟩
          · simp
          · intro x y _ _ hx hy; rw [star_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ _ hx }
    have hAS : A ≤ S := StarAlgebra.adjoin_le (fun _ hx => Submodule.subset_span hx)
    intro g hg
    have hgS : g ∈ Submodule.span ℂ (Set.range e) := hAS hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hgS
    · rintro _ ⟨v, rfl⟩; exact hgen v
    · simp [intK]
    · intro x y _ _ hx hy
      have hadd : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], intK μ (x + y) = intK μ x + intK μ y := by
        intro μ _
        unfold intK
        rw [← integral_add (hlin_int μ x) (hlin_int μ y)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs <;> simp
      rw [hadd μ₁, hadd μ₂, hx, hy]
    · intro c x _ hx
      have hsmul : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], intK μ (c • x) = c • intK μ x := by
        intro μ _
        unfold intK
        rw [← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs <;> simp
      rw [hsmul μ₁, hsmul μ₂, hx]
  have hint_eq_all : ∀ g : C(K, ℂ), intK μ₁ g = intK μ₂ g := by
    intro g
    have hg_cl : g ∈ closure (A : Set C(K, ℂ)) := by
      have : g ∈ A.topologicalClosure := by rw [hdense]; trivial
      exact this
    have hlip : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ] (f₁ f₂ : C(K, ℂ)),
        ‖intK μ f₁ - intK μ f₂‖ ≤ (μ Set.univ).toReal * ‖f₁ - f₂‖ := by
      intro μ _ f₁ f₂
      have hdiff : intK μ f₁ - intK μ f₂ =
          ∫ z : ℂ, (if h : z ∈ K then (f₁ - f₂) ⟨z, h⟩ else 0) ∂μ := by
        unfold intK
        rw [← integral_sub (hlin_int μ f₁) (hlin_int μ f₂)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs <;> simp
      rw [hdiff]
      calc ‖∫ z : ℂ, (if h : z ∈ K then (f₁ - f₂) ⟨z, h⟩ else 0) ∂μ‖
          ≤ ∫ _z : ℂ, ‖f₁ - f₂‖ ∂μ := by
            refine norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
            split_ifs with hz
            · exact (f₁ - f₂).norm_coe_le_norm ⟨z, hz⟩
            · rw [norm_zero]; exact norm_nonneg _
        _ = (μ Set.univ).toReal * ‖f₁ - f₂‖ := by simp [Measure.real]
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    rw [zero_add]
    set C := (μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal + 1
    have hC : 0 < C := by positivity
    rcases Metric.mem_closure_iff.mp hg_cl (ε / C) (by positivity) with ⟨h, hhA, hdist⟩
    rw [dist_eq_norm] at hdist
    have h1 := hlip μ₁ g h
    have h2 := hlip μ₂ h g
    have heq := hint_eq_on_A h hhA
    calc ‖intK μ₁ g - intK μ₂ g‖
        = ‖(intK μ₁ g - intK μ₁ h) + (intK μ₂ h - intK μ₂ g)‖ := by rw [heq]; ring_nf
      _ ≤ ‖intK μ₁ g - intK μ₁ h‖ + ‖intK μ₂ h - intK μ₂ g‖ := norm_add_le _ _
      _ ≤ (μ₁ Set.univ).toReal * ‖g - h‖ + (μ₂ Set.univ).toReal * ‖h - g‖ := add_le_add h1 h2
      _ = ((μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal) * ‖g - h‖ := by rw [norm_sub_rev h g]; ring
      _ ≤ C * (ε / C) := mul_le_mul (by linarith) hdist.le (norm_nonneg _) hC.le
      _ = ε := mul_div_cancel₀ ε hC.ne'
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  let g : C(K, ℂ) := ⟨fun z => (f (z : ℂ) : ℂ), Complex.continuous_ofReal.comp (f.continuous.comp continuous_subtype_val)⟩
  have hre : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], μ Kᶜ = 0 →
      (intK μ g).re = ∫ z : ℂ, f z ∂μ := by
    intro μ _ hK
    have hEq : intK μ g = ∫ z : ℂ, (f z : ℂ) ∂μ := by
      unfold intK
      refine integral_congr_ae ?_
      have hmem : ∀ᵐ z ∂μ, z ∈ K := by rwa [ae_iff]
      filter_upwards [hmem] with z hz
      simp [hz, g]
    rw [hEq]
    have hint : Integrable (fun z : ℂ => (f z : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    have := Complex.reCLM.integral_comp_comm hint
    simpa using this.symm
  rw [← hre μ₁ hK₁, ← hre μ₂ hK₂, hint_eq_all g]



theorem eq_of_energy_diff_eq_zero
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin₁ : logEnergy μ₁ ≠ ⊤) (hfin₂ : logEnergy μ₂ ≠ ⊤)
    (hzero : (logEnergy μ₁).toReal + (logEnergy μ₂).toReal -
      2 * (mutualLogEnergy μ₁ μ₂).toReal = 0) :
    μ₁ = μ₂ := by
  have hmut_ne_top := (mutualLogEnergy_ne_top_and_le μ₁ μ₂ hsupp₁ hsupp₂ hfin₁ hfin₂).1
  have hlim₁ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁))
      atTop (𝓝 (logEnergy μ₁).toReal) :=
    tendsto_integral_frullaniKernel μ₁ μ₁ hsupp₁ hsupp₁ hfin₁
  have hlim₂ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂))
      atTop (𝓝 (logEnergy μ₂).toReal) :=
    tendsto_integral_frullaniKernel μ₂ μ₂ hsupp₂ hsupp₂ hfin₂
  have hlim₁₂ := tendsto_integral_frullaniKernel μ₁ μ₂ hsupp₁ hsupp₂ hmut_ne_top
  have hlim_q : Tendsto (fun n : ℕ => ∫ s in Set.Ioc 0 ((n : ℝ) + 1), heatDiff μ₁ μ₂ s / (2 * s))
      atTop (𝓝 0) := by
    have hcomb := ((hlim₁.add hlim₂).sub (hlim₁₂.const_mul 2)).congr (fun (n : ℕ) =>
      frullani_quadratic_eq_integral_heatDiff μ₁ μ₂ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        hsupp₁ hsupp₂)
    rwa [hzero] at hcomb

  have hint_heat : ∀ M : ℝ, 0 < M →
      IntegrableOn (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) (Set.Ioc 0 M) volume := by
    intro M _
    let D : ℝ := 2 * max R 1
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * (D ^ 2 + 1)))
      ((((continuous_heatDiff μ₁ μ₂).div (by fun_prop) (fun s hs => by linarith [Set.mem_Ioi.mp hs])).mono
        Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpair_bd : ∀ (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
        ν₁ (closedBall (0 : ℂ) R)ᶜ = 0 → ν₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
        |((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s)| ≤
          (D ^ 2 + 1) / 2 := by
      intro ν₁ ν₂ _ _ hs₁ hs₂
      have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hs₁ hs₂
      have hrew : ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s) =
          ∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂) := by
        rw [integral_div, integral_sub]
        · simp only [integral_const, probReal_univ, one_smul]
        · refine Integrable.mono' (integrable_const (1 : ℝ))
            (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) (sq_nonneg _))
        · exact integrable_const _
      rw [hrew, ← Real.norm_eq_abs]
      calc ‖∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂)‖
          ≤ ∫ _p : ℂ × ℂ, (D ^ 2 + 1) / 2 ∂(ν₁.prod ν₂) := by
            refine norm_integral_le_of_norm_le (integrable_const _) ?_
            filter_upwards [hae] with p hp
            calc ‖(Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
                ≤ |‖p.1 - p.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
              _ ≤ (‖p.1 - p.2‖ ^ 2 + 1) / 2 := by
                  gcongr; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
              _ ≤ (D ^ 2 + 1) / 2 := by gcongr
        _ = (D ^ 2 + 1) / 2 := by simp
    rw [Real.norm_eq_abs]
    have hrew : heatDiff μ₁ μ₂ s / (2 * s) =
        ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s) +
        ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s) -
        2 * (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂)) - Real.exp (-s)) / (2 * s)) := by
      unfold heatDiff; ring
    rw [hrew]
    have b1 := hpair_bd μ₁ μ₁ hsupp₁ hsupp₁
    have b2 := hpair_bd μ₂ μ₂ hsupp₂ hsupp₂
    have b3 := hpair_bd μ₁ μ₂ hsupp₁ hsupp₂
    have htri := abs_sub_le
      (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s) +
       ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s))
      0
      (2 * (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂)) - Real.exp (-s)) / (2 * s)))
    have htri2 := abs_add_le
      (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s))
      (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  have hzero_int : ∫ s in Set.Ioc (0 : ℝ) 2, heatDiff μ₁ μ₂ s / (2 * s) = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioc fun s hs =>
      div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1]))
    refine ge_of_tendsto hlim_q ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hle : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    refine setIntegral_mono_set (hint_heat ((n : ℝ) + 1) (by positivity)) ?_
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hle))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1])
  have h1 : heatDiff μ₁ μ₂ 1 = 0 := by
    have hsub : Set.Ioc (1 / 2 : ℝ) 2 ⊆ Set.Ioc (0 : ℝ) 2 := Set.Ioc_subset_Ioc_left (by norm_num)
    have hcont_ivl : ContinuousOn (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) (Set.Icc (1 / 2 : ℝ) 2) :=
      ((continuous_heatDiff μ₁ μ₂).div (by fun_prop) (fun s hs => by linarith [Set.mem_Ioi.mp hs])).mono
        (fun s hs => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hs.1)
    have hint_sub : IntegrableOn (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) (Set.Ioc (1 / 2 : ℝ) 2) volume :=
      hcont_ivl.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hzero_sub : ∫ s in Set.Ioc (1 / 2 : ℝ) 2, heatDiff μ₁ μ₂ s / (2 * s) = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioc fun s hs =>
        div_nonneg (heatDiff_nonneg μ₁ μ₂ (lt_trans (by norm_num) hs.1)) (by linarith [hs.1]))
      rw [← hzero_int]
      refine setIntegral_mono_set (hint_heat 2 (by norm_num)) ?_ (Filter.Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1])
    by_contra hne
    have hpos : 0 < heatDiff μ₁ μ₂ 1 / (2 * 1) :=
      div_pos (lt_of_le_of_ne (heatDiff_nonneg μ₁ μ₂ zero_lt_one) (Ne.symm hne)) (by norm_num)
    have hcont1 : ContinuousAt (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) 1 :=
      hcont_ivl.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rcases Metric.continuousAt_iff.mp hcont1 (heatDiff μ₁ μ₂ 1 / 4) (by linarith) with ⟨δ, hδ, hball⟩
    set ε := min (δ / 2) (1 / 4 : ℝ)
    have hε : 0 < ε := lt_min (by positivity) (by norm_num)
    have hIoc_sub : Set.Ioc (1 - ε) (1 + ε) ⊆ Set.Ioc (1 / 2 : ℝ) 2 := fun s hs => by
      have : ε ≤ 1 / 4 := min_le_right _ _
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hpos_int : 0 < ∫ s in Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ s / (2 * s) := by
      have hge : ∀ s ∈ Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ 1 / 4 ≤ heatDiff μ₁ μ₂ s / (2 * s) := by
        intro s hs
        have hdist : dist s 1 < δ := by
          rw [Real.dist_eq, abs_lt]
          have : ε ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2]
        have := hball hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_sub.mono_set hIoc_sub) measurableSet_Ioc hge
      have hconst : ∫ _s in Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ 1 / 4 =
          (2 * ε) * (heatDiff μ₁ μ₂ 1 / 4) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          show 1 + ε - (1 - ε) = 2 * ε by ring,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * ε), smul_eq_mul]
      rw [hconst] at hmono
      have : 0 < (2 * ε) * (heatDiff μ₁ μ₂ 1 / 4) := by nlinarith
      linarith
    have hle_zero : ∫ s in Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ s / (2 * s) ≤ 0 := by
      rw [← hzero_sub]
      refine setIntegral_mono_set hint_sub ?_ (Filter.Eventually.of_forall hIoc_sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact div_nonneg (heatDiff_nonneg μ₁ μ₂ (lt_trans (by norm_num) hs.1)) (by linarith [hs.1])
    linarith
  rw [heatDiff_eq_fourier μ₁ μ₂ zero_lt_one] at h1
  have hint_zero : ∫ v : ℂ, Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) *
      ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with hpi | h
    · exfalso; exact inv_ne_zero (by positivity) hpi
    · exact h
  have hcf_eq : ∀ v : ℂ, charFun μ₁ v = charFun μ₂ v := by
    have hcont : Continuous (fun v : ℂ =>
        Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2) :=
      (by fun_prop : Continuous fun v : ℂ => Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2)).mul
        ((continuous_norm.comp ((continuous_charFun μ₁).sub (continuous_charFun μ₂))).pow 2)
    have hint_v : Integrable (fun v : ℂ =>
        Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2) volume := by
      have hgauss : Integrable (fun v : ℂ => Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2)) volume :=
        integrable_rexp_neg_mul_sq_norm_complex (by positivity)
      refine Integrable.mono' (hgauss.const_mul 4) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have h1 : ‖charFun μ₁ v‖ ≤ 1 := by
        calc ‖charFun μ₁ v‖ ≤ ∫ _z : ℂ, (1 : ℝ) ∂μ₁ :=
              norm_integral_le_of_norm_le (integrable_const 1) (Filter.Eventually.of_forall fun z => by
                rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
          _ = 1 := by simp
      have h2 : ‖charFun μ₂ v‖ ≤ 1 := by
        calc ‖charFun μ₂ v‖ ≤ ∫ _z : ℂ, (1 : ℝ) ∂μ₂ :=
              norm_integral_le_of_norm_le (integrable_const 1) (Filter.Eventually.of_forall fun z => by
                rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
          _ = 1 := by simp
      have h3 : ‖charFun μ₁ v - charFun μ₂ v‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith)
      have hsq : ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (charFun μ₁ v - charFun μ₂ v)]
      calc Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2
          ≤ Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * 4 :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = 4 * Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) := mul_comm _ _
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun v => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hint_v).mp hint_zero
    have hall : ∀ v : ℂ, Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) *
        ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 = 0 :=
      fun v => (hcont.ae_eq_iff_eq volume continuous_const).mp hae |> fun h => congr_fun h v
    intro v
    have hv := hall v
    rcases mul_eq_zero.mp hv with hexp | hsq
    · exact absurd hexp (Real.exp_pos _).ne'
    · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
      exact hsq
  exact measure_eq_of_charFun_eq μ₁ μ₂ hsupp₁ hsupp₂ hcf_eq

end Jsp0863




















open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863




noncomputable def truncLog (L : ℝ) (z t : ℂ) : ℝ :=
  if z = t then -L else max (Real.log ‖z - t‖) (-L)

lemma continuous_truncLog (L : ℝ) : Continuous (fun p : ℂ × ℂ => truncLog L p.1 p.2) := by
  have hrew : (fun p : ℂ × ℂ => truncLog L p.1 p.2) =
      fun p : ℂ × ℂ => -logKernelTrunc 1 L p.1 p.2 := by
    ext p
    unfold truncLog logKernelTrunc
    split_ifs with heq
    · rfl
    · simp only [Real.log_one, zero_sub]
      rcases le_total (-Real.log ‖p.1 - p.2‖) L with h | h
      · rw [min_eq_left h, neg_neg, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]
  rw [hrew]
  exact (continuous_logKernelTrunc 1 L zero_lt_one).neg

lemma truncLog_ge_log {L : ℝ} {z t : ℂ} (hzt : z ≠ t) :
    Real.log ‖z - t‖ ≤ truncLog L z t := by
  simp [truncLog, hzt]

lemma truncLog_sub_log_eq_max {L : ℝ} {z t : ℂ} (hzt : z ≠ t) :
    truncLog L z t - Real.log ‖z - t‖ = max 0 (-L - Real.log ‖z - t‖) := by
  simp only [truncLog, hzt, ↓reduceIte]
  rcases le_total (Real.log ‖z - t‖) (-L) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, sub_self, max_eq_left (by linarith)]

private lemma tendsto_mul_log_nhdsGT_zero_aux :
    Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto (fun r : ℝ => 2 * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous (fun r : ℝ => 2 * Real.sqrt r) := by fun_prop
    have h0 := (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h0
  rw [Metric.tendsto_nhds] at hsqrt ⊢
  intro ε hε
  filter_upwards [hsqrt ε hε, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  rw [Real.dist_eq, sub_zero] at hr ⊢
  have hr0 : 0 < r := hIoo.1
  have hr1 : r < 1 := hIoo.2
  have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1.le
  have habs : |r * Real.log r| = -r * Real.log r := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr0.le hlog_neg)]; ring
  have hle : -r * Real.log r ≤ 2 * Real.sqrt r := by
    have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hlog_inv : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)).trans (by linarith)
    have hlog_eq : -Real.log r = 2 * Real.log (Real.sqrt r)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt hr0.le]; ring
    calc -r * Real.log r = r * (-Real.log r) := by ring
      _ = r * (2 * Real.log (Real.sqrt r)⁻¹) := by rw [hlog_eq]
      _ ≤ r * (2 * (Real.sqrt r)⁻¹) := by gcongr
      _ = 2 * (r * (Real.sqrt r)⁻¹) := by ring
      _ = 2 * Real.sqrt r := by
          congr 1
          rw [mul_inv_eq_iff_eq_mul₀ hs_pos.ne', Real.mul_self_sqrt hr0.le]
  rw [abs_of_nonneg (by positivity)] at hr
  linarith


lemma lintegral_radial_log_tail (L : ℝ) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * ENNReal.ofReal (max 0 (-L - Real.log r)) =
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-2 * L)) := by
  set a : ℝ := Real.exp (-L)
  have ha : 0 < a := Real.exp_pos _
  have hrestrict : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * ENNReal.ofReal (max 0 (-L - Real.log r)) =
      ∫⁻ r in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (r * (-L - Real.log r)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hr0 : 0 < r
    · by_cases hra : r ≤ a
      · have hlog : Real.log r ≤ -L := by
          have := Real.log_le_log hr0 hra
          rwa [Real.log_exp] at this
        have hmem_Ioc : r ∈ Set.Ioc 0 a := ⟨hr0, hra⟩
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
            Set.indicator_of_mem hmem_Ioc,
            max_eq_right (by linarith : 0 ≤ -L - Real.log r),
            ENNReal.ofReal_mul hr0.le]
      · push Not at hra
        have hlog : -L < Real.log r := by
          have := Real.log_lt_log ha hra
          rwa [Real.log_exp] at this
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
            Set.indicator_of_notMem (fun h : r ∈ Set.Ioc 0 a => not_le.mpr hra h.2),
            max_eq_left (by linarith), ENNReal.ofReal_zero, mul_zero]
    · rw [Set.indicator_of_notMem (fun h : r ∈ Set.Ioi (0 : ℝ) => hr0 h),
          Set.indicator_of_notMem (fun h : r ∈ Set.Ioc 0 a => hr0 h.1)]
  rw [hrestrict]
  let F : ℝ → ℝ := fun r => -(r ^ 2 / 2) * (L + Real.log r - 1 / 2)
  have hderiv : ∀ r > 0, HasDerivAt F (r * (-L - Real.log r)) r := by
    intro r hr
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-r) r := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
      have hdiv : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-(2 * r ^ (2 - 1) / 2)) r :=
        (hsq.div_const 2).neg
      convert hdiv using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => L + Real.log x - 1 / 2) (r⁻¹) r := by
      have := ((hasDerivAt_const r L).add (Real.hasDerivAt_log hr.ne')).sub_const (1 / 2 : ℝ)
      simpa using this
    have h3 := h1.mul h2
    have hEq : -r * (L + Real.log r - 1 / 2) + -(r ^ 2 / 2) * r⁻¹ = r * (-L - Real.log r) := by
      have hr0 : r ≠ 0 := hr.ne'
      have hmul : -(r ^ 2 / 2) * r⁻¹ = -(r / 2) := by field_simp [hr0]
      rw [hmul]; ring
    exact hEq ▸ h3
  have hFa : F a = (1 / 4 : ℝ) * Real.exp (-2 * L) := by
    dsimp [F, a]
    rw [Real.log_exp, ← Real.exp_nat_mul]
    have : (2 : ℕ) * (-L) = -2 * L := by push_cast; ring
    rw [this]; ring
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog := tendsto_mul_log_nhdsGT_zero_aux
    have ha1 : Tendsto (fun r : ℝ => -(r ^ 2 / 2) * (L - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => -(r ^ 2 / 2) * (L - 1 / 2)) := by fun_prop
      have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h0
    have hr2 : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => r / 2) := by fun_prop
      have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h0
    have ha2 : Tendsto (fun r : ℝ => (r / 2) * (r * Real.log r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hr2.mul hlog
    have hsub : Tendsto (fun r : ℝ => -(r ^ 2 / 2) * (L - 1 / 2) - (r / 2) * (r * Real.log r))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ha1.sub ha2
    refine hsub.congr fun r => ?_
    dsimp [F]; ring
  have hε_int : ∀ n : ℕ,
      ∫⁻ r in Set.Ioc (a / ((n : ℝ) + 2)) a, ENNReal.ofReal (r * (-L - Real.log r)) =
        ENNReal.ofReal (F a - F (a / ((n : ℝ) + 2))) := by
    intro n
    set ε := a / ((n : ℝ) + 2)
    have hε : 0 < ε := by positivity
    have hεa : ε ≤ a := div_le_self ha.le (by linarith)
    have hcont : ContinuousOn (fun r : ℝ => r * (-L - Real.log r)) (Set.Icc ε a) := by
      refine continuousOn_id.mul (continuousOn_const.sub ?_)
      exact ContinuousOn.log continuousOn_id fun r hr => ne_of_gt (lt_of_lt_of_le hε hr.1)
    have hnn : ∀ r ∈ Set.Ioc ε a, 0 ≤ r * (-L - Real.log r) := fun r hr => by
      have hr0 : 0 < r := lt_trans hε hr.1
      have hlog : Real.log r ≤ -L := by
        have := Real.log_le_log hr0 hr.2; rwa [Real.log_exp] at this
      exact mul_nonneg hr0.le (by linarith)
    have hint : IntegrableOn (fun r : ℝ => r * (-L - Real.log r)) (Set.Ioc ε a) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hnn r hr)]
    congr 1
    rw [← intervalIntegral.integral_of_le hεa]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hderiv r (lt_of_lt_of_le hε (Set.uIcc_of_le hεa ▸ hr).1))
      (hcont.intervalIntegrable_of_Icc hεa)
  have hmono_lim : Tendsto (fun n : ℕ =>
      ∫⁻ r in Set.Ioc (a / ((n : ℝ) + 2)) a, ENNReal.ofReal (r * (-L - Real.log r)))
      atTop (𝓝 (∫⁻ r in Set.Ioc 0 a, ENNReal.ofReal (r * (-L - Real.log r)))) := by
    have hEq : ∀ n : ℕ,
        ∫⁻ r in Set.Ioc (a / ((n : ℝ) + 2)) a, ENNReal.ofReal (r * (-L - Real.log r)) =
          ∫⁻ r in Set.Ioc 0 a, (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
            (fun r => ENNReal.ofReal (r * (-L - Real.log r))) r := by
      intro n
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        Set.indicator_indicator, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by positivity))]
    simp_rw [hEq]
    have hlim0 : Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmon : Monotone (fun n : ℕ => (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
        (fun r => ENNReal.ofReal (r * (-L - Real.log r)))) := by
      intro m n hmn r
      refine Set.indicator_le_indicator_of_subset ?_ (fun _ => bot_le) r
      refine Set.Ioc_subset_Ioc_left ?_
      exact div_le_div_of_nonneg_left ha.le (by positivity) (by gcongr)
    have hsup : ∀ r ∈ Set.Ioc (0 : ℝ) a,
        (⨆ n : ℕ, (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
          (fun r => ENNReal.ofReal (r * (-L - Real.log r))) r) =
          ENNReal.ofReal (r * (-L - Real.log r)) := by
      intro r hr
      apply le_antisymm
      · exact iSup_le fun n => Set.indicator_le_self _ _ r
      · rcases ((tendsto_order.mp hlim0).2 r hr.1).exists with ⟨n, hn⟩
        have hmem : r ∈ Set.Ioc (a / ((n : ℝ) + 2)) a := ⟨hn, hr.2⟩
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
    have hsup_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) a)),
        (⨆ n : ℕ, (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
          (fun r => ENNReal.ofReal (r * (-L - Real.log r))) r) =
          ENNReal.ofReal (r * (-L - Real.log r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hsup r hr
    rw [← lintegral_congr_ae hsup_ae, lintegral_iSup]
    · exact tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmon hmn)
    · intro n
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioc
    · exact hmon
  have hRHS_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (F a - F (a / ((n : ℝ) + 2))))
      atTop (𝓝 (ENNReal.ofReal (F a))) := by
    have hlim0 : Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity))
    have h1 := (tendsto_const_nhds (x := F a)).sub (hF0.comp hlim0)
    rw [sub_zero] at h1
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  rw [← hFa]
  exact tendsto_nhds_unique hmono_lim (hRHS_lim.congr fun n => (hε_int n).symm)



lemma lintegral_truncLog_sub_log_le (L : ℝ) (t : ℂ) (B : Set ℂ) :
    ∫⁻ z in B, ENNReal.ofReal (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) ∂volume ≤
      ENNReal.ofReal ((Real.pi / 2) * Real.exp (-2 * L)) := by
  calc ∫⁻ z in B, ENNReal.ofReal (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) ∂volume
      ≤ ∫⁻ z : ℂ, ENNReal.ofReal (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ u : ℂ, ENNReal.ofReal (if u = 0 then 0 else max 0 (-L - Real.log ‖u‖)) ∂volume := by
        rw [← lintegral_add_right_eq_self _ t]
        refine lintegral_congr fun u => ?_
        by_cases hu : u = 0
        · simp [hu]
        · have hne : u + t ≠ t := fun h => hu (by simpa using congr_arg (· - t) h)
          rw [if_neg hne, if_neg hu, truncLog_sub_log_eq_max hne]
          simp
    _ = ∫⁻ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 *
            ENNReal.ofReal (if Complex.polarCoord.symm p = 0 then 0
              else max 0 (-L - Real.log ‖Complex.polarCoord.symm p‖)) := by
        rw [← Complex.lintegral_comp_polarCoord_symm]
        simp only [smul_eq_mul, polarCoord_target]
    _ = ∫⁻ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * ENNReal.ofReal (max 0 (-L - Real.log p.1)) := by
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        have hp1 : 0 < p.1 := hp.1
        have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
        have hne : Complex.polarCoord.symm p ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hnorm; linarith
        rw [if_neg hne, hnorm]
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (max 0 (-L - Real.log r))) *
          volume (Set.Ioo (-Real.pi) Real.pi) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
        · simp_rw [lintegral_const, Measure.restrict_apply_univ]
          rw [lintegral_mul_const]
          exact (ENNReal.measurable_ofReal.comp measurable_id).mul
            (ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_const.sub Real.measurable_log)))
        · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
            (ENNReal.measurable_ofReal.comp (measurable_const.max
              (measurable_const.sub (Real.measurable_log.comp measurable_fst))))).aemeasurable
    _ = ENNReal.ofReal ((Real.pi / 2) * Real.exp (-2 * L)) := by
        rw [lintegral_radial_log_tail L, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring


lemma lintegral_abs_log_norm_le_const (R_B R_K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ closedBall (0 : ℂ) R_K,
      ∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume ≤
        ENNReal.ofReal C := by
  let D : ℝ := max R_B 0 + max R_K 0 + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_right R_B 0, le_max_right R_K 0]
  have hB_fin : volume (closedBall (0 : ℂ) R_B) < ⊤ := measure_closedBall_lt_top
  refine ⟨Real.log D * (volume (closedBall (0 : ℂ) R_B)).toReal + Real.pi / 2,
    (add_nonneg (mul_nonneg (Real.log_nonneg hD) ENNReal.toReal_nonneg) (by positivity)),
    fun t ht => ?_⟩
  have hae_ne : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)), z ≠ t := by
    rw [ae_iff]
    have hset : {z : ℂ | ¬z ≠ t} = {t} := by ext z; simp
    rw [hset, Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton t)
  have hle : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)),
      ENNReal.ofReal |Real.log ‖z - t‖| ≤
        ENNReal.ofReal (Real.log D) +
          ENNReal.ofReal (if z = t then 0 else truncLog 0 z t - Real.log ‖z - t‖) := by
    filter_upwards [hae_ne, ae_restrict_mem measurableSet_closedBall] with z hne hz
    rw [← ENNReal.ofReal_add (Real.log_nonneg hD) (by
      simp only [hne, ↓reduceIte]
      linarith [truncLog_ge_log (L := 0) hne])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz' : ‖z‖ ≤ R_B := by simpa using hz
    have ht' : ‖t‖ ≤ R_K := by simpa using ht
    have hdist : ‖z - t‖ ≤ D := by
      calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le _ _
        _ ≤ R_B + R_K := add_le_add hz' ht'
        _ ≤ max R_B 0 + max R_K 0 := add_le_add (le_max_left _ _) (le_max_left _ _)
        _ ≤ D := by dsimp [D]; linarith
    simp only [hne, ↓reduceIte, truncLog_sub_log_eq_max hne, neg_zero, zero_sub]
    rcases le_total 0 (Real.log ‖z - t‖) with hlog | hlog
    · rw [abs_of_nonneg hlog, max_eq_left (by linarith), add_zero]
      exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hdist
    · rw [abs_of_nonpos hlog, max_eq_right (by linarith)]
      linarith [Real.log_nonneg hD]
  calc ∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume
      ≤ ∫⁻ z in closedBall (0 : ℂ) R_B,
          (ENNReal.ofReal (Real.log D) +
            ENNReal.ofReal (if z = t then 0 else truncLog 0 z t - Real.log ‖z - t‖)) ∂volume :=
        lintegral_mono_ae hle
    _ = ENNReal.ofReal (Real.log D) * volume (closedBall (0 : ℂ) R_B) +
          ∫⁻ z in closedBall (0 : ℂ) R_B,
            ENNReal.ofReal (if z = t then 0 else truncLog 0 z t - Real.log ‖z - t‖) ∂volume := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (Real.log D) * volume (closedBall (0 : ℂ) R_B) +
          ENNReal.ofReal ((Real.pi / 2) * Real.exp (-2 * 0)) := by
        gcongr; exact lintegral_truncLog_sub_log_le 0 t _
    _ = ENNReal.ofReal (Real.log D * (volume (closedBall (0 : ℂ) R_B)).toReal + Real.pi / 2) := by
        rw [mul_zero, Real.exp_zero, mul_one,
          ENNReal.ofReal_add (mul_nonneg (Real.log_nonneg hD) ENNReal.toReal_nonneg) (by positivity),
          ENNReal.ofReal_mul (Real.log_nonneg hD), ENNReal.ofReal_toReal hB_fin.ne]


noncomputable def truncLogPotential (L : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ t : ℂ, truncLog L z t ∂μ


lemma l1_truncLogPotential_sub_logPotential_le
    {K : Set ℂ} (hK : IsCompact K) (τ : ProbabilityMeasure K) (L R_B : ℝ) :
    IntegrableOn (fun z : ℂ => logPotential (toComplexMeasure τ) z) (closedBall (0 : ℂ) R_B) volume ∧
    ∫ z in closedBall (0 : ℂ) R_B,
      |truncLogPotential L (toComplexMeasure τ) z - logPotential (toComplexMeasure τ) z| ≤
      (Real.pi / 2) * Real.exp (-2 * L) := by
  let μ := toComplexMeasure τ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R_K, hR_K⟩
  have hsupp : μ (closedBall (0 : ℂ) R_K)ᶜ = 0 := by
    unfold μ toComplexMeasure
    rw [Measure.map_apply continuous_subtype_val.measurable isClosed_closedBall.measurableSet.compl]
    have hempty : ((↑) : K → ℂ) ⁻¹' (closedBall (0 : ℂ) R_K)ᶜ = ∅ := by
      ext ⟨x, hx⟩; simp [hR_K hx]
    rw [hempty, measure_empty]
  obtain ⟨C, _, hC⟩ := lintegral_abs_log_norm_le_const R_B R_K
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R_B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hjoint : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
      ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) := by
    refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.enorm_eq_ofReal_abs]
    have hmeas_abs : AEMeasurable (fun p : ℂ × ℂ => ENNReal.ofReal |Real.log ‖p.1 - p.2‖|)
        ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun p : ℂ × ℂ => |Real.log ‖p.1 - p.2‖|)).aemeasurable
    rw [lintegral_prod_symm _ hmeas_abs]
    have hae : ∀ᵐ t ∂μ, ∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume ≤
        ENNReal.ofReal C := by
      have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R_K := by rwa [ae_iff]
      filter_upwards [hmem] with t ht
      exact hC t ht
    calc ∫⁻ t : ℂ, (∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume) ∂μ
        ≤ ∫⁻ _t : ℂ, ENNReal.ofReal C ∂μ := lintegral_mono_ae hae
      _ = ENNReal.ofReal C := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint_U : IntegrableOn (fun z : ℂ => logPotential μ z) (closedBall (0 : ℂ) R_B) volume :=
    hjoint.integral_prod_left
  refine ⟨hint_U, ?_⟩
  have hjoint_trunc : Integrable (fun p : ℂ × ℂ => truncLog L p.1 p.2)
      ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) := by
    have hcomp : IsCompact (closedBall (0 : ℂ) R_B ×ˢ closedBall (0 : ℂ) R_K) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (continuous_truncLog L).continuousOn
    have hae_B : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ),
        p ∈ closedBall (0 : ℂ) R_B ×ˢ closedBall (0 : ℂ) R_K := by
      have h1 : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ),
          p.1 ∈ closedBall (0 : ℂ) R_B :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_closedBall)
      have h2 : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ),
          p.2 ∈ closedBall (0 : ℂ) R_K :=
        Measure.quasiMeasurePreserving_snd.ae (by rwa [ae_iff])
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    refine Integrable.mono' (integrable_const (max M 0)) (continuous_truncLog L).aestronglyMeasurable ?_
    filter_upwards [hae_B] with p hp
    exact (hM p hp).trans (le_max_left _ _)
  have hdiag_zero : ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) (Set.diagonal ℂ) = 0 := by
    rw [Measure.prod_apply_symm isClosed_diagonal.measurableSet]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right isClosed_diagonal.measurableSet) |>.mpr ?_
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    have hpre : (fun z : ℂ => (z, t)) ⁻¹' Set.diagonal ℂ = {t} := by ext z; simp [Set.diagonal]
    rw [hpre, Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton t)
  have hae_ne : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ), p.1 ≠ p.2 := by
    rw [ae_iff]
    have hset : {p : ℂ × ℂ | ¬p.1 ≠ p.2} = Set.diagonal ℂ := by ext p; simp [Set.diagonal]
    rwa [hset]
  have hdiff_nn : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)),
      0 ≤ truncLogPotential L μ z - logPotential μ z := by
    have h1 : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)), ∀ᵐ t ∂μ, z ≠ t :=
      Measure.ae_ae_of_ae_prod hae_ne
    filter_upwards [h1, hjoint.prod_right_ae, hjoint_trunc.prod_right_ae] with z hne hz1 hz2
    unfold truncLogPotential logPotential
    rw [← integral_sub hz2 hz1]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hne] with t ht
    change 0 ≤ truncLog L z t - Real.log ‖z - t‖
    linarith [truncLog_ge_log (L := L) ht]
  have hEq_abs : ∫ z in closedBall (0 : ℂ) R_B, |truncLogPotential L μ z - logPotential μ z| =
      ∫ z in closedBall (0 : ℂ) R_B, (truncLogPotential L μ z - logPotential μ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hdiff_nn] with z hz
    exact abs_of_nonneg hz
  rw [hEq_abs]
  have hdiff_int := hjoint_trunc.sub hjoint
  have hswap : ∫ z in closedBall (0 : ℂ) R_B, (truncLogPotential L μ z - logPotential μ z) =
      ∫ t : ℂ, (∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖)) ∂μ := by
    have h1 : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)),
        truncLogPotential L μ z - logPotential μ z =
          ∫ t : ℂ, (truncLog L z t - Real.log ‖z - t‖) ∂μ := by
      filter_upwards [hjoint.prod_right_ae, hjoint_trunc.prod_right_ae] with z hz1 hz2
      exact (integral_sub hz2 hz1).symm
    rw [integral_congr_ae h1]
    exact integral_integral_swap (f := fun z t => truncLog L z t - Real.log ‖z - t‖) hdiff_int
  rw [hswap]
  have hbound_t : ∀ t : ℂ,
      ∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖) ≤
        (Real.pi / 2) * Real.exp (-2 * L) := by
    intro t
    have hae_z : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)), z ≠ t := by
      rw [ae_iff]
      have hset : {z : ℂ | ¬z ≠ t} = {t} := by ext z; simp
      rw [hset, Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton t)
    have hEq_z : ∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖) =
        ∫ z in closedBall (0 : ℂ) R_B,
          (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_z] with z hz
      simp [hz]
    rw [hEq_z]
    have hnn_z : ∀ z : ℂ, 0 ≤ (if z = t then (0 : ℝ) else truncLog L z t - Real.log ‖z - t‖) := by
      intro z
      split_ifs with hz
      · exact le_rfl
      · linarith [truncLog_ge_log (L := L) hz]
    have hmeas_z : AEStronglyMeasurable
        (fun z : ℂ => if z = t then (0 : ℝ) else truncLog L z t - Real.log ‖z - t‖)
        (volume.restrict (closedBall (0 : ℂ) R_B)) := by
      have h1 : Measurable (fun z : ℂ => if z = t then (0 : ℝ) else truncLog L z t - Real.log ‖z - t‖) := by
        refine Measurable.ite (measurableSet_singleton t) measurable_const ?_
        exact ((continuous_truncLog L).measurable.comp (measurable_id.prodMk measurable_const)).sub (by fun_prop)
      exact h1.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_z) hmeas_z]
    have hle := lintegral_truncLog_sub_log_le L t (closedBall (0 : ℂ) R_B)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
  calc ∫ t : ℂ, (∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖)) ∂μ
      ≤ ∫ _t : ℂ, ((Real.pi / 2) * Real.exp (-2 * L)) ∂μ :=
        integral_mono (hdiff_int.integral_prod_right) (integrable_const _) hbound_t
    _ = (Real.pi / 2) * Real.exp (-2 * L) := by simp



private lemma truncLogPotential_eq_subtype {K : Set ℂ} (L : ℝ) (τ : ProbabilityMeasure K) (z : ℂ) :
    truncLogPotential L (toComplexMeasure τ) z = ∫ t : K, truncLog L z (t : ℂ) ∂τ := by
  unfold truncLogPotential toComplexMeasure
  have hcont : Continuous (fun t : ℂ => truncLog L z t) :=
    (continuous_truncLog L).comp (continuous_const.prodMk continuous_id)
  exact integral_map continuous_subtype_val.aemeasurable hcont.aestronglyMeasurable

private lemma continuous_truncLogPotential {K : Set ℂ} (hK : IsCompact K) (L : ℝ)
    (τ : ProbabilityMeasure K) :
    Continuous (fun z : ℂ => truncLogPotential L (toComplexMeasure τ) z) := by
  simp_rw [truncLogPotential_eq_subtype]
  rw [continuous_iff_continuousAt]
  intro z₀
  have hcomp0 : IsCompact (closedBall z₀ 1 ×ˢ K) := (isCompact_closedBall z₀ 1).prod hK
  obtain ⟨M₀, hM₀⟩ := hcomp0.exists_bound_of_continuousOn (continuous_truncLog L).continuousOn
  refine continuousAt_of_dominated (bound := fun _ => max M₀ 0) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun z =>
      ((continuous_truncLog L).comp (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds z₀ zero_lt_one] with z hz
    exact Filter.Eventually.of_forall fun t => (hM₀ (z, (t : ℂ)) ⟨hz, t.2⟩).trans (le_max_left _ _)
  · exact Filter.Eventually.of_forall fun t =>
      ((continuous_truncLog L).comp (continuous_id.prodMk continuous_const)).continuousAt



theorem tendsto_l1_logPotential
    {K : Set ℂ} (hK : IsCompact K)
    {ρs : ℕ → ProbabilityMeasure K} {ρ : ProbabilityMeasure K}
    (hconv : Tendsto ρs atTop (𝓝 ρ)) (R_B : ℝ) :
    Tendsto (fun j : ℕ => ∫ z in closedBall (0 : ℂ) R_B,
      |logPotential (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure ρ) z|)
      atTop (𝓝 0) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R_B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R_K, hR_K⟩
  have htrunc_conv : ∀ L : ℝ,
      Tendsto (fun j : ℕ => ∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure (ρs j)) z -
          truncLogPotential L (toComplexMeasure ρ) z|)
        atTop (𝓝 0) := by
    intro L
    have hcomp : IsCompact (closedBall (0 : ℂ) R_B ×ˢ closedBall (0 : ℂ) R_K) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (continuous_truncLog L).continuousOn
    have hpt : ∀ z : ℂ,
        Tendsto (fun j : ℕ => truncLogPotential L (toComplexMeasure (ρs j)) z)
          atTop (𝓝 (truncLogPotential L (toComplexMeasure ρ) z)) := by
      intro z
      let f : BoundedContinuousFunction K ℝ :=
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : K => truncLog L z (t : ℂ),
            (continuous_truncLog L).comp (continuous_const.prodMk continuous_subtype_val)⟩
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) f
      have hf_eq : ∀ t : K, f t = truncLog L z (t : ℂ) := fun _ => rfl
      simp_rw [truncLogPotential_eq_subtype, ← hf_eq]
      exact h1
    have h0 : (0 : ℝ) = ∫ _z in closedBall (0 : ℂ) R_B, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => 2 * max M 0) ?_ (integrable_const _) ?_ ?_
    · intro j
      exact ((continuous_truncLogPotential hK L (ρs j)).sub
        (continuous_truncLogPotential hK L ρ)).abs.aestronglyMeasurable
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      rw [Real.norm_eq_abs, abs_abs]
      have hbd : ∀ τ : ProbabilityMeasure K,
          |truncLogPotential L (toComplexMeasure τ) z| ≤ max M 0 := by
        intro τ
        rw [truncLogPotential_eq_subtype]
        calc |∫ t : K, truncLog L z (t : ℂ) ∂τ|
            ≤ ∫ _t : K, max M 0 ∂τ := by
              rw [← Real.norm_eq_abs]
              refine norm_integral_le_of_norm_le (integrable_const _)
                (Filter.Eventually.of_forall fun t => ?_)
              exact (hM (z, (t : ℂ)) ⟨hz, hR_K t.2⟩).trans (le_max_left _ _)
          _ = max M 0 := by simp
      calc |truncLogPotential L (toComplexMeasure (ρs j)) z -
              truncLogPotential L (toComplexMeasure ρ) z|
          ≤ |truncLogPotential L (toComplexMeasure (ρs j)) z| +
              |truncLogPotential L (toComplexMeasure ρ) z| := abs_sub _ _
        _ ≤ max M 0 + max M 0 := add_le_add (hbd (ρs j)) (hbd ρ)
        _ = 2 * max M 0 := by ring
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z _
      have hsub := ((hpt z).sub (tendsto_const_nhds (x := truncLogPotential L (toComplexMeasure ρ) z))).abs
      simpa using hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun L : ℝ => Real.pi * Real.exp (-2 * L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -2 * L) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul Real.pi
  rcases ((tendsto_order.mp htail_lim).2 (ε / 2) (by positivity)).exists with ⟨L, hL⟩
  rcases (Metric.tendsto_atTop.mp (htrunc_conv L)) (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun j hj => ?_⟩
  have h1 := l1_truncLogPotential_sub_logPotential_le hK (ρs j) L R_B
  have h2 := l1_truncLogPotential_sub_logPotential_le hK ρ L R_B
  have h3 := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _)] at h3
  have hnn : 0 ≤ ∫ z in closedBall (0 : ℂ) R_B,
      |logPotential (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure ρ) z| :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hint_t : ∀ τ : ProbabilityMeasure K,
      IntegrableOn (fun z : ℂ => truncLogPotential L (toComplexMeasure τ) z)
        (closedBall (0 : ℂ) R_B) volume := fun τ =>
    (continuous_truncLogPotential hK L τ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have ha : IntegrableOn (fun z : ℂ =>
      |truncLogPotential L (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure (ρs j)) z|)
      (closedBall (0 : ℂ) R_B) volume := ((hint_t (ρs j)).sub h1.1).abs
  have hb : IntegrableOn (fun z : ℂ =>
      |truncLogPotential L (toComplexMeasure (ρs j)) z - truncLogPotential L (toComplexMeasure ρ) z|)
      (closedBall (0 : ℂ) R_B) volume := ((hint_t (ρs j)).sub (hint_t ρ)).abs
  have hc : IntegrableOn (fun z : ℂ =>
      |truncLogPotential L (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρ) z|)
      (closedBall (0 : ℂ) R_B) volume := ((hint_t ρ).sub h2.1).abs
  have htri : ∫ z in closedBall (0 : ℂ) R_B,
      |logPotential (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure ρ) z| ≤
      (∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure (ρs j)) z|) +
      (∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure (ρs j)) z - truncLogPotential L (toComplexMeasure ρ) z|) +
      (∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρ) z|) := by
    have hab : IntegrableOn (fun z : ℂ =>
        |truncLogPotential L (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure (ρs j)) z| +
        |truncLogPotential L (toComplexMeasure (ρs j)) z - truncLogPotential L (toComplexMeasure ρ) z|)
        (closedBall (0 : ℂ) R_B) volume := ha.add hb
    rw [← integral_add ha hb, ← integral_add hab hc]
    refine setIntegral_mono_on ((h1.1.sub h2.1).abs) (hab.add hc) measurableSet_closedBall fun z _ => ?_
    have hstep1 := abs_sub_le (logPotential (toComplexMeasure (ρs j)) z)
      (truncLogPotential L (toComplexMeasure (ρs j)) z) (logPotential (toComplexMeasure ρ) z)
    have hstep2 := abs_sub_le (truncLogPotential L (toComplexMeasure (ρs j)) z)
      (truncLogPotential L (toComplexMeasure ρ) z) (logPotential (toComplexMeasure ρ) z)
    have hsym : |logPotential (toComplexMeasure (ρs j)) z -
        truncLogPotential L (toComplexMeasure (ρs j)) z| =
        |truncLogPotential L (toComplexMeasure (ρs j)) z -
        logPotential (toComplexMeasure (ρs j)) z| := abs_sub_comm _ _
    linarith
  linarith [h1.2, h2.2]




noncomputable def empiricalProb {K : Set ℂ} {N : ℕ} (hN : 0 < N) (roots : Fin N → K) :
    ProbabilityMeasure K :=
  ⟨((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (roots j), by
    constructor
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top N)⟩

lemma integral_empiricalProb {K : Set ℂ} {N : ℕ} (hN : 0 < N) (roots : Fin N → K)
    (f : K → ℝ) :
    ∫ x : K, f x ∂(empiricalProb hN roots) = ((N : ℝ)⁻¹) * ∑ j : Fin N, f (roots j) := by
  have hcast : (empiricalProb hN roots : Measure K) =
      ((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (roots j) := rfl
  rw [hcast, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure (fun j _ => integrable_dirac (by simp))]
  simp [integral_dirac]



theorem exists_empirical_tendsto {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (ρ : ProbabilityMeasure K) :
    ∃ (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (roots : ∀ m, Fin (N m) → K),
      Tendsto (fun m => empiricalProb (hN m) (roots m)) atTop (𝓝 ρ) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases hne with ⟨x₀, hx₀⟩
  let k₀ : K := ⟨x₀, hx₀⟩
  have : Nonempty K := ⟨k₀⟩
  have hex : ∀ m : ℕ, ∃ (N : ℕ) (_ : 0 < N) (roots : Fin N → K),
      ∀ f : BoundedContinuousFunction K ℝ,
        |(∫ x : K, f x ∂(empiricalProb ‹0 < N› roots)) - ∫ x : K, f x ∂ρ| ≤
          (⨆ (x : K) (y : K) (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y|) +
            2 * ‖f‖ / ((m : ℝ) + 1) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : K => ball x ε) (fun _ => isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self hε⟩)
    let e : Fin t.card ≃ t := t.equivFin.symm
    let B : Fin t.card → Set K := fun i => ball (e i : K) ε
    let A : Fin t.card → Set K := fun i => B i \ ⋃ (j : Fin t.card) (_ : j < i), B j
    have hA_meas : ∀ i : Fin t.card, MeasurableSet (A i) := fun i =>
      isOpen_ball.measurableSet.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => isOpen_ball.measurableSet)
    have hA_disj : Pairwise fun i j => Disjoint (A i) (A j) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
    have hA_cover : ⋃ i : Fin t.card, A i = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hcov : ∃ i : Fin t.card, x ∈ B i := by
        have hx : x ∈ ⋃ y ∈ t, ball y ε := ht (Set.mem_univ x)
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨y, hy, hxy⟩
        refine ⟨e.symm ⟨y, hy⟩, ?_⟩
        simpa [B] using hxy
      let S : Set ℕ := {k : ℕ | ∃ hk : k < t.card, x ∈ B ⟨k, hk⟩}
      have hSne : S.Nonempty := by
        rcases hcov with ⟨i, hi⟩
        exact ⟨i.1, i.2, hi⟩
      let k := Nat.find hSne
      have hk_spec := Nat.find_spec hSne
      refine ⟨⟨k, hk_spec.1⟩, hk_spec.2, ?_⟩
      intro hx'
      simp only [Set.mem_iUnion] at hx'
      rcases hx' with ⟨j, hjk, hxj⟩
      exact Nat.find_min hSne hjk ⟨j.2, hxj⟩
    let rep : Fin t.card → K := fun i =>
      if h : (A i).Nonempty then h.choose else k₀
    have hrep_mem : ∀ i : Fin t.card, (A i).Nonempty → rep i ∈ A i := fun i h => by
      simp [rep, h, h.choose_spec]
    let N : ℕ := (m + 1) * (t.card + 1)
    have hN : 0 < N := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos t.card)
    let c : Fin t.card → ℕ := fun i => Nat.floor ((N : ℝ) * (ρ.toMeasure (A i)).toReal)
    have hc_le : ∀ i : Fin t.card, (c i : ℝ) ≤ (N : ℝ) * (ρ.toMeasure (A i)).toReal := fun i =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) ENNReal.toReal_nonneg)
    have hc_gt : ∀ i : Fin t.card, (N : ℝ) * (ρ.toMeasure (A i)).toReal - 1 < (c i : ℝ) := fun i => by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * (ρ.toMeasure (A i)).toReal)]
    have hsum_mass : ∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal = 1 := by
      have h1 : ∑ i : Fin t.card, ρ.toMeasure (A i) = 1 := by
        rw [← measure_biUnion_finset (fun i _ j _ hij => hA_disj hij) (fun i _ => hA_meas i)]
        have : (⋃ i ∈ (Finset.univ : Finset (Fin t.card)), A i) = Set.univ := by
          simpa using hA_cover
        rw [this, measure_univ]
      rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
    have hsum_c_le : ∑ i : Fin t.card, c i ≤ N := by
      have hreal : (∑ i : Fin t.card, (c i : ℝ)) ≤ (N : ℝ) := by
        calc ∑ i : Fin t.card, (c i : ℝ)
            ≤ ∑ i : Fin t.card, (N : ℝ) * (ρ.toMeasure (A i)).toReal :=
              Finset.sum_le_sum fun i _ => hc_le i
          _ = (N : ℝ) * ∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal := (Finset.mul_sum _ _ _).symm
          _ = (N : ℝ) := by rw [hsum_mass, mul_one]
      exact_mod_cast hreal
    let rem : ℕ := N - ∑ i : Fin t.card, c i
    have hcard_eq : (∑ i : Fin t.card, c i) + rem = N := Nat.add_sub_of_le hsum_c_le
    let L : List K := (List.finRange t.card).flatMap (fun i => List.replicate (c i) (rep i)) ++
      List.replicate rem k₀
    have hL_len : L.length = N := by
      simp only [L, List.length_append, List.length_flatMap, List.length_replicate]
      have hsum_c : ((List.finRange t.card).map c).sum = ∑ i : Fin t.card, c i := by
        rw [Fin.sum_univ_def]
      rw [hsum_c]
      exact hcard_eq
    let roots : Fin N → K := fun j => L.get (j.cast hL_len.symm)
    refine ⟨N, hN, roots, fun f => ?_⟩
    have hsum_emp : ∑ j : Fin N, f (roots j) =
        (∑ i : Fin t.card, (c i : ℝ) * f (rep i)) + (rem : ℝ) * f k₀ := by
      have h1 : ∑ j : Fin N, f (roots j) = (L.map f).sum := by
        rw [← Fin.sum_univ_getElem (L.map f)]
        refine Fintype.sum_equiv (finCongr (hL_len.symm.trans (List.length_map _).symm)) _ _ fun j => ?_
        simp [roots]
      rw [h1]
      have hflat : ∀ (xs : List (Fin t.card)) (g : Fin t.card → List ℝ),
          (xs.flatMap g).sum = (xs.map (fun i => (g i).sum)).sum := by
        intro xs g
        induction xs with
        | nil => simp
        | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
      simp only [L, List.map_append, List.sum_append, List.map_flatMap, List.map_replicate]
      rw [hflat]
      simp only [List.sum_replicate, nsmul_eq_mul]
      have hsum_r : ((List.finRange t.card).map (fun i => (c i : ℝ) * f (rep i))).sum =
          ∑ i : Fin t.card, (c i : ℝ) * f (rep i) := by
        rw [Fin.sum_univ_def]
      rw [hsum_r]
    rw [integral_empiricalProb hN roots f, hsum_emp]
    have hint_f : Integrable f ρ.toMeasure :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
    have hsplit_ρ : ∫ x : K, f x ∂ρ = ∑ i : Fin t.card, ∫ x in A i, f x ∂ρ.toMeasure := by
      have hpt : ∀ x : K, f x = ∑ i : Fin t.card, (A i).indicator f x := by
        intro x
        have hx : x ∈ ⋃ i, A i := by rw [hA_cover]; trivial
        rcases Set.mem_iUnion.mp hx with ⟨i₀, hi₀⟩
        rw [Finset.sum_eq_single i₀]
        · simp [Set.indicator_of_mem hi₀]
        · intro j _ hji
          have hnot : x ∉ A j := fun hj => Set.disjoint_left.mp (hA_disj hji) hj hi₀
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      calc ∫ x : K, f x ∂ρ
          = ∫ x : K, ∑ i : Fin t.card, (A i).indicator f x ∂ρ.toMeasure := by
              congr 1; ext x; exact hpt x
        _ = ∑ i : Fin t.card, ∫ x : K, (A i).indicator f x ∂ρ.toMeasure :=
              integral_finsetSum _ fun i _ => hint_f.indicator (hA_meas i)
        _ = ∑ i : Fin t.card, ∫ x in A i, f x ∂ρ.toMeasure := by
              congr 1; ext i; exact integral_indicator (hA_meas i)
    rw [hsplit_ρ]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsplit_diff :
        (N : ℝ)⁻¹ * ((∑ i : Fin t.card, (c i : ℝ) * f (rep i)) + (rem : ℝ) * f k₀) -
          ∑ i : Fin t.card, ∫ x in A i, f x ∂ρ.toMeasure =
        (∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure)) +
        (∑ i : Fin t.card, (((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i))) +
        ((rem : ℝ) / (N : ℝ)) * f k₀ := by
      rw [mul_add, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin t.card,
          (N : ℝ)⁻¹ * ((c i : ℝ) * f (rep i)) - ∫ x in A i, f x ∂ρ.toMeasure =
            ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure) +
              ((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i) := by
        intro i; ring
      simp_rw [h1, Finset.sum_add_distrib]
      ring
    rw [hsplit_diff]
    set ω := ⨆ (x : K) (y : K) (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y|
    have hω_bdd : ∀ x y : K, dist x y ≤ 2 / ((m : ℝ) + 1) → |f x - f y| ≤ ω := by
      intro x y hxy
      have hbdd_y : ∀ a : K, BddAbove (Set.range fun b : K =>
          ⨆ (_ : dist a b ≤ 2 / ((m : ℝ) + 1)), |f a - f b|) := by
        intro a
        refine ⟨2 * ‖f‖, ?_⟩
        rintro _ ⟨b, rfl⟩
        dsimp only
        by_cases h : dist a b ≤ 2 / ((m : ℝ) + 1)
        · rw [ciSup_pos h]
          exact (abs_sub _ _).trans (by
            linarith [f.norm_coe_le_norm a, f.norm_coe_le_norm b, Real.norm_eq_abs (f a), Real.norm_eq_abs (f b)])
        · rw [ciSup_neg h, Real.sSup_empty]; exact mul_nonneg (by norm_num) (norm_nonneg f)
      have hbdd_x : BddAbove (Set.range fun a : K =>
          ⨆ (b : K) (_ : dist a b ≤ 2 / ((m : ℝ) + 1)), |f a - f b|) := by
        refine ⟨2 * ‖f‖, ?_⟩
        rintro _ ⟨a, rfl⟩
        refine ciSup_le fun b => ?_
        by_cases h : dist a b ≤ 2 / ((m : ℝ) + 1)
        · rw [ciSup_pos h]
          exact (abs_sub _ _).trans (by
            linarith [f.norm_coe_le_norm a, f.norm_coe_le_norm b, Real.norm_eq_abs (f a), Real.norm_eq_abs (f b)])
        · rw [ciSup_neg h, Real.sSup_empty]; exact mul_nonneg (by norm_num) (norm_nonneg f)
      have h1 : |f x - f y| = ⨆ (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y| :=
        (ciSup_pos (f := fun _ : dist x y ≤ 2 / ((m : ℝ) + 1) => |f x - f y|) hxy).symm
      calc |f x - f y|
          = ⨆ (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y| := h1
        _ ≤ ⨆ (b : K) (_ : dist x b ≤ 2 / ((m : ℝ) + 1)), |f x - f b| := le_ciSup (hbdd_y x) y
        _ ≤ ω := le_ciSup hbdd_x x
    have hterm1 : |∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) -
        ∫ x in A i, f x ∂ρ.toMeasure)| ≤ ω := by
      calc |∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure)|
          ≤ ∑ i : Fin t.card, |(ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal * ω := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hAi : (A i).Nonempty
            · have hconst : (ρ.toMeasure (A i)).toReal * f (rep i) =
                  ∫ _x in A i, f (rep i) ∂ρ.toMeasure := by
                simp [Measure.real]
              rw [hconst, ← integral_sub (integrable_const _) hint_f.integrableOn, ← Real.norm_eq_abs]
              calc ‖∫ x in A i, (f (rep i) - f x) ∂ρ.toMeasure‖
                  ≤ ∫ _x in A i, ω ∂ρ.toMeasure := by
                    refine norm_integral_le_of_norm_le (integrable_const _) ?_
                    filter_upwards [ae_restrict_mem (hA_meas i)] with x hx
                    rw [Real.norm_eq_abs]
                    refine hω_bdd (rep i) x ?_
                    have h1 : dist (rep i) (e i : K) < ε := (hrep_mem i hAi).1
                    have h2 : dist x (e i : K) < ε := hx.1
                    calc dist (rep i) x ≤ dist (rep i) (e i : K) + dist (e i : K) x := dist_triangle _ _ _
                      _ = dist (rep i) (e i : K) + dist x (e i : K) := by rw [dist_comm (e i : K) x]
                      _ ≤ ε + ε := by linarith
                      _ = 2 / ((m : ℝ) + 1) := by dsimp [ε]; ring
                _ = (ρ.toMeasure (A i)).toReal * ω := by simp [Measure.real]
            · rw [Set.not_nonempty_iff_eq_empty] at hAi
              simp [hAi]
        _ = (∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal) * ω := (Finset.sum_mul _ _ _).symm
        _ = ω := by rw [hsum_mass, one_mul]
    have hrem_le : (rem : ℝ) / (N : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      have hrem_nat : (rem : ℝ) = (N : ℝ) - ∑ i : Fin t.card, (c i : ℝ) := by
        have := congr_arg (Nat.cast (R := ℝ)) hcard_eq
        push_cast at this
        linarith
      have hsum_lb : (N : ℝ) - (t.card : ℝ) ≤ ∑ i : Fin t.card, (c i : ℝ) := by
        have h1 : ∑ i : Fin t.card, ((N : ℝ) * (ρ.toMeasure (A i)).toReal - 1) ≤
            ∑ i : Fin t.card, (c i : ℝ) :=
          Finset.sum_le_sum fun i _ => (hc_gt i).le
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_mass, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
        exact h1
      have hrem_bd : (rem : ℝ) ≤ (t.card : ℝ) := by linarith
      have hN_eq : (N : ℝ) = ((m : ℝ) + 1) * ((t.card : ℝ) + 1) := by
        dsimp [N]; push_cast; ring
      rw [div_le_div_iff₀ hN_pos (by positivity)]
      rw [hN_eq]
      nlinarith
    have hterm2 : |∑ i : Fin t.card, ((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)| ≤
        ‖f‖ / ((m : ℝ) + 1) := by
      calc |∑ i : Fin t.card, ((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)|
          ≤ ∑ i : Fin t.card, |((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal - (c i : ℝ) / (N : ℝ)) * ‖f‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have hle_i : (c i : ℝ) / (N : ℝ) ≤ (ρ.toMeasure (A i)).toReal :=
              (div_le_iff₀ hN_pos).mpr (by linarith [hc_le i])
            rw [abs_of_nonpos (by linarith), neg_sub]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (rep i)
        _ = (∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal - (c i : ℝ) / (N : ℝ))) * ‖f‖ :=
            (Finset.sum_mul _ _ _).symm
        _ = ((rem : ℝ) / (N : ℝ)) * ‖f‖ := by
            congr 1
            rw [Finset.sum_sub_distrib, hsum_mass, ← Finset.sum_div]
            have hrem_nat : (rem : ℝ) = (N : ℝ) - ∑ i : Fin t.card, (c i : ℝ) := by
              have := congr_arg (Nat.cast (R := ℝ)) hcard_eq
              push_cast at this
              linarith
            rw [hrem_nat, sub_div, div_self hN_pos.ne']
        _ ≤ (1 / ((m : ℝ) + 1)) * ‖f‖ := mul_le_mul_of_nonneg_right hrem_le (norm_nonneg f)
        _ = ‖f‖ / ((m : ℝ) + 1) := by ring
    have hterm3 : |((rem : ℝ) / (N : ℝ)) * f k₀| ≤ ‖f‖ / ((m : ℝ) + 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((rem : ℝ) / (N : ℝ)) * |f k₀|
          ≤ (1 / ((m : ℝ) + 1)) * ‖f‖ :=
            mul_le_mul hrem_le (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm k₀)
              (abs_nonneg _) (by positivity)
        _ = ‖f‖ / ((m : ℝ) + 1) := by ring
    have htri1 := abs_add_le
      ((∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure)) +
       (∑ i : Fin t.card, (((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i))))
      (((rem : ℝ) / (N : ℝ)) * f k₀)
    have htri2 := abs_add_le
      (∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure))
      (∑ i : Fin t.card, (((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)))
    have h2 : ‖f‖ / ((m : ℝ) + 1) + ‖f‖ / ((m : ℝ) + 1) = 2 * ‖f‖ / ((m : ℝ) + 1) := by ring
    linarith
  choose N hN roots hbound using hex
  refine ⟨N, hN, roots, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have huc : UniformContinuous f := isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn
    |> fun h => by rwa [uniformContinuousOn_univ] at h
  rcases Metric.uniformContinuous_iff.mp huc (δ / 3) (by positivity) with ⟨η, hη, hη_uc⟩
  have hlim1 : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim2 : Tendsto (fun m : ℕ => 2 * ‖f‖ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases ((tendsto_order.mp hlim1).2 η hη).exists_forall_of_atTop with ⟨M₁, hM₁⟩
  rcases ((tendsto_order.mp hlim2).2 (δ / 3) (by positivity)).exists_forall_of_atTop with ⟨M₂, hM₂⟩
  refine ⟨max M₁ M₂, fun m hm => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound m f
  have hω_le : (⨆ (x : K) (y : K) (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y|) ≤ δ / 3 := by
    refine ciSup_le fun x => ciSup_le fun y => ?_
    by_cases hxy : dist x y ≤ 2 / ((m : ℝ) + 1)
    · rw [ciSup_pos hxy]
      have hdist : dist x y < η := lt_of_le_of_lt hxy (hM₁ m (le_trans (le_max_left _ _) hm))
      have := hη_uc hdist
      rw [Real.dist_eq] at this
      exact this.le
    · rw [ciSup_neg hxy, Real.sSup_empty]
      exact (by positivity : (0 : ℝ) ≤ δ / 3)
  have h2 := hM₂ m (le_trans (le_max_right _ _) hm)
  linarith



lemma logPotential_pos_of_norm_gt {K : Set ℂ} {r : ℝ} (hKr : K ⊆ closedBall (0 : ℂ) r)
    (τ : ProbabilityMeasure K) {z : ℂ} (hz : max r 0 + 1 < ‖z‖) :
    0 < logPotential (toComplexMeasure τ) z := by
  unfold logPotential toComplexMeasure
  have hcont : Continuous (fun t : K => Real.log ‖z - (t : ℂ)‖) := by
    refine Continuous.log (by fun_prop) fun t => ?_
    have ht : ‖(t : ℂ)‖ ≤ r := by simpa using hKr t.2
    have hgt : 1 < ‖z - (t : ℂ)‖ := by
      have := norm_sub_norm_le z (t : ℂ)
      linarith [le_max_left r 0]
    linarith
  have hmin : 0 < Real.log (‖z‖ - max r 0) := Real.log_pos (by linarith)
  rw [integral_map continuous_subtype_val.aemeasurable
    (by fun_prop : Measurable fun t : ℂ => Real.log ‖z - t‖).aestronglyMeasurable]
  calc (0 : ℝ) < Real.log (‖z‖ - max r 0) := hmin
    _ = ∫ _t : K, Real.log (‖z‖ - max r 0) ∂τ := by simp
    _ ≤ ∫ t : K, Real.log ‖z - (t : ℂ)‖ ∂τ := by
        refine integral_mono (integrable_const _) ?_ fun t => ?_
        · refine Integrable.mono' (integrable_const (Real.log (‖z‖ + max r 0 + 1)))
            hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
          have ht : ‖(t : ℂ)‖ ≤ r := by simpa using hKr t.2
          have hgt : 1 < ‖z - (t : ℂ)‖ := by
            have := norm_sub_norm_le z (t : ℂ); linarith [le_max_left r 0]
          rw [Real.norm_of_nonneg (Real.log_pos hgt).le]
          refine Real.log_le_log (by linarith) ?_
          calc ‖z - (t : ℂ)‖ ≤ ‖z‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖z‖ + max r 0 + 1 := by linarith [le_max_left r 0]
        · have ht : ‖(t : ℂ)‖ ≤ r := by simpa using hKr t.2
          refine Real.log_le_log (by linarith) ?_
          have := norm_sub_norm_le z (t : ℂ)
          linarith [le_max_left r 0]



theorem infLemniscateArea_le_volume_sublevel
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (ρ : ProbabilityMeasure K) :
    infLemniscateArea K ≤ volume {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 0} := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨r, hKr⟩
  set R_B : ℝ := max r 0 + 1
  let B : Set ℂ := closedBall (0 : ℂ) R_B
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  obtain ⟨N, hN, roots, hconv⟩ := exists_empirical_tendsto hK hne ρ
  have hlem_vol : ∀ m : ℕ,
      volume (lemniscate (fun j => (roots m j : ℂ))) ≤
        volume (B ∩ {z : ℂ | logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0}) := by
    intro m
    let Z : Set ℂ := Set.range (fun j : Fin (N m) => (roots m j : ℂ))
    have hZ_null : volume Z = 0 := (Set.finite_range _).measure_zero volume
    have hsub : lemniscate (fun j => (roots m j : ℂ)) \ Z ⊆
        B ∩ {z : ℂ | logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0} := by
      intro z ⟨hz, hzZ⟩
      have hprod_lt : ‖∏ j : Fin (N m), (z - (roots m j : ℂ))‖ < 1 := hz
      have hne_j : ∀ j : Fin (N m), z ≠ (roots m j : ℂ) := fun j heq => hzZ ⟨j, heq.symm⟩
      have hpos : ∀ j : Fin (N m), 0 < ‖z - (roots m j : ℂ)‖ := fun j =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (hne_j j))
      have hUm_lt : logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0 := by
        unfold logPotential toComplexMeasure
        rw [integral_map continuous_subtype_val.aemeasurable
          (by fun_prop : Measurable fun t : ℂ => Real.log ‖z - t‖).aestronglyMeasurable,
          integral_empiricalProb]
        have hsum : ∑ j : Fin (N m), Real.log ‖z - (roots m j : ℂ)‖ =
            Real.log ‖∏ j : Fin (N m), (z - (roots m j : ℂ))‖ := by
          rw [norm_prod, Real.log_prod (fun j _ => (hpos j).ne')]
        rw [hsum]
        have hprod_pos : 0 < ‖∏ j : Fin (N m), (z - (roots m j : ℂ))‖ := by
          rw [norm_prod]; exact Finset.prod_pos fun j _ => hpos j
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr (hN m)))
          (Real.log_neg hprod_pos hprod_lt)
      have hzB : z ∈ B := by
        by_contra hnot
        simp only [B, mem_closedBall_zero_iff, not_le] at hnot
        have := logPotential_pos_of_norm_gt hKr (empiricalProb (hN m) (roots m)) hnot
        linarith
      exact ⟨hzB, hUm_lt⟩
    calc volume (lemniscate (fun j => (roots m j : ℂ)))
        ≤ volume ((lemniscate (fun j => (roots m j : ℂ)) \ Z) ∪ Z) :=
          measure_mono (fun z hz => by by_cases h : z ∈ Z; exact Or.inr h; exact Or.inl ⟨hz, h⟩)
      _ ≤ volume (lemniscate (fun j => (roots m j : ℂ)) \ Z) + volume Z := measure_union_le _ _
      _ = volume (lemniscate (fun j => (roots m j : ℂ)) \ Z) := by rw [hZ_null, add_zero]
      _ ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0}) :=
          measure_mono hsub
  have hle_s : ∀ s : ℝ, 0 < s →
      infLemniscateArea K ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) := by
    intro s hs
    have hL1 := tendsto_l1_logPotential hK hconv R_B
    have hstep : ∀ m : ℕ,
        infLemniscateArea K ≤
          volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
            ENNReal.ofReal (s⁻¹ * ∫ z in B,
              |logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z -
                logPotential (toComplexMeasure ρ) z|) := by
      intro m
      let ρm := empiricalProb (hN m) (roots m)
      have h1 : infLemniscateArea K ≤ volume (lemniscate (fun j => (roots m j : ℂ))) :=
        infLemniscateArea_le (hN m) (fun j => (roots m j : ℂ)) (fun j => (roots m j).2)
      have h2 := hlem_vol m
      have hsplit : B ∩ {z : ℂ | logPotential (toComplexMeasure ρm) z < 0} ⊆
          (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) ∪
          (B ∩ {z : ℂ | s ≤ |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|}) := by
        intro z ⟨hzB, hzNeg⟩
        have hzNeg' : logPotential (toComplexMeasure ρm) z < 0 := hzNeg
        by_cases hle : logPotential (toComplexMeasure ρ) z ≤ s
        · exact Or.inl ⟨hzB, hle⟩
        · push Not at hle
          right
          refine ⟨hzB, ?_⟩
          have : s < logPotential (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρm) z := by
            linarith
          calc s ≤ logPotential (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρm) z := this.le
            _ ≤ |logPotential (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρm) z| := le_abs_self _
            _ = |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z| := abs_sub_comm _ _
      have hmarkov : volume (B ∩ {z : ℂ | s ≤
          |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|}) ≤
          ENNReal.ofReal (s⁻¹ * ∫ z in B,
            |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) := by
        have hint_diff : IntegrableOn (fun z : ℂ =>
            |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) B volume :=
          ((l1_truncLogPotential_sub_logPotential_le hK ρm 0 R_B).1.sub
            (l1_truncLogPotential_sub_logPotential_le hK ρ 0 R_B).1).abs
        have hmark := mul_meas_ge_le_lintegral₀ hint_diff.aestronglyMeasurable.enorm (ENNReal.ofReal s)
        have hEq_set : volume (B ∩ {z : ℂ | s ≤
            |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|}) =
            (volume.restrict B) {z : ℂ | ENNReal.ofReal s ≤
              ‖|logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|‖ₑ} := by
          rw [Measure.restrict_apply' (s := B) measurableSet_closedBall]
          congr 1; ext z
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Real.enorm_eq_ofReal (abs_nonneg _),
            ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), and_comm]
        rw [hEq_set]
        have hlint_eq : ∫⁻ z in B, ‖|logPotential (toComplexMeasure ρm) z -
            logPotential (toComplexMeasure ρ) z|‖ₑ ∂volume =
            ENNReal.ofReal (∫ z in B, |logPotential (toComplexMeasure ρm) z -
              logPotential (toComplexMeasure ρ) z|) := by
          have h1 := ofReal_integral_eq_lintegral_ofReal hint_diff
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          rw [h1]
          refine lintegral_congr fun z => ?_
          rw [Real.enorm_eq_ofReal (abs_nonneg _)]
        rw [hlint_eq] at hmark
        have hs_pos : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
        have hs_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ENNReal.ofReal_inv_of_pos hs]
        calc (volume.restrict B) {z : ℂ | ENNReal.ofReal s ≤
                ‖|logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|‖ₑ}
            = (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal s * (volume.restrict B) {z : ℂ | ENNReal.ofReal s ≤
                ‖|logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hs_pos hs_top, one_mul]
          _ ≤ (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (∫ z in B,
                |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) := by
              gcongr
      calc infLemniscateArea K
          ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρm) z < 0}) := h1.trans h2
        _ ≤ volume ((B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) ∪
              (B ∩ {z : ℂ | s ≤ |logPotential (toComplexMeasure ρm) z -
                logPotential (toComplexMeasure ρ) z|})) := measure_mono hsplit
        _ ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
              volume (B ∩ {z : ℂ | s ≤ |logPotential (toComplexMeasure ρm) z -
                logPotential (toComplexMeasure ρ) z|}) := measure_union_le _ _
        _ ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
              ENNReal.ofReal (s⁻¹ * ∫ z in B,
                |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) := by
            gcongr
    have hlim_rhs : Tendsto (fun m : ℕ =>
        volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
          ENNReal.ofReal (s⁻¹ * ∫ z in B,
            |logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z -
              logPotential (toComplexMeasure ρ) z|))
        atTop (𝓝 (volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}))) := by
      have h0 : Tendsto (fun m : ℕ => ENNReal.ofReal (s⁻¹ * ∫ z in B,
          |logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z -
            logPotential (toComplexMeasure ρ) z|)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using hL1.const_mul s⁻¹)
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall hstep)
  have hanti : Antitone (fun k : ℕ =>
      B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) := by
    intro m n hmn z ⟨hzB, hz⟩
    have hz' : logPotential (toComplexMeasure ρ) z ≤ 1 / ((n : ℝ) + 1) := hz
    refine ⟨hzB, le_trans hz' ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hinter : (⋂ k : ℕ, B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) =
      B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 0} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_⟩
      by_contra hpos
      push Not at hpos
      have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rcases ((tendsto_order.mp hlim).2 _ hpos).exists with ⟨k, hk⟩
      linarith [(h k).2]
    · rintro ⟨hzB, hz⟩ k
      exact ⟨hzB, le_trans hz (by positivity)⟩
  have hmeas_k : ∀ k : ℕ,
      NullMeasurableSet (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) volume := by
    intro k
    have hmeas_U : AEStronglyMeasurable (fun z : ℂ => logPotential (toComplexMeasure ρ) z)
        (volume.restrict B) := (l1_truncLogPotential_sub_logPotential_le hK ρ 0 R_B).1.aestronglyMeasurable
    have hnull_B : NullMeasurableSet {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}
        (volume.restrict B) :=
      hmeas_U.aemeasurable.nullMeasurable (measurableSet_Iic (a := 1 / ((k : ℝ) + 1)))
    rcases hnull_B with ⟨S, hS_meas, hS_ae⟩
    refine ⟨B ∩ S, measurableSet_closedBall.inter hS_meas, ?_⟩
    rw [ae_eq_set] at hS_ae ⊢
    rw [Measure.restrict_apply' measurableSet_closedBall,
        Measure.restrict_apply' measurableSet_closedBall] at hS_ae
    have hdiff1 : (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) \ (B ∩ S) =
        ({z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)} \ S) ∩ B := by
      ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    have hdiff2 : (B ∩ S) \ (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) =
        (S \ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) ∩ B := by
      ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [hdiff1, hdiff2]
    exact hS_ae
  have hfin0 : volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / (((0 : ℕ) : ℝ) + 1)}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_fin).ne
  have hlim_vol := tendsto_measure_iInter_atTop hmeas_k hanti ⟨0, hfin0⟩
  rw [hinter] at hlim_vol
  have hle_B : infLemniscateArea K ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 0}) :=
    ge_of_tendsto hlim_vol (Filter.Eventually.of_forall fun k => hle_s (1 / ((k : ℝ) + 1)) (by positivity))
  exact hle_B.trans (measure_mono Set.inter_subset_right)

end Jsp0863
























open scoped ENNReal NNReal Topology CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863



section JordanRiesz

variable {E : Type*} [TopologicalSpace E] [CompactSpace E]


private noncomputable def posPartCone (Φ : C(E, ℝ) →L[ℝ] ℝ) (f : C(E, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : C(E, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ r = Φ g}

private lemma posPartCone_bddAbove (Φ : C(E, ℝ) →L[ℝ] ℝ) (f : C(E, ℝ)) :
    BddAbove {r : ℝ | ∃ g : C(E, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ r = Φ g} := by
  refine ⟨‖Φ‖ * ‖f‖, ?_⟩
  rintro r ⟨g, hg0, hgf, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    rw [Real.norm_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))
  calc Φ g ≤ |Φ g| := le_abs_self _
    _ = ‖Φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Φ‖ * ‖g‖ := Φ.le_opNorm g
    _ ≤ ‖Φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgn (norm_nonneg Φ)

private lemma posPartCone_nonneg (Φ : C(E, ℝ) →L[ℝ] ℝ) {f : C(E, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ posPartCone Φ f := by
  refine le_csSup_of_le (posPartCone_bddAbove Φ f) ⟨0, fun _ => le_rfl, hf, by simp⟩ le_rfl

private lemma le_posPartCone (Φ : C(E, ℝ) →L[ℝ] ℝ) {f : C(E, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    Φ f ≤ posPartCone Φ f :=
  le_csSup (posPartCone_bddAbove Φ f) ⟨f, hf, fun _ => le_rfl, rfl⟩

private lemma posPartCone_add (Φ : C(E, ℝ) →L[ℝ] ℝ) {f₁ f₂ : C(E, ℝ)}
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) :
    posPartCone Φ (f₁ + f₂) = posPartCone Φ f₁ + posPartCone Φ f₂ := by
  apply le_antisymm
  · refine csSup_le ⟨0, 0, fun _ => le_rfl, fun x => add_nonneg (hf₁ x) (hf₂ x), by simp⟩ ?_
    rintro r ⟨g, hg0, hgle, rfl⟩
    let g₁ : C(E, ℝ) := ⟨fun x => min (g x) (f₁ x), g.continuous.min f₁.continuous⟩
    let g₂ : C(E, ℝ) := g - g₁
    have hg₁0 : ∀ x, 0 ≤ g₁ x := fun x => le_min (hg0 x) (hf₁ x)
    have hg₁le : ∀ x, g₁ x ≤ f₁ x := fun x => min_le_right _ _
    have hg₂0 : ∀ x, 0 ≤ g₂ x := fun x => sub_nonneg.mpr (min_le_left _ _)
    have hg₂le : ∀ x, g₂ x ≤ f₂ x := fun x => by
      change g x - min (g x) (f₁ x) ≤ f₂ x
      have hx : g x ≤ f₁ x + f₂ x := hgle x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂ x
      · rw [min_eq_right h]; linarith
    have hsum : g = g₁ + g₂ := by ext x; simp [g₂]
    rw [hsum, map_add]
    exact add_le_add
      (le_csSup (posPartCone_bddAbove Φ f₁) ⟨g₁, hg₁0, hg₁le, rfl⟩)
      (le_csSup (posPartCone_bddAbove Φ f₂) ⟨g₂, hg₂0, hg₂le, rfl⟩)
  ·
    have h1 : ∀ r₁ ∈ {r : ℝ | ∃ g : C(E, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f₁ x) ∧ r = Φ g},
        r₁ + posPartCone Φ f₂ ≤ posPartCone Φ (f₁ + f₂) := by
      rintro r₁ ⟨g₁, hg₁0, hg₁le, rfl⟩
      rw [← le_sub_iff_add_le']
      refine csSup_le ⟨0, 0, fun _ => le_rfl, hf₂, by simp⟩ ?_
      rintro r₂ ⟨g₂, hg₂0, hg₂le, rfl⟩
      rw [le_sub_iff_add_le']
      refine le_csSup (posPartCone_bddAbove Φ (f₁ + f₂))
        ⟨g₁ + g₂, fun x => add_nonneg (hg₁0 x) (hg₂0 x), fun x => add_le_add (hg₁le x) (hg₂le x),
          by rw [map_add]⟩
    rw [← le_sub_iff_add_le]
    refine csSup_le ⟨0, 0, fun _ => le_rfl, hf₁, by simp⟩ ?_
    intro r₁ hr₁
    rw [le_sub_iff_add_le]
    exact h1 r₁ hr₁

private lemma posPartCone_smul (Φ : C(E, ℝ) →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    {f : C(E, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    posPartCone Φ (c • f) = c * posPartCone Φ f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · refine csSup_le ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, by simp⟩ ?_
      rintro r ⟨g, hg0, hgle, rfl⟩
      have hg : g = 0 := by ext x; exact le_antisymm (hgle x) (hg0 x)
      simp [hg]
    · exact posPartCone_nonneg Φ (fun _ => le_rfl)
  · apply le_antisymm
    · refine csSup_le ⟨0, 0, fun _ => le_rfl, fun x => mul_nonneg hc (hf x), by simp⟩ ?_
      rintro r ⟨g, hg0, hgle, rfl⟩
      have h1 : Φ (c⁻¹ • g) ≤ posPartCone Φ f :=
        le_csSup (posPartCone_bddAbove Φ f)
          ⟨c⁻¹ • g, fun x => mul_nonneg (inv_nonneg.mpr hc) (hg0 x),
           fun x => by
             change c⁻¹ * g x ≤ f x
             rw [inv_mul_le_iff₀ hc_pos]
             exact hgle x, rfl⟩
      rw [map_smul, smul_eq_mul] at h1
      have := mul_le_mul_of_nonneg_left h1 hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le ⟨0, 0, fun _ => le_rfl, hf, by simp⟩ ?_
      rintro r ⟨g, hg0, hgle, rfl⟩
      rw [le_div_iff₀' hc_pos]
      refine le_csSup (posPartCone_bddAbove Φ (c • f))
        ⟨c • g, fun x => mul_nonneg hc (hg0 x), fun x => mul_le_mul_of_nonneg_left (hgle x) hc,
          by rw [map_smul, smul_eq_mul]⟩



lemma riesz_complex_functional [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℂ C(E, ℂ)) :
    ∃ (ν₁ ν₂ ν₃ ν₄ : Measure E) (_ : IsFiniteMeasure ν₁) (_ : IsFiniteMeasure ν₂)
      (_ : IsFiniteMeasure ν₃) (_ : IsFiniteMeasure ν₄),
      ∀ g : C(E, ℂ),
        L g = (∫ x : E, g x ∂ν₁) - (∫ x : E, g x ∂ν₂) +
          Complex.I * ((∫ x : E, g x ∂ν₃) - (∫ x : E, g x ∂ν₄)) := by
  have hreal : ∀ Φ : C(E, ℝ) →L[ℝ] ℝ,
      ∃ (μ₁ μ₂ : Measure E) (_ : IsFiniteMeasure μ₁) (_ : IsFiniteMeasure μ₂),
        ∀ f : C(E, ℝ), Φ f = (∫ x : E, f x ∂μ₁) - (∫ x : E, f x ∂μ₂) := by
    intro Φ
    let posF : C(E, ℝ) → C(E, ℝ) := fun f => ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩
    let negF : C(E, ℝ) → C(E, ℝ) := fun f => ⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩
    let Pfun : C(E, ℝ) → ℝ := fun f => posPartCone Φ (posF f) - posPartCone Φ (negF f)
    have hP_pos : ∀ f : C(E, ℝ), (∀ x, 0 ≤ f x) → Pfun f = posPartCone Φ f := by
      intro f hf
      have h1 : posF f = f := by ext x; exact max_eq_left (hf x)
      have h2 : negF f = 0 := by ext x; exact max_eq_right (neg_nonpos.mpr (hf x))
      have h0 : posPartCone Φ 0 = 0 := by
        have := posPartCone_smul Φ (c := (0 : ℝ)) le_rfl (f := (0 : C(E, ℝ))) (fun _ => le_rfl)
        simpa using this
      dsimp [Pfun]; rw [h1, h2, h0, sub_zero]
    have hP_add : ∀ f₁ f₂ : C(E, ℝ), Pfun (f₁ + f₂) = Pfun f₁ + Pfun f₂ := by
      intro f₁ f₂
      have heq : posF (f₁ + f₂) + (negF f₁ + negF f₂) = (posF f₁ + posF f₂) + negF (f₁ + f₂) := by
        ext x
        change max (f₁ x + f₂ x) 0 + (max (-f₁ x) 0 + max (-f₂ x) 0) =
          (max (f₁ x) 0 + max (f₂ x) 0) + max (-(f₁ x + f₂ x)) 0
        have hdecomp : ∀ a : ℝ, max a 0 - max (-a) 0 = a := fun a => by
          rcases le_total 0 a with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
        linarith [hdecomp (f₁ x), hdecomp (f₂ x), hdecomp (f₁ x + f₂ x)]
      have h1 := congr_arg (posPartCone Φ) heq
      rw [posPartCone_add Φ (fun _ => le_max_right _ _) (fun x => add_nonneg (le_max_right _ _) (le_max_right _ _)),
          posPartCone_add Φ (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
          posPartCone_add Φ (fun x => add_nonneg (le_max_right _ _) (le_max_right _ _)) (fun _ => le_max_right _ _),
          posPartCone_add Φ (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)] at h1
      dsimp [Pfun]; linarith
    have hP_smul : ∀ (c : ℝ) (f : C(E, ℝ)), Pfun (c • f) = c * Pfun f := by
      intro c f
      rcases le_total 0 c with hc | hc
      · have h1 : posF (c • f) = c • posF f := by
          ext x; change max (c * f x) 0 = c * max (f x) 0
          rw [mul_max_of_nonneg _ _ hc, mul_zero]
        have h2 : negF (c • f) = c • negF f := by
          ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
          rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_neg]
        dsimp [Pfun]
        rw [h1, h2, posPartCone_smul Φ hc (fun _ => le_max_right _ _),
            posPartCone_smul Φ hc (fun _ => le_max_right _ _)]
        ring
      · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
        have h1 : posF (c • f) = (-c) • negF f := by
          ext x; change max (c * f x) 0 = (-c) * max (-f x) 0
          rw [mul_max_of_nonneg _ _ hc', mul_zero, neg_mul_neg]
        have h2 : negF (c • f) = (-c) • posF f := by
          ext x; change max (-(c * f x)) 0 = (-c) * max (f x) 0
          rw [mul_max_of_nonneg _ _ hc', mul_zero, neg_mul]
        dsimp [Pfun]
        rw [h1, h2, posPartCone_smul Φ hc' (fun _ => le_max_right _ _),
            posPartCone_smul Φ hc' (fun _ => le_max_right _ _)]
        ring
    let Λ₁ : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f => Pfun f.toContinuousMap
        map_add' := fun f₁ f₂ => hP_add f₁.toContinuousMap f₂.toContinuousMap
        map_smul' := fun c f => by
          have heq : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
          simp only [RingHom.id_apply, smul_eq_mul, heq]
          exact hP_smul c f.toContinuousMap
        monotone' := fun f₁ f₂ hle => by
          have hdiff : Pfun (f₂.toContinuousMap - f₁.toContinuousMap) =
              Pfun f₂.toContinuousMap - Pfun f₁.toContinuousMap := by
            have := hP_add f₁.toContinuousMap (f₂.toContinuousMap - f₁.toContinuousMap)
            rw [add_sub_cancel] at this; linarith
          have hnn : 0 ≤ Pfun (f₂.toContinuousMap - f₁.toContinuousMap) := by
            rw [hP_pos _ (fun x => sub_nonneg.mpr (hle x))]
            exact posPartCone_nonneg Φ (fun x => sub_nonneg.mpr (hle x))
          linarith }
    let Λ₂ : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f => Pfun f.toContinuousMap - Φ f.toContinuousMap
        map_add' := fun f₁ f₂ => by
          change Pfun (f₁.toContinuousMap + f₂.toContinuousMap) -
              Φ (f₁.toContinuousMap + f₂.toContinuousMap) = _
          rw [hP_add, map_add]; ring
        map_smul' := fun c f => by
          have heq : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
          simp only [RingHom.id_apply, smul_eq_mul, heq]
          rw [hP_smul, map_smul, smul_eq_mul]; ring
        monotone' := fun f₁ f₂ hle => by
          have hdiff : Pfun (f₂.toContinuousMap - f₁.toContinuousMap) -
              Φ (f₂.toContinuousMap - f₁.toContinuousMap) =
              (Pfun f₂.toContinuousMap - Φ f₂.toContinuousMap) -
              (Pfun f₁.toContinuousMap - Φ f₁.toContinuousMap) := by
            have h1 := hP_add f₁.toContinuousMap (f₂.toContinuousMap - f₁.toContinuousMap)
            rw [add_sub_cancel] at h1
            rw [map_sub]; linarith
          have hnn_f : ∀ x : E, 0 ≤ (f₂.toContinuousMap - f₁.toContinuousMap) x :=
            fun x => sub_nonneg.mpr (hle x)
          have hnn : 0 ≤ Pfun (f₂.toContinuousMap - f₁.toContinuousMap) -
              Φ (f₂.toContinuousMap - f₁.toContinuousMap) := by
            rw [hP_pos _ hnn_f]
            linarith [le_posPartCone Φ hnn_f]
          linarith }
    let μ₁ := RealRMK.rieszMeasure Λ₁
    let μ₂ := RealRMK.rieszMeasure Λ₂
    have hfin₁ : IsFiniteMeasure μ₁ := by
      constructor
      let oneC : C_c(E, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
      have hle := RealRMK.rieszMeasure_le_of_eq_one Λ₁ (f := oneC) (fun _ => zero_le_one)
        isCompact_univ (fun _ _ => rfl)
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hfin₂ : IsFiniteMeasure μ₂ := by
      constructor
      let oneC : C_c(E, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
      have hle := RealRMK.rieszMeasure_le_of_eq_one Λ₂ (f := oneC) (fun _ => zero_le_one)
        isCompact_univ (fun _ _ => rfl)
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    refine ⟨μ₁, μ₂, hfin₁, hfin₂, fun f => ?_⟩
    let fc : C_c(E, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
    have h1 : ∫ x : E, f x ∂μ₁ = Λ₁ fc := RealRMK.integral_rieszMeasure Λ₁ fc
    have h2 : ∫ x : E, f x ∂μ₂ = Λ₂ fc := RealRMK.integral_rieszMeasure Λ₂ fc
    rw [h1, h2]
    change Φ f = Pfun f - (Pfun f - Φ f)
    ring

  let emb : C(E, ℝ) →L[ℝ] C(E, ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ E
  let Φ_re : C(E, ℝ) →L[ℝ] ℝ := Complex.reCLM.comp ((L.restrictScalars ℝ).comp emb)
  let Φ_im : C(E, ℝ) →L[ℝ] ℝ := Complex.imCLM.comp ((L.restrictScalars ℝ).comp emb)
  obtain ⟨ν₁, ν₂, h1, h2, hre⟩ := hreal Φ_re
  obtain ⟨ν₃, ν₄, h3, h4, him⟩ := hreal Φ_im
  refine ⟨ν₁, ν₂, ν₃, ν₄, h1, h2, h3, h4, fun g => ?_⟩
  let gre : C(E, ℝ) := ⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(E, ℝ) := ⟨fun x => (g x).im, Complex.continuous_im.comp g.continuous⟩
  have hg_split : g = emb gre + Complex.I • emb gim := by
    ext x
    change g x = ((g x).re : ℂ) + Complex.I * ((g x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hL_real : ∀ f : C(E, ℝ),
      L (emb f) = (((∫ x : E, f x ∂ν₁) - (∫ x : E, f x ∂ν₂) : ℝ) : ℂ) +
        Complex.I * (((∫ x : E, f x ∂ν₃) - (∫ x : E, f x ∂ν₄) : ℝ) : ℂ) := by
    intro f
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      exact hre f
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      exact him f
  have hint_c : ∀ (ν : Measure E) [IsFiniteMeasure ν],
      ∫ x : E, g x ∂ν = ((∫ x : E, gre x ∂ν : ℝ) : ℂ) + Complex.I * ((∫ x : E, gim x ∂ν : ℝ) : ℂ) := by
    intro ν _
    have hgre_int : Integrable (fun x : E => gre x) ν :=
      gre.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgim_int : Integrable (fun x : E => gim x) ν :=
      gim.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : Integrable (fun x : E => (gre x : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp hgre_int
    have h2 : Integrable (fun x : E => Complex.I * (gim x : ℂ)) ν :=
      (Complex.ofRealCLM.integrable_comp hgim_int).const_mul Complex.I
    have hpt : (fun x : E => g x) = fun x : E => (gre x : ℂ) + Complex.I * (gim x : ℂ) := by
      ext x; dsimp [gre, gim]; rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hpt, integral_add h1 h2, integral_const_mul]
    congr 1
    · exact Complex.ofRealCLM.integral_comp_comm hgre_int
    · congr 1
      exact Complex.ofRealCLM.integral_comp_comm hgim_int
  rw [hint_c ν₁, hint_c ν₂, hint_c ν₃, hint_c ν₄, hg_split, map_add, map_smul, smul_eq_mul,
    hL_real gre, hL_real gim]
  push_cast
  ring

end JordanRiesz




noncomputable def cauchyTransform (ν : Measure ℂ) (w : ℂ) : ℂ :=
  ∫ z : ℂ, (w - z)⁻¹ ∂ν


lemma analyticOnNhd_cauchyTransform {S : Set ℂ} (hS : IsCompact S)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hsupp : ν Sᶜ = 0) :
    AnalyticOnNhd ℂ (cauchyTransform ν) Sᶜ := by
  intro w₀ hw₀
  have hopen : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen w₀ hw₀ with ⟨r, hr, hball⟩

  have hdist : ∀ z ∈ S, r ≤ ‖w₀ - z‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) hz
  let c : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * ∫ z : ℂ, ((w₀ - z)⁻¹) ^ (n + 1) ∂ν
  have hmem_S : ∀ᵐ z ∂ν, z ∈ S := by rwa [ae_iff]
  have hint_n : ∀ n : ℕ, Integrable (fun z : ℂ => ((w₀ - z)⁻¹) ^ (n + 1)) ν := by
    intro n
    refine Integrable.mono' (integrable_const ((r⁻¹) ^ (n + 1))) ?_ ?_
    · exact (by fun_prop : Measurable fun z : ℂ => ((w₀ - z)⁻¹) ^ (n + 1)).aestronglyMeasurable
    · filter_upwards [hmem_S] with z hz
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
        (inv_anti₀ hr (hdist z hz)) (n + 1)
  have hseries : HasFPowerSeriesOnBall (cauchyTransform ν)
      (FormalMultilinearSeries.ofScalars ℂ c) w₀ (ENNReal.ofReal (r / 2)) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
    ·
      refine FormalMultilinearSeries.le_radius_of_bound _ ((ν Set.univ).toReal * r⁻¹) fun n => ?_
      have hnorm_c : ‖FormalMultilinearSeries.ofScalars ℂ c n‖ ≤ ‖c n‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
        change ‖c n • (List.ofFn m).prod‖ ≤ ‖c n‖ * ∏ i : Fin n, ‖m i‖
        rw [smul_eq_mul, norm_mul, List.prod_ofFn, norm_prod]
      have hcn : ‖c n‖ ≤ (ν Set.univ).toReal * (r⁻¹) ^ (n + 1) := by
        dsimp [c]
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        calc ‖∫ z : ℂ, ((w₀ - z)⁻¹) ^ (n + 1) ∂ν‖
            ≤ ∫ _z : ℂ, (r⁻¹) ^ (n + 1) ∂ν := by
              refine norm_integral_le_of_norm_le (integrable_const _) ?_
              filter_upwards [hmem_S] with z hz
              rw [norm_pow, norm_inv]
              exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hr (hdist z hz)) _
          _ = (ν Set.univ).toReal * (r⁻¹) ^ (n + 1) := by simp [Measure.real]
      have hpow : (r⁻¹) ^ (n + 1) * (r / 2) ^ n = r⁻¹ * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ', mul_assoc, ← mul_pow]
        congr 1; congr 1; field_simp [hr.ne']
      have hr2_nn : 0 ≤ r / 2 := by positivity
      rw [Real.coe_toNNReal _ hr2_nn]
      calc ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (r / 2) ^ n
          ≤ ‖c n‖ * (r / 2) ^ n := mul_le_mul_of_nonneg_right hnorm_c (by positivity)
        _ ≤ ((ν Set.univ).toReal * (r⁻¹) ^ (n + 1)) * (r / 2) ^ n :=
            mul_le_mul_of_nonneg_right hcn (by positivity)
        _ = (ν Set.univ).toReal * ((r⁻¹) ^ (n + 1) * (r / 2) ^ n) := by ring
        _ = (ν Set.univ).toReal * (r⁻¹ * (1 / 2 : ℝ) ^ n) := by rw [hpow]
        _ ≤ (ν Set.univ).toReal * (r⁻¹ * 1) := by
            gcongr
            exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = (ν Set.univ).toReal * r⁻¹ := by rw [mul_one]
    ·
      intro y hy
      have hy_lt : ‖y‖ < r / 2 := by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
      have hterm : ∀ n : ℕ, FormalMultilinearSeries.ofScalars ℂ c n (fun _ => y) =
          ∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν := by
        intro n
        rw [FormalMultilinearSeries.ofScalars_apply_eq]
        dsimp [c]
        rw [mul_right_comm, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [neg_eq_neg_one_mul (y * _), mul_pow, mul_pow, pow_succ]
        ring
      simp_rw [hterm]
      have hsum_pt : ∀ z ∈ S, HasSum (fun n : ℕ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹)
          ((w₀ + y - z)⁻¹) := by
        intro z hz
        have hlt : ‖-(y * (w₀ - z)⁻¹)‖ < 1 := by
          rw [norm_neg, norm_mul, norm_inv]
          have h1 : r ≤ ‖w₀ - z‖ := hdist z hz
          calc ‖y‖ * ‖w₀ - z‖⁻¹ < (r / 2) * r⁻¹ := by
                calc ‖y‖ * ‖w₀ - z‖⁻¹ ≤ ‖y‖ * r⁻¹ :=
                      mul_le_mul_of_nonneg_left (inv_anti₀ hr h1) (norm_nonneg y)
                  _ < (r / 2) * r⁻¹ := mul_lt_mul_of_pos_right hy_lt (inv_pos.mpr hr)
            _ = 1 / 2 := by field_simp [hr.ne']
            _ < 1 := by norm_num
        have hgeo := (hasSum_geometric_of_norm_lt_one hlt).mul_right (w₀ - z)⁻¹
        have hwz : w₀ - z ≠ 0 := by intro h0; have := hdist z hz; rw [h0, norm_zero] at this; linarith
        have hsum_ne : w₀ + y - z ≠ 0 := by
          intro h0
          have : ‖y‖ = ‖w₀ - z‖ := by
            have : y = -(w₀ - z) := by linear_combination h0
            rw [this, norm_neg]
          linarith [hdist z hz]
        have heq_val : (1 - -(y * (w₀ - z)⁻¹))⁻¹ * (w₀ - z)⁻¹ = (w₀ + y - z)⁻¹ := by
          rw [sub_neg_eq_add, ← mul_inv, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hwz, mul_one]
          congr 1; ring
        rwa [heq_val] at hgeo
      have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * r⁻¹) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right r⁻¹
      have hHasSum : HasSum (fun n : ℕ => ∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν)
          (∫ z : ℂ, (w₀ + y - z)⁻¹ ∂ν) := by
        have h_int_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm
          (F := fun n z => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) (μ := ν)
          (fun n => by
            have hrew : (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) =
                fun z : ℂ => ((-1 : ℂ) ^ n * y ^ n) * ((w₀ - z)⁻¹) ^ (n + 1) := by
              ext z; rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ]; ring
            rw [hrew]; exact (hint_n n).const_mul _)
          (by
            refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
              (fun n => ?_) (hsumm.mul_left (ν Set.univ).toReal)
            calc ∫ z : ℂ, ‖(-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹‖ ∂ν
                ≤ ∫ _z : ℂ, ((1 / 2 : ℝ) ^ n * r⁻¹) ∂ν := by
                  refine integral_mono_ae ?_ (integrable_const _) ?_
                  · have hrew : (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) =
                        fun z : ℂ => ((-1 : ℂ) ^ n * y ^ n) * ((w₀ - z)⁻¹) ^ (n + 1) := by
                      ext z; rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ]; ring
                    have hint_eq : Integrable (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) ν := by
                      rw [hrew]; exact (hint_n n).const_mul _
                    exact hint_eq.norm
                  · filter_upwards [hmem_S] with z hz
                    rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_inv]
                    have h1 : ‖w₀ - z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (hdist z hz)
                    have h2 : ‖y‖ * ‖w₀ - z‖⁻¹ ≤ 1 / 2 := by
                      calc ‖y‖ * ‖w₀ - z‖⁻¹ ≤ (r / 2) * r⁻¹ :=
                            mul_le_mul hy_lt.le h1 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
                        _ = 1 / 2 := by field_simp [hr.ne']
                    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2 n) h1
                      (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
              _ = (ν Set.univ).toReal * ((1 / 2 : ℝ) ^ n * r⁻¹) := by simp [Measure.real])
        have hsumm_i : Summable (fun n : ℕ => ∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν) :=
          Summable.of_norm_bounded (hsumm.mul_left (ν Set.univ).toReal) fun n => by
            calc ‖∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν‖
                ≤ ∫ z : ℂ, ‖(-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹‖ ∂ν := norm_integral_le_integral_norm _
              _ ≤ ∫ _z : ℂ, ((1 / 2 : ℝ) ^ n * r⁻¹) ∂ν := by
                  refine integral_mono_ae ?_ (integrable_const _) ?_
                  · have hrew : (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) =
                        fun z : ℂ => ((-1 : ℂ) ^ n * y ^ n) * ((w₀ - z)⁻¹) ^ (n + 1) := by
                      ext z; rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ]; ring
                    have hint_eq : Integrable (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) ν := by
                      rw [hrew]; exact (hint_n n).const_mul _
                    exact hint_eq.norm
                  · filter_upwards [hmem_S] with z hz
                    rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_inv]
                    have h1 : ‖w₀ - z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (hdist z hz)
                    have h2 : ‖y‖ * ‖w₀ - z‖⁻¹ ≤ 1 / 2 := by
                      calc ‖y‖ * ‖w₀ - z‖⁻¹ ≤ (r / 2) * r⁻¹ :=
                            mul_le_mul hy_lt.le h1 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
                        _ = 1 / 2 := by field_simp [hr.ne']
                    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2 n) h1
                      (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
              _ = (ν Set.univ).toReal * ((1 / 2 : ℝ) ^ n * r⁻¹) := by simp [Measure.real]
        have heq_int : ∫ z : ℂ, (∑' n : ℕ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) ∂ν =
            ∫ z : ℂ, (w₀ + y - z)⁻¹ ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hmem_S] with z hz
          exact (hsum_pt z hz).tsum_eq
        rw [← heq_int, ← h_int_tsum]
        exact hsumm_i.hasSum
      exact hHasSum
  exact hseries.analyticAt


lemma cauchyTransform_laurent {R : ℝ} (hR : 0 ≤ R) (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) {w : ℂ} (hw : R < ‖w‖) :
    HasSum (fun n : ℕ => w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂ν) (cauchyTransform ν w) := by
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt hR hw
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  have hmem : ∀ᵐ z ∂ν, z ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hint_n : ∀ n : ℕ, Integrable (fun z : ℂ => z ^ n) ν := fun n =>
    Integrable.mono' (integrable_const (R ^ n)) (by fun_prop : Continuous fun z : ℂ => z ^ n).aestronglyMeasurable
      (by filter_upwards [hmem] with z hz; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hz) n)
  have hrew : ∀ n : ℕ, w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂ν = ∫ z : ℂ, (z * w⁻¹) ^ n * w⁻¹ ∂ν := by
    intro n
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mul_pow, pow_succ]; ring
  simp_rw [hrew]
  have hq : R / ‖w‖ < 1 := (div_lt_one hw0).mpr hw
  have hsumm : Summable (fun n : ℕ => (R / ‖w‖) ^ n * ‖w‖⁻¹) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_right ‖w‖⁻¹
  have hint_fn : ∀ n : ℕ, Integrable (fun z : ℂ => (z * w⁻¹) ^ n * w⁻¹) ν := fun n => by
    have h1 : (fun z : ℂ => (z * w⁻¹) ^ n * w⁻¹) = fun z : ℂ => w⁻¹ ^ (n + 1) * z ^ n := by
      ext z; rw [mul_pow, pow_succ]; ring
    rw [h1]; exact (hint_n n).const_mul _
  have hnorm_bd : ∀ n : ℕ, ∫ z : ℂ, ‖(z * w⁻¹) ^ n * w⁻¹‖ ∂ν ≤
      (ν Set.univ).toReal * ((R / ‖w‖) ^ n * ‖w‖⁻¹) := fun n => by
    calc ∫ z : ℂ, ‖(z * w⁻¹) ^ n * w⁻¹‖ ∂ν
        ≤ ∫ _z : ℂ, ((R / ‖w‖) ^ n * ‖w‖⁻¹) ∂ν := by
          refine integral_mono_ae (hint_fn n).norm (integrable_const _) ?_
          filter_upwards [hmem] with z hz
          rw [norm_mul, norm_pow, norm_mul, norm_inv, ← div_eq_mul_inv]
          have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
          refine mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz_norm hw0.le) n)
            (inv_nonneg.mpr hw0.le)
      _ = (ν Set.univ).toReal * ((R / ‖w‖) ^ n * ‖w‖⁻¹) := by simp [Measure.real]
  have hsumm_norm : Summable (fun n : ℕ => ∫ z : ℂ, ‖(z * w⁻¹) ^ n * w⁻¹‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm_bd
      (hsumm.mul_left (ν Set.univ).toReal)
  have h_int_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hint_fn hsumm_norm
  have hsumm_i : Summable (fun n : ℕ => ∫ z : ℂ, (z * w⁻¹) ^ n * w⁻¹ ∂ν) :=
    Summable.of_norm_bounded hsumm_norm fun n => norm_integral_le_integral_norm _
  have heq_int : ∫ z : ℂ, (∑' n : ℕ, (z * w⁻¹) ^ n * w⁻¹) ∂ν = cauchyTransform ν w := by
    unfold cauchyTransform
    refine integral_congr_ae ?_
    filter_upwards [hmem] with z hz
    have hlt : ‖z * w⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one hw0]
      exact lt_of_le_of_lt (by simpa using hz) hw
    have hgeo := (hasSum_geometric_of_norm_lt_one hlt).mul_right w⁻¹
    have hwz : w - z ≠ 0 := by
      intro h0
      have : w = z := sub_eq_zero.mp h0
      have hz' : ‖z‖ ≤ R := by simpa using hz
      rw [this] at hw; linarith
    have heq_val : (1 - z * w⁻¹)⁻¹ * w⁻¹ = (w - z)⁻¹ := by
      rw [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hwne, mul_one]
    rw [heq_val] at hgeo
    exact hgeo.tsum_eq
  rw [← heq_int, ← h_int_tsum]
  exact hsumm_i.hasSum

lemma norm_cauchyTransform_le {R : ℝ} (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) {w : ℂ} (hw : R < ‖w‖) :
    ‖cauchyTransform ν w‖ ≤ (ν Set.univ).toReal / (‖w‖ - R) := by
  have hmem : ∀ᵐ z ∂ν, z ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  unfold cauchyTransform
  calc ‖∫ z : ℂ, (w - z)⁻¹ ∂ν‖
      ≤ ∫ _z : ℂ, (‖w‖ - R)⁻¹ ∂ν := by
        refine norm_integral_le_of_norm_le (integrable_const _) ?_
        filter_upwards [hmem] with z hz
        rw [norm_inv]
        refine inv_anti₀ (by linarith) ?_
        have h1 : ‖z‖ ≤ R := by simpa using hz
        have := norm_sub_norm_le w z
        linarith
    _ = (ν Set.univ).toReal / (‖w‖ - R) := by simp [Measure.real, div_eq_mul_inv]






lemma exists_boundary_singularity (p : FormalMultilinearSeries ℂ ℂ ℂ) (w₀ : ℂ)
    (hpos : 0 < p.radius) (hfin : p.radius ≠ ⊤) :
    ∃ a ∈ sphere w₀ p.radius.toReal,
      ¬ ∃ (ε : ℝ) (_ : 0 < ε) (g : ℂ → ℂ),
          AnalyticOnNhd ℂ g (ball a ε) ∧
          Set.EqOn g (fun w => p.sum (w - w₀)) (ball a ε ∩ ball w₀ p.radius.toReal) := by
  set R₀ : ℝ := p.radius.toReal
  have hR₀ : 0 < R₀ := ENNReal.toReal_pos hpos.ne' hfin
  have hR₀_enn : ENNReal.ofReal R₀ = p.radius := ENNReal.ofReal_toReal hfin
  let T : ℂ → ℂ := fun w => p.sum (w - w₀)
  have hT_ser : HasFPowerSeriesOnBall T p w₀ p.radius :=
    ⟨le_rfl, hpos, fun {y} hy => by simpa [T] using p.hasSum hy⟩
  have hT_an : AnalyticOnNhd ℂ T (ball w₀ R₀) := by
    intro w hw
    have hw_eb : w ∈ Metric.eball w₀ p.radius := by
      rw [Metric.mem_eball, edist_dist, ← hR₀_enn]
      exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mpr (by simpa [Metric.mem_ball] using hw)
    exact hT_ser.analyticAt_of_mem hw_eb
  by_contra hno
  push Not at hno
  have hext : ∀ a ∈ sphere w₀ R₀, ∃ (ε : ℝ) (_ : 0 < ε) (g : ℂ → ℂ),
      AnalyticOnNhd ℂ g (ball a ε) ∧ Set.EqOn g T (ball a ε ∩ ball w₀ R₀) := by
    intro a ha
    exact hno a ha
  choose ε hε_pos g hg_an hg_eq using fun a : sphere w₀ R₀ => hext a.1 a.2
  have hcomp : IsCompact (sphere w₀ R₀) := isCompact_sphere w₀ R₀
  have hcov : sphere w₀ R₀ ⊆ ⋃ a : sphere w₀ R₀, ball a.1 (ε a / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by have := hε_pos ⟨x, hx⟩; positivity)⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun a : sphere w₀ R₀ => ball a.1 (ε a / 2))
    (fun _ => isOpen_ball) hcov
  have hU_open : IsOpen (ball w₀ R₀ ∪ ⋃ a ∈ s, ball a.1 (ε a / 2)) :=
    isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
  have hcl_sub : closedBall w₀ R₀ ⊆ ball w₀ R₀ ∪ ⋃ a ∈ s, ball a.1 (ε a / 2) := by
    intro w hw
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hw) with heq | hlt
    · exact Or.inr (hs (Metric.mem_sphere.mpr heq))
    · exact Or.inl (Metric.mem_ball.mpr hlt)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := (isCompact_closedBall w₀ R₀).exists_thickening_subset_open
    hU_open hcl_sub
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η < δ₁ ∧ η < R₀ / 2 ∧ ∀ a ∈ s, η < ε a / 4 := by
    let S_vals : Finset ℝ := insert δ₁ (insert (R₀ / 2) (s.image (fun a => ε a / 4)))
    have hSne : S_vals.Nonempty := Finset.insert_nonempty _ _
    have hpos_all : ∀ x ∈ S_vals, 0 < x := by
      intro x hx
      simp only [S_vals, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨a, _, rfl⟩
      · exact hδ₁_pos
      · positivity
      · have := hε_pos a; positivity
    set m := S_vals.min' hSne
    have hm_pos : 0 < m := hpos_all m (Finset.min'_mem _ _)
    refine ⟨m / 2, by positivity, ?_, ?_, ?_⟩
    · have : m ≤ δ₁ := Finset.min'_le _ _ (by simp [S_vals])
      linarith
    · have : m ≤ R₀ / 2 := Finset.min'_le _ _ (by simp [S_vals])
      linarith
    · intro a ha
      have hmem : ε a / 4 ∈ S_vals := by
        simp only [S_vals, Finset.mem_insert, Finset.mem_image]
        exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
      have : m ≤ ε a / 4 := Finset.min'_le _ _ hmem
      linarith
  obtain ⟨η, hη_pos, hη_δ₁, hη_R₀, hη_ε⟩ := hη_ex
  have hball_cov : ball w₀ (R₀ + η) ⊆ ball w₀ R₀ ∪ ⋃ a ∈ s, ball a.1 (ε a / 2) := by
    intro w hw
    have hth : w ∈ Metric.thickening δ₁ (closedBall w₀ R₀) := by
      rw [Metric.mem_thickening_iff]
      by_cases hwin : w ∈ closedBall w₀ R₀
      · exact ⟨w, hwin, by simpa using hδ₁_pos⟩
      · have hgt : R₀ < ‖w - w₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hwin
        have hw_pos : 0 < ‖w - w₀‖ := lt_trans hR₀ hgt
        let w' : ℂ := w₀ + ((R₀ / ‖w - w₀‖ : ℝ) : ℂ) * (w - w₀)
        refine ⟨w', ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : w' - w₀ = ((R₀ / ‖w - w₀‖ : ℝ) : ℂ) * (w - w₀) := by simp [w']
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR₀ hw_pos),
            div_mul_cancel₀ _ hw_pos.ne']
        · rw [dist_eq_norm]
          have h1 : w - w' = (((1 - R₀ / ‖w - w₀‖ : ℝ) : ℂ)) * (w - w₀) := by dsimp [w']; push_cast; ring
          have hnn : 0 ≤ 1 - R₀ / ‖w - w₀‖ := sub_nonneg.mpr ((div_le_one hw_pos).mpr hgt.le)
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
          have h2 : (1 - R₀ / ‖w - w₀‖) * ‖w - w₀‖ = ‖w - w₀‖ - R₀ := by field_simp [hw_pos.ne']
          rw [h2]
          have hlt : ‖w - w₀‖ < R₀ + η := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          linarith
    exact hδ₁_sub hth


  have hcompat : ∀ w ∈ ball w₀ (R₀ + η), ∀ a₁ ∈ s, ∀ a₂ ∈ s,
      w ∈ ball a₁.1 (ε a₁ / 2) → w ∈ ball a₂.1 (ε a₂ / 2) → g a₁ w = g a₂ w := by
    intro w hw a₁ ha₁ a₂ ha₂ hw₁ hw₂

    have hex_u : ∃ u : ℂ, u ∈ ball a₁.1 (ε a₁) ∩ ball a₂.1 (ε a₂) ∧ u ∈ ball w₀ R₀ := by
      by_cases hwin : w ∈ ball w₀ R₀
      · exact ⟨w, ⟨ball_subset_ball (by linarith [hε_pos a₁]) hw₁,
                   ball_subset_ball (by linarith [hε_pos a₂]) hw₂⟩, hwin⟩
      · have hdist_ge : R₀ ≤ ‖w - w₀‖ := by
          simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hwin
        have hdist_lt : ‖w - w₀‖ < R₀ + η := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hw_pos : 0 < ‖w - w₀‖ := lt_of_lt_of_le hR₀ hdist_ge
        set t : ℝ := (R₀ - η) / ‖w - w₀‖
        have ht_pos : 0 < t := div_pos (by linarith) hw_pos
        have ht_le : t ≤ 1 := (div_le_one hw_pos).mpr (by linarith)
        let u : ℂ := w₀ + (t : ℂ) * (w - w₀)
        have hu_in : u ∈ ball w₀ R₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 : u - w₀ = (t : ℂ) * (w - w₀) := by simp [u]
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          dsimp [t]
          rw [div_mul_cancel₀ _ hw_pos.ne']
          linarith
        have huw : dist u w < 2 * η := by
          rw [dist_eq_norm]
          have h1 : u - w = ((t - 1 : ℝ) : ℂ) * (w - w₀) := by dsimp [u]; push_cast; ring
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith), neg_sub]
          have h2 : (1 - t) * ‖w - w₀‖ = ‖w - w₀‖ - (R₀ - η) := by
            dsimp [t]; field_simp [hw_pos.ne']
          rw [h2]; linarith
        refine ⟨u, ⟨?_, ?_⟩, hu_in⟩
        · have h1 := hη_ε a₁ ha₁
          calc dist u a₁.1 ≤ dist u w + dist w a₁.1 := dist_triangle _ _ _
            _ < 2 * η + ε a₁ / 2 := add_lt_add huw hw₁
            _ < ε a₁ := by linarith
        · have h2 := hη_ε a₂ ha₂
          calc dist u a₂.1 ≤ dist u w + dist w a₂.1 := dist_triangle _ _ _
            _ < 2 * η + ε a₂ / 2 := add_lt_add huw hw₂
            _ < ε a₂ := by linarith
    rcases hex_u with ⟨u, ⟨hu₁, hu₂⟩, hu₀⟩

    have hconv : Convex ℝ (ball a₁.1 (ε a₁) ∩ ball a₂.1 (ε a₂)) :=
      (convex_ball _ _).inter (convex_ball _ _)
    have hopen : IsOpen (ball a₁.1 (ε a₁) ∩ ball a₂.1 (ε a₂)) := isOpen_ball.inter isOpen_ball
    have hev : g a₁ =ᶠ[𝓝 u] g a₂ := by
      filter_upwards [(hopen.inter isOpen_ball).mem_nhds ⟨⟨hu₁, hu₂⟩, hu₀⟩] with z ⟨⟨hz₁, hz₂⟩, hz₀⟩
      rw [hg_eq a₁ ⟨hz₁, hz₀⟩, hg_eq a₂ ⟨hz₂, hz₀⟩]
    have hfreq : ∃ᶠ z in 𝓝[≠] u, g a₁ z = g a₂ z :=
      (hev.filter_mono nhdsWithin_le_nhds).frequently
    have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((hg_an a₁).mono Set.inter_subset_left) ((hg_an a₂).mono Set.inter_subset_right)
      hconv.isPreconnected ⟨hu₁, hu₂⟩ hfreq
    exact heqOn ⟨ball_subset_ball (by linarith [hε_pos a₁]) hw₁,
                 ball_subset_ball (by linarith [hε_pos a₂]) hw₂⟩

  let G : ℂ → ℂ := fun w =>
    if h : ∃ a ∈ s, w ∈ ball a.1 (ε a / 2) then g h.choose w else T w
  have hG_eq_T : Set.EqOn G T (ball w₀ R₀) := by
    intro w hw
    dsimp [G]
    split_ifs with h
    · exact hg_eq h.choose ⟨ball_subset_ball (by linarith [hε_pos h.choose]) h.choose_spec.2, hw⟩
    · rfl
  have hG_diff : DifferentiableOn ℂ G (ball w₀ (R₀ + η)) := by
    intro w hw
    rcases hball_cov hw with hwin | hw_cov
    ·
      have hT_diff : DifferentiableAt ℂ T w := (hT_an w hwin).differentiableAt
      have hev : G =ᶠ[𝓝 w] T := Filter.eventually_of_mem (isOpen_ball.mem_nhds hwin) hG_eq_T
      exact (hT_diff.congr_of_eventuallyEq hev).differentiableWithinAt
    ·
      simp only [Set.mem_iUnion] at hw_cov
      rcases hw_cov with ⟨a, ha, hwa⟩
      have hga_diff : DifferentiableAt ℂ (g a) w :=
        (hg_an a w (ball_subset_ball (by linarith [hε_pos a]) hwa)).differentiableAt
      have hev : G =ᶠ[𝓝 w] g a := by
        filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds ⟨hwa, hw⟩] with z ⟨hza, hz_big⟩
        dsimp [G]
        have hex_z : ∃ b ∈ s, z ∈ ball b.1 (ε b / 2) := ⟨a, ha, hza⟩
        rw [dif_pos hex_z]
        exact hcompat z hz_big hex_z.choose hex_z.choose_spec.1 a ha hex_z.choose_spec.2 hza
      exact (hga_diff.congr_of_eventuallyEq hev).differentiableWithinAt

  let R₁ : ℝ≥0 := ⟨R₀ + η / 2, by linarith⟩
  have hG_diff_cl : DifferentiableOn ℂ G (closedBall w₀ (R₁ : ℝ)) :=
    hG_diff.mono (closedBall_subset_ball (by change R₀ + η / 2 < R₀ + η; linarith))
  have hG_ser' := hG_diff_cl.hasFPowerSeriesOnBall
    (show (0 : ℝ≥0) < R₁ by exact_mod_cast (by linarith : (0 : ℝ) < R₀ + η / 2))
  have hT_at : HasFPowerSeriesAt T p w₀ := hT_ser.hasFPowerSeriesAt
  have hG_at_T : HasFPowerSeriesAt T _ w₀ :=
    hG_ser'.hasFPowerSeriesAt.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR₀))
      (fun z hz => hG_eq_T hz))
  have hp_eq : p = _ := hT_at.eq_formalMultilinearSeries hG_at_T
  have hrad_ge : ENNReal.ofReal (R₀ + η / 2) ≤ p.radius := by
    rw [hp_eq]
    have hR₁_eq : ENNReal.ofReal (R₀ + η / 2) = (R₁ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]; rfl
    rw [hR₁_eq]
    exact hG_ser'.r_le
  rw [← hR₀_enn] at hrad_ge
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hrad_ge
  linarith



lemma volume_segment_eq_zero (w₀ a : ℂ) : volume (segment ℝ w₀ a) = 0 := by
  let L : Submodule ℝ ℂ := Submodule.span ℝ {a - w₀}
  have hne_top : L ≠ ⊤ := by
    intro htop
    have hrank : Module.finrank ℝ L = Module.finrank ℝ (⊤ : Submodule ℝ ℂ) := by rw [htop]
    rw [finrank_top, Complex.finrank_real_complex] at hrank
    have hle : Module.finrank ℝ L ≤ 1 := by
      by_cases h0 : a - w₀ = 0
      · have hLbot : L = ⊥ := by dsimp [L]; rw [h0, Submodule.span_zero_singleton]
        rw [hLbot]; simp
      · exact le_of_eq (finrank_span_singleton h0)
    omega
  have hL_null : volume (L : Set ℂ) = 0 := Measure.addHaar_submodule volume L hne_top
  have hsub : segment ℝ w₀ a ⊆ (fun z => w₀ + z) '' (L : Set ℂ) := by
    rintro z ⟨t₁, t₂, _, _, hsum, rfl⟩
    refine ⟨t₂ • (a - w₀), Submodule.smul_mem L t₂ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    have h1 : t₁ = 1 - t₂ := by linarith
    rw [h1, sub_smul, one_smul, smul_sub]
    abel
  refine measure_mono_null hsub ?_
  rw [show (fun z => w₀ + z) '' (L : Set ℂ) = (fun z => z + w₀) '' (L : Set ℂ) by
    ext z; simp [add_comm]]
  simpa using hL_null


noncomputable def corridor (w₀ a : ℂ) (δ : ℝ) : Set ℂ :=
  Metric.thickening δ (segment ℝ w₀ a)

lemma isOpen_corridor (w₀ a : ℂ) (δ : ℝ) : IsOpen (corridor w₀ a δ) :=
  Metric.isOpen_thickening

lemma convex_corridor (w₀ a : ℂ) (δ : ℝ) : Convex ℝ (corridor w₀ a δ) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  rw [corridor, Metric.mem_thickening_iff] at hx hy ⊢
  rcases hx with ⟨p, hp, hxp⟩
  rcases hy with ⟨q, hq, hyq⟩
  refine ⟨c₁ • p + c₂ • q, (convex_segment w₀ a) hp hq hc₁ hc₂ hsum, ?_⟩
  rw [dist_eq_norm] at hxp hyq ⊢
  have hrew : (c₁ • x + c₂ • y) - (c₁ • p + c₂ • q) = c₁ • (x - p) + c₂ • (y - q) := by
    simp only [smul_sub]; abel
  rw [hrew]
  calc ‖c₁ • (x - p) + c₂ • (y - q)‖
      ≤ ‖c₁ • (x - p)‖ + ‖c₂ • (y - q)‖ := norm_add_le _ _
    _ = c₁ * ‖x - p‖ + c₂ * ‖y - q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    _ < c₁ * δ + c₂ * δ := by
        rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
        · have hc₂' : c₂ = 1 := by linarith
          subst hc₂'; simpa using hyq
        · rcases eq_or_lt_of_le hc₂ with rfl | hc₂'
          · have hc₁'' : c₁ = 1 := by linarith
            subst hc₁''; simpa using hxp
          · exact add_lt_add (mul_lt_mul_of_pos_left hxp hc₁') (mul_lt_mul_of_pos_left hyq hc₂')
    _ = δ := by rw [← add_mul, hsum, one_mul]

lemma tendsto_volume_corridor (w₀ a : ℂ) :
    Tendsto (fun n : ℕ => volume (corridor w₀ a (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => corridor w₀ a (1 / ((n : ℝ) + 1))) := fun m n hmn =>
    Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) _
  have hcomp_seg : IsCompact (segment ℝ w₀ a) := by
    have heq : segment ℝ w₀ a = (fun t : ℝ => (1 - t) • w₀ + t • a) '' Set.Icc (0 : ℝ) 1 := by
      ext z
      simp only [segment, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
        refine ⟨t₂, ⟨ht₂, by linarith⟩, ?_⟩
        rw [show 1 - t₂ = t₁ by linarith]
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  have hinter : (⋂ n : ℕ, corridor w₀ a (1 / ((n : ℝ) + 1))) = segment ℝ w₀ a := by
    ext z
    simp only [Set.mem_iInter, corridor]
    constructor
    · intro h
      have h0 : Metric.infDist z (segment ℝ w₀ a) = 0 := by
        refine le_antisymm ?_ Metric.infDist_nonneg
        by_contra hpos
        push Not at hpos
        have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rcases ((tendsto_order.mp hlim).2 _ hpos).exists with ⟨n, hn⟩
        have hlt := (Metric.mem_thickening_iff_infDist_lt ⟨w₀, left_mem_segment ℝ w₀ a⟩).mp (h n)
        linarith
      exact (hcomp_seg.isClosed.mem_iff_infDist_zero ⟨w₀, left_mem_segment ℝ w₀ a⟩).mpr h0
    · intro hz n
      exact Metric.self_subset_thickening (by positivity) _ hz
  have hbdd : volume (corridor w₀ a (1 / (((0 : ℕ) : ℝ) + 1))) ≠ ⊤ := by
    have hsub : corridor w₀ a (1 / (((0 : ℕ) : ℝ) + 1)) ⊆ closedBall (0 : ℂ) (max ‖w₀‖ ‖a‖ + 2) := by
      intro z hz
      rw [corridor, Metric.mem_thickening_iff] at hz
      rcases hz with ⟨p, hp, hzp⟩
      rw [mem_closedBall_zero_iff]
      have hp_le : ‖p‖ ≤ max ‖w₀‖ ‖a‖ := by
        rcases hp with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
        calc ‖t₁ • w₀ + t₂ • a‖ ≤ ‖t₁ • w₀‖ + ‖t₂ • a‖ := norm_add_le _ _
          _ = t₁ * ‖w₀‖ + t₂ * ‖a‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
          _ ≤ t₁ * max ‖w₀‖ ‖a‖ + t₂ * max ‖w₀‖ ‖a‖ := by
              gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
          _ = max ‖w₀‖ ‖a‖ := by rw [← add_mul, hsum, one_mul]
      rw [dist_eq_norm] at hzp
      have : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by simpa using norm_add_le (z - p) p
      norm_num at hzp
      linarith
    exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  have hlim := tendsto_measure_iInter_atTop
    (fun n => (isOpen_corridor w₀ a _).measurableSet.nullMeasurableSet) hanti ⟨0, hbdd⟩
  rwa [hinter, volume_segment_eq_zero] at hlim







theorem exists_corridor_poly
    {H : Set ℂ} (hH : IsCompact H) (hfull : IsConnected Hᶜ)
    (harea : 0 < volume H) (μ : ProbabilityMeasure H) {η : ℝ} (hη : 0 < η) :
    ∃ (E : Set ℂ) (P : Polynomial ℂ),
      IsCompact E ∧ E ⊆ H ∧ E.Nonempty ∧
      volume (H \ E) < ENNReal.ofReal η ∧
      (∫ z : ℂ, P.eval z ∂(toComplexMeasure μ) = 1) ∧
      (∀ z ∈ E, ‖P.eval z‖ < 1 / 2) := by
  let μC : Measure ℂ := toComplexMeasure μ
  have hsupp_H : μC Hᶜ = 0 := by
    unfold μC toComplexMeasure
    rw [Measure.map_apply continuous_subtype_val.measurable hH.isClosed.isOpen_compl.measurableSet]
    have : ((↑) : H → ℂ) ⁻¹' Hᶜ = ∅ := by ext ⟨x, hx⟩; simp
    rw [this, measure_empty]
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hHR' : H ⊆ closedBall (0 : ℂ) R' := hHR.trans (closedBall_subset_closedBall (le_max_left R 1))
  have hsupp_R' : μC (closedBall (0 : ℂ) R')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR') hsupp_H

  set w₀ : ℂ := ((R' + 2 : ℝ) : ℂ)
  have hw₀_norm : R' + 1 < ‖w₀‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hw₀_notH : w₀ ∈ Hᶜ := fun hmem => by
    have hle : ‖w₀‖ ≤ R' := by simpa using hHR' hmem
    linarith

  have hC_an : AnalyticOnNhd ℂ (cauchyTransform μC) Hᶜ :=
    analyticOnNhd_cauchyTransform hH μC hsupp_H
  obtain ⟨p, hp⟩ := hC_an w₀ hw₀_notH
  have hp_pos : 0 < p.radius := hp.radius_pos

  have hp_fin : p.radius ≠ ⊤ := by
    intro htop
    let T : ℂ → ℂ := fun w => p.sum (w - w₀)
    have hT_ser : HasFPowerSeriesOnBall T p w₀ ⊤ :=
      ⟨htop.ge, by simp, fun {y} hy => by simpa [T] using p.hasSum (htop ▸ hy)⟩
    have hT_an : AnalyticOnNhd ℂ T Set.univ := fun w _ =>
      hT_ser.analyticAt_of_mem (by simp)
    have hT_diff : Differentiable ℂ T := fun w => (hT_an w trivial).differentiableAt
    have hT_eq : Set.EqOn T (cauchyTransform μC) Hᶜ := by
      have hev : T =ᶠ[𝓝 w₀] cauchyTransform μC := by
        obtain ⟨r, hr⟩ := hp
        filter_upwards [Metric.eball_mem_nhds w₀ hr.r_pos] with w hw
        have hw' : w - w₀ ∈ Metric.eball (0 : ℂ) r := by
          simpa [Metric.mem_eball, edist_eq_enorm_sub] using hw
        have h1 := hr.hasSum hw'
        have h2 := hT_ser.hasSum (y := w - w₀) (by simp)
        have hrew : w₀ + (w - w₀) = w := by ring
        rw [hrew] at h1
        exact (h1.unique (by simpa [T, hrew] using h2)).symm
      exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
        (hT_an.mono (Set.subset_univ _)) hC_an hfull.isPreconnected hw₀_notH
        (hev.filter_mono nhdsWithin_le_nhds).frequently

    have hT_bdd : Bornology.IsBounded (Set.range T) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R' + 1)).exists_bound_of_continuousOn
        hT_diff.continuous.continuousOn
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨max M 1, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_cases hw : ‖w‖ ≤ R' + 1
      · exact (hM w (by simpa using hw)).trans (le_max_left _ _)
      · push Not at hw
        have hwH : w ∈ Hᶜ := fun hmem => by
          have hle : ‖w‖ ≤ R' := by simpa using hHR' hmem
          linarith
        rw [hT_eq hwH]
        have hbd := norm_cauchyTransform_le μC hsupp_R' (by linarith)
        have hprob : (μC Set.univ).toReal = 1 := by simp [μC]
        rw [hprob] at hbd
        have hle1 : 1 / (‖w‖ - R') ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        exact (hbd.trans hle1).trans (le_max_right _ _)
    have hT_const : ∀ z w : ℂ, T z = T w := hT_diff.apply_eq_apply_of_bounded hT_bdd

    have hT_zero : ∀ w : ℂ, T w = 0 := by
      intro w
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      rw [zero_add]
      set W : ℂ := ((R' + ε⁻¹ + 1 : ℝ) : ℂ)
      have hW_norm : ‖W‖ = R' + ε⁻¹ + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hWH : W ∈ Hᶜ := fun hmem => by
        have hle : ‖W‖ ≤ R' := by simpa using hHR' hmem
        have : 0 < ε⁻¹ := inv_pos.mpr hε
        linarith
      rw [hT_const w W, hT_eq hWH]
      have hbd := norm_cauchyTransform_le μC hsupp_R' (by linarith [inv_pos.mpr hε])
      have hprob : (μC Set.univ).toReal = 1 := by simp [μC]
      rw [hprob, hW_norm] at hbd
      have hle : 1 / (R' + ε⁻¹ + 1 - R') ≤ ε := by
        have h1 : ε⁻¹ < R' + ε⁻¹ + 1 - R' := by linarith
        calc 1 / (R' + ε⁻¹ + 1 - R') ≤ 1 / ε⁻¹ := one_div_le_one_div_of_le (inv_pos.mpr hε) h1.le
          _ = ε := by simp
      exact hbd.trans hle

    set W : ℂ := ((2 * R' + 2 : ℝ) : ℂ)
    have hW_norm : ‖W‖ = 2 * R' + 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hWH : W ∈ Hᶜ := fun hmem => by
      have hle : ‖W‖ ≤ R' := by simpa using hHR' hmem
      linarith
    have hCW0 : cauchyTransform μC W = 0 := by rw [← hT_eq hWH, hT_zero W]
    have hLaur := cauchyTransform_laurent hR'_pos.le μC hsupp_R' (w := W) (by linarith)
    rw [hCW0] at hLaur

    have hLaur_shift := (hasSum_nat_add_iff' 1).mpr hLaur
    simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, integral_const,
      probReal_univ, one_smul, mul_one, zero_sub] at hLaur_shift
    have hnorm_eq : ‖-W⁻¹‖ = ‖∑' n : ℕ, W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ := by
      rw [hLaur_shift.tsum_eq]
    rw [norm_neg, norm_inv] at hnorm_eq

    have hmem_R' : ∀ᵐ z ∂μC, z ∈ closedBall (0 : ℂ) R' := by rwa [ae_iff]
    have hterm_bd : ∀ n : ℕ, ‖W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤
        ‖W‖⁻¹ * (R' / ‖W‖) * (R' / ‖W‖) ^ n := by
      intro n
      rw [norm_mul, norm_pow, norm_inv]
      have hint_bd : ‖∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤ R' ^ (n + 1) := by
        calc ‖∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤ ∫ _z : ℂ, R' ^ (n + 1) ∂μC := by
              refine norm_integral_le_of_norm_le (integrable_const _) ?_
              filter_upwards [hmem_R'] with z hz
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hz) _
          _ = R' ^ (n + 1) := by simp
      calc (‖W‖⁻¹) ^ (n + 1 + 1) * ‖∫ z : ℂ, z ^ (n + 1) ∂μC‖
          ≤ (‖W‖⁻¹) ^ (n + 1 + 1) * R' ^ (n + 1) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = ‖W‖⁻¹ * (R' / ‖W‖) * (R' / ‖W‖) ^ n := by
            rw [div_pow, div_eq_mul_inv]; ring
    have hq_lt : R' / ‖W‖ < 1 / 2 := by
      rw [hW_norm, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have htsum_bd : ‖∑' n : ℕ, W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤
        ‖W‖⁻¹ * (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ := by
      calc ‖∑' n : ℕ, W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖
          ≤ ∑' n : ℕ, ‖W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
              ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _))
        _ ≤ ∑' n : ℕ, (‖W‖⁻¹ * (R' / ‖W‖) * (R' / ‖W‖) ^ n) :=
            Summable.tsum_le_tsum hterm_bd
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
                ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _))
              ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _)
        _ = ‖W‖⁻¹ * (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    rw [← hnorm_eq] at htsum_bd
    have hW_inv_pos : 0 < ‖W‖⁻¹ := inv_pos.mpr (by linarith)
    have hcontr : 1 ≤ (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ := by
      have hmul : ‖W‖⁻¹ * 1 ≤ ‖W‖⁻¹ * ((R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹) := by
        simpa [mul_assoc] using htsum_bd
      exact le_of_mul_le_mul_left hmul hW_inv_pos
    have hlt1 : (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨a, ha_sph, ha_sing⟩ := exists_boundary_singularity p w₀ hp_pos hp_fin
  set R₀ := p.radius.toReal
  have hR₀ : 0 < R₀ := ENNReal.toReal_pos hp_pos.ne' hp_fin
  have hmin_pos : 0 < min (ENNReal.ofReal η) (volume H / 2) := by
    refine lt_min (ENNReal.ofReal_pos.mpr hη) ?_
    exact ENNReal.div_pos harea.ne' (by norm_num)
  rcases ((tendsto_order.mp (tendsto_volume_corridor w₀ a)).2 _ hmin_pos).exists with ⟨n, hn⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let V : Set ℂ := corridor w₀ a δ
  let E : Set ℂ := H \ V
  have hE_comp : IsCompact E := hH.diff (isOpen_corridor w₀ a δ)
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE_comp
  have hE_sub : E ⊆ H := Set.sdiff_subset
  have hHE_le : volume (H \ E) < ENNReal.ofReal η := by
    have hsub : H \ E ⊆ V := fun z hz => by
      by_contra hnot; exact hz.2 ⟨hz.1, hnot⟩
    exact lt_of_le_of_lt (measure_mono hsub) (lt_of_lt_of_le hn (min_le_left _ _))
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hHsub : H ⊆ V := fun z hz => by
      by_contra hnot
      have : z ∈ E := ⟨hz, hnot⟩
      rw [hempty] at this; exact this
    have hH_le : volume H ≤ volume V := measure_mono hHsub
    have hV_lt : volume V < volume H / 2 := lt_of_lt_of_le hn (min_le_right _ _)
    have hH_lt_top : volume H < ⊤ := hH.measure_lt_top
    have hhalf_lt : volume H / 2 < volume H := by
      have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
      calc volume H / 2 < volume H / 1 := ENNReal.div_lt_div_left harea.ne' hH_lt_top.ne h2
        _ = volume H := by simp
    exact not_lt_of_ge hH_le (lt_trans hV_lt hhalf_lt)
  have hnot_bdd : ¬ ∀ Q : Polynomial ℂ,
      ‖∫ z : ℂ, Q.eval z ∂μC‖ ≤ 2 * ‖(⟨fun z : E => Q.eval (z : ℂ), Q.continuous.comp continuous_subtype_val⟩ : C(E, ℂ))‖ := by
    intro hbdd
    let restrictE : Polynomial ℂ →ₗ[ℂ] C(E, ℂ) :=
      { toFun := fun Q => ⟨fun z : E => Q.eval (z : ℂ), Q.continuous.comp continuous_subtype_val⟩
        map_add' := fun Q₁ Q₂ => by ext z; simp
        map_smul' := fun c Q => by ext z; simp [Polynomial.smul_eq_C_mul] }
    let S_poly : Submodule ℂ C(E, ℂ) := LinearMap.range restrictE
    have hint_Q : ∀ Q : Polynomial ℂ, Integrable (fun z : ℂ => Q.eval z) μC := fun Q => by
      obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn Q.continuous.continuousOn
      refine Integrable.mono' (integrable_const (max M 0)) Q.continuous.aestronglyMeasurable ?_
      have hmem_H : ∀ᵐ z ∂μC, z ∈ H := by rwa [ae_iff]
      filter_upwards [hmem_H] with z hz
      exact (hM z hz).trans (le_max_left _ _)
    have hwell : ∀ Q₁ Q₂ : Polynomial ℂ, restrictE Q₁ = restrictE Q₂ →
        ∫ z : ℂ, Q₁.eval z ∂μC = ∫ z : ℂ, Q₂.eval z ∂μC := by
      intro Q₁ Q₂ heq
      have h0 : restrictE (Q₁ - Q₂) = 0 := by rw [map_sub, heq, sub_self]
      have hnorm0 : ‖∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC‖ ≤ 0 := by
        have := hbdd (Q₁ - Q₂)
        change ‖∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC‖ ≤ 2 * ‖restrictE (Q₁ - Q₂)‖ at this
        rw [h0, norm_zero, mul_zero] at this
        exact this
      have hdiff0 : ∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC = 0 := norm_le_zero_iff.mp hnorm0
      have hsub : ∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC =
          (∫ z : ℂ, Q₁.eval z ∂μC) - (∫ z : ℂ, Q₂.eval z ∂μC) := by
        simp_rw [Polynomial.eval_sub]
        exact integral_sub (hint_Q Q₁) (hint_Q Q₂)
      exact sub_eq_zero.mp (hsub ▸ hdiff0)
    have hpre : ∀ f : S_poly, ∃ Q : Polynomial ℂ, restrictE Q = f.1 := fun f => f.2
    let Λ_lin : S_poly →ₗ[ℂ] ℂ :=
      { toFun := fun f => ∫ z : ℂ, (hpre f).choose.eval z ∂μC
        map_add' := fun f₁ f₂ => by
          have hchoose : restrictE ((hpre f₁).choose + (hpre f₂).choose) = (f₁ + f₂).1 := by
            rw [map_add, (hpre f₁).choose_spec, (hpre f₂).choose_spec]; rfl
          have heq := hwell (hpre (f₁ + f₂)).choose ((hpre f₁).choose + (hpre f₂).choose)
            ((hpre (f₁ + f₂)).choose_spec.trans hchoose.symm)
          rw [heq]
          simp_rw [Polynomial.eval_add]
          exact integral_add (hint_Q _) (hint_Q _)
        map_smul' := fun c f => by
          have hchoose : restrictE (c • (hpre f).choose) = (c • f).1 := by
            rw [map_smul, (hpre f).choose_spec]; rfl
          have heq := hwell (hpre (c • f)).choose (c • (hpre f).choose)
            ((hpre (c • f)).choose_spec.trans hchoose.symm)
          rw [heq]
          simp_rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
          exact integral_const_mul c _ }
    let Λ : StrongDual ℂ S_poly :=
      Λ_lin.mkContinuous 2 fun f => by
        have h1 := hbdd (hpre f).choose
        change ‖∫ z : ℂ, (hpre f).choose.eval z ∂μC‖ ≤ 2 * ‖restrictE (hpre f).choose‖ at h1
        rw [(hpre f).choose_spec] at h1
        exact h1
    obtain ⟨L, hL_ext, _⟩ := exists_extension_norm_eq S_poly Λ
    obtain ⟨ν₁, ν₂, ν₃, ν₄, _, _, _, _, hL_rep⟩ := riesz_complex_functional L
    let m₁ : Measure ℂ := ν₁.map ((↑) : E → ℂ)
    let m₂ : Measure ℂ := ν₂.map ((↑) : E → ℂ)
    let m₃ : Measure ℂ := ν₃.map ((↑) : E → ℂ)
    let m₄ : Measure ℂ := ν₄.map ((↑) : E → ℂ)
    have hm_fin : ∀ (ν : Measure E) [IsFiniteMeasure ν], IsFiniteMeasure (ν.map ((↑) : E → ℂ)) :=
      fun ν _ => Measure.isFiniteMeasure_map ν ((↑) : E → ℂ)
    have : IsFiniteMeasure m₁ := hm_fin ν₁
    have : IsFiniteMeasure m₂ := hm_fin ν₂
    have : IsFiniteMeasure m₃ := hm_fin ν₃
    have : IsFiniteMeasure m₄ := hm_fin ν₄
    have hm_suppE : ∀ (ν : Measure E), (ν.map ((↑) : E → ℂ)) Eᶜ = 0 := fun ν => by
      rw [Measure.map_apply continuous_subtype_val.measurable hE_comp.isClosed.isOpen_compl.measurableSet]
      have : ((↑) : E → ℂ) ⁻¹' Eᶜ = ∅ := by ext ⟨x, hx⟩; simp
      rw [this, measure_empty]
    have hm_suppR' : ∀ (ν : Measure E), (ν.map ((↑) : E → ℂ)) (closedBall (0 : ℂ) R')ᶜ = 0 := fun ν =>
      measure_mono_null (Set.compl_subset_compl.mpr (hE_sub.trans hHR')) (hm_suppE ν)
    have hmoments : ∀ n : ℕ,
        ∫ z : ℂ, z ^ n ∂μC =
          (∫ z : ℂ, z ^ n ∂m₁) - (∫ z : ℂ, z ^ n ∂m₂) +
            Complex.I * ((∫ z : ℂ, z ^ n ∂m₃) - (∫ z : ℂ, z ^ n ∂m₄)) := by
      intro n
      let Q : Polynomial ℂ := Polynomial.X ^ n
      let fQ : S_poly := ⟨restrictE Q, ⟨Q, rfl⟩⟩
      have h1 : L fQ.1 = Λ fQ := hL_ext fQ
      have h2 : Λ fQ = ∫ z : ℂ, z ^ n ∂μC := by
        change ∫ z : ℂ, (hpre fQ).choose.eval z ∂μC = ∫ z : ℂ, z ^ n ∂μC
        have heq := hwell (hpre fQ).choose Q (hpre fQ).choose_spec
        rw [heq]; simp [Q]
      have h3 := hL_rep fQ.1
      have hmap_int : ∀ (ν : Measure E),
          ∫ x : E, fQ.1 x ∂ν = ∫ z : ℂ, z ^ n ∂(ν.map ((↑) : E → ℂ)) := fun ν => by
        rw [integral_map continuous_subtype_val.aemeasurable
          (by fun_prop : Continuous fun z : ℂ => z ^ n).aestronglyMeasurable]
        simp [fQ, restrictE, Q]
      rw [hmap_int ν₁, hmap_int ν₂, hmap_int ν₃, hmap_int ν₄] at h3
      rw [← h2, ← h1, h3]
    let C_lam : ℂ → ℂ := fun w =>
      (cauchyTransform m₁ w - cauchyTransform m₂ w) +
        Complex.I * (cauchyTransform m₃ w - cauchyTransform m₄ w)
    have hC_lam_an : AnalyticOnNhd ℂ C_lam Eᶜ := by
      have h1 := analyticOnNhd_cauchyTransform hE_comp m₁ (hm_suppE ν₁)
      have h2 := analyticOnNhd_cauchyTransform hE_comp m₂ (hm_suppE ν₂)
      have h3 := analyticOnNhd_cauchyTransform hE_comp m₃ (hm_suppE ν₃)
      have h4 := analyticOnNhd_cauchyTransform hE_comp m₄ (hm_suppE ν₄)
      exact (h1.sub h2).add (analyticOnNhd_const.mul (h3.sub h4))
    have hC_lam_eq_out : ∀ w : ℂ, R' < ‖w‖ → C_lam w = cauchyTransform μC w := by
      intro w hw
      have hsμ := cauchyTransform_laurent hR'_pos.le μC hsupp_R' hw
      have hs1 := cauchyTransform_laurent hR'_pos.le m₁ (hm_suppR' ν₁) hw
      have hs2 := cauchyTransform_laurent hR'_pos.le m₂ (hm_suppR' ν₂) hw
      have hs3 := cauchyTransform_laurent hR'_pos.le m₃ (hm_suppR' ν₃) hw
      have hs4 := cauchyTransform_laurent hR'_pos.le m₄ (hm_suppR' ν₄) hw
      have hs_lam := (hs1.sub hs2).add ((hs3.sub hs4).mul_left Complex.I)
      have hterm_eq : ∀ n : ℕ,
          (w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₁ - w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₂) +
            Complex.I * (w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₃ - w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₄) =
          w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂μC := by
        intro n; rw [hmoments n]; ring
      have hs_lam' : HasSum (fun n : ℕ => w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂μC) (C_lam w) := by
        simpa only [hterm_eq] using hs_lam
      exact hs_lam'.unique hsμ
    have hVE : V ⊆ Eᶜ := fun z hz hE => hE.2 hz
    have hC_lam_an_V : AnalyticOnNhd ℂ C_lam V := hC_lam_an.mono hVE
    have hT_ser : HasFPowerSeriesOnBall (fun w => p.sum (w - w₀)) p w₀ p.radius :=
      ⟨le_rfl, hp_pos, fun {y} hy => by simpa using p.hasSum hy⟩
    have hT_an : AnalyticOnNhd ℂ (fun w => p.sum (w - w₀)) (ball w₀ R₀) := fun w hw => by
      have hw_eb : w ∈ Metric.eball w₀ p.radius := by
        rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_toReal hp_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mpr (by simpa [Metric.mem_ball] using hw)
      exact hT_ser.analyticAt_of_mem hw_eb
    have hw₀_V : w₀ ∈ V := Metric.self_subset_thickening hδ_pos _ (left_mem_segment ℝ w₀ a)
    have ha_V : a ∈ V := Metric.self_subset_thickening hδ_pos _ (right_mem_segment ℝ w₀ a)
    have hconv_inter : Convex ℝ (V ∩ ball w₀ R₀) :=
      (convex_corridor w₀ a δ).inter (convex_ball w₀ R₀)
    have hev_w₀ : C_lam =ᶠ[𝓝 w₀] (fun w => p.sum (w - w₀)) := by
      obtain ⟨r, hr⟩ := hp
      have hout : {w : ℂ | R' < ‖w‖} ∈ 𝓝 w₀ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show R' < ‖w₀‖ by linarith)
      filter_upwards [hout, Metric.eball_mem_nhds w₀ hr.r_pos] with w hw_out hw_eb
      rw [hC_lam_eq_out w hw_out]
      have hw' : w - w₀ ∈ Metric.eball (0 : ℂ) r := by
        simpa [Metric.mem_eball, edist_eq_enorm_sub] using hw_eb
      have h1 := hr.hasSum hw'
      have h2 := hT_ser.hasSum (Metric.eball_subset_eball hr.r_le hw')
      have hrew : w₀ + (w - w₀) = w := by ring
      rw [hrew] at h1
      exact h1.unique (by simpa [hrew] using h2)
    have hEq_inter : Set.EqOn C_lam (fun w => p.sum (w - w₀)) (V ∩ ball w₀ R₀) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
        (hC_lam_an_V.mono Set.inter_subset_left) (hT_an.mono Set.inter_subset_right)
        hconv_inter.isPreconnected ⟨hw₀_V, mem_ball_self hR₀⟩
        (hev_w₀.filter_mono nhdsWithin_le_nhds).frequently
    rcases Metric.isOpen_iff.mp (isOpen_corridor w₀ a δ) a ha_V with ⟨ε, hε, hball_V⟩
    exact ha_sing ⟨ε, hε, C_lam, hC_lam_an_V.mono hball_V,
      hEq_inter.mono (Set.inter_subset_inter_left _ hball_V)⟩
  push Not at hnot_bdd
  rcases hnot_bdd with ⟨Q, hQ⟩
  set c := ∫ z : ℂ, Q.eval z ∂μC
  have hc_pos : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hQ
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  let P : Polynomial ℂ := Polynomial.C c⁻¹ * Q
  refine ⟨E, P, hE_comp, hE_sub, hE_ne, hHE_le, ?_, ?_⟩
  · simp_rw [P, Polynomial.eval_mul, Polynomial.eval_C]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hc_ne
  · intro z hz
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv]
    have hz_le : ‖Q.eval z‖ ≤ ‖(⟨fun x : E => Q.eval (x : ℂ), Q.continuous.comp continuous_subtype_val⟩ : C(E, ℂ))‖ :=
      ContinuousMap.norm_coe_le_norm
        (⟨fun x : E => Q.eval (x : ℂ), Q.continuous.comp continuous_subtype_val⟩ : C(E, ℂ)) ⟨z, hz⟩
    rw [inv_mul_lt_iff₀ hc_pos]
    linarith

end Jsp0863


















open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863



lemma ereal_coe_ennreal_eq_toReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (x : EReal) = (x.toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hx]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

lemma ereal_coe_ennreal_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr]

lemma ereal_coe_ennreal_sub_le_sub_right {a b : ℝ≥0∞} {c : ℝ} (h : a ≤ b) :
    (a : EReal) - (c : EReal) ≤ (b : EReal) - (c : EReal) := by
  by_cases hb : b = ⊤
  · rw [hb, EReal.coe_ennreal_top, EReal.top_sub_coe]; exact le_top
  · have ha : a ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hb))
    rw [ereal_coe_ennreal_eq_toReal ha, ereal_coe_ennreal_eq_toReal hb,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact sub_le_sub_right (ENNReal.toReal_mono hb h) c

lemma measure_smul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (c • μ).prod ν = c • (μ.prod ν) := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simp [ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top μ Set.univ)]⟩
  refine Measure.prod_eq fun s t hs ht => ?_
  simp [Measure.prod_prod, mul_assoc]

lemma measure_prod_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.prod (c • ν) = c • (μ.prod ν) := by
  have : IsFiniteMeasure (c • ν) :=
    ⟨by simp [ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top ν Set.univ)]⟩
  refine Measure.prod_eq fun s t hs ht => ?_
  simp [Measure.prod_prod, mul_left_comm]





lemma continuous_integral_prod_of_continuous {K : Set ℂ} (hK : IsCompact K) (g : C(K × K, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure K =>
      ∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Tset : Set C(K × K, ℝ) :=
    {h | ∃ (n : ℕ) (a b : Fin n → C(K, ℝ)), ∀ p : K × K, h p = ∑ i : Fin n, a i p.1 * b i p.2}
  let T : Subalgebra ℝ C(K × K, ℝ) :=
    { add_mem' := by
        rintro f₁ f₂ ⟨n₁, a₁, b₁, hf₁⟩ ⟨n₂, a₂, b₂, hf₂⟩
        refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun p => ?_⟩
        rw [ContinuousMap.add_apply, hf₁ p, hf₂ p, Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [Fin.append]
      carrier := Tset
      mul_mem' := by
        rintro f₁ f₂ ⟨n₁, a₁, b₁, hf₁⟩ ⟨n₂, a₂, b₂, hf₂⟩
        let e : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
        refine ⟨n₁ * n₂, fun k => a₁ (e k).1 * a₂ (e k).2, fun k => b₁ (e k).1 * b₂ (e k).2, ?_⟩
        intro p
        rw [ContinuousMap.mul_apply, hf₁ p, hf₂ p, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv e
          (fun k => (a₁ (e k).1 * a₂ (e k).2) p.1 * (b₁ (e k).1 * b₂ (e k).2) p.2)
          (fun q : Fin n₁ × Fin n₂ => a₁ q.1 p.1 * b₁ q.1 p.2 * (a₂ q.2 p.1 * b₂ q.2 p.2))
          (fun k => by simp only [ContinuousMap.mul_apply]; ring)).symm
      one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun p => by simp⟩
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun p => by simp⟩
      algebraMap_mem' := fun c => ⟨1, fun _ => ContinuousMap.const K c, fun _ => 1, fun p => by simp⟩ }
  have hsep : T.SeparatesPoints := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ ≠ x₂
    · let f : C(K, ℝ) := ⟨fun x => dist x x₁, continuous_id.dist continuous_const⟩
      let h : C(K × K, ℝ) := ⟨fun p => f p.1, f.continuous.comp continuous_fst⟩
      have hh : h ∈ T := ⟨1, fun _ => f, fun _ => 1, fun p => by simp [h]⟩
      refine ⟨h, ⟨h, hh, rfl⟩, ?_⟩
      intro heq
      have h0 : dist x₂ x₁ = 0 := by simpa [h, f] using heq.symm
      exact hx (dist_eq_zero.mp h0).symm
    · push Not at hx
      have hy : y₁ ≠ y₂ := fun h => hne (Prod.ext hx h)
      let f : C(K, ℝ) := ⟨fun y => dist y y₁, continuous_id.dist continuous_const⟩
      let h : C(K × K, ℝ) := ⟨fun p => f p.2, f.continuous.comp continuous_snd⟩
      have hh : h ∈ T := ⟨1, fun _ => 1, fun _ => f, fun p => by simp [h]⟩
      refine ⟨h, ⟨h, hh, rfl⟩, ?_⟩
      intro heq
      have h0 : dist y₂ y₁ = 0 := by simpa [h, f] using heq.symm
      exact hy (dist_eq_zero.mp h0).symm
  have hdense : T.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints T hsep
  have hcont_T : ∀ h ∈ T, Continuous (fun μ : ProbabilityMeasure K =>
      ∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) := by
    rintro h ⟨n, a, b, hh⟩
    have hrew : (fun μ : ProbabilityMeasure K => ∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) =
        fun μ : ProbabilityMeasure K => ∑ i : Fin n, (∫ x : K, a i x ∂μ) * (∫ y : K, b i y ∂μ) := by
      ext μ
      have hint_term : ∀ i : Fin n, Integrable (fun p : K × K => a i p.1 * b i p.2)
          (μ.toMeasure.prod μ.toMeasure) := fun i =>
        Integrable.of_bound (by fun_prop : Continuous fun p : K × K => a i p.1 * b i p.2).aestronglyMeasurable
          (‖a i‖ * ‖b i‖) (Filter.Eventually.of_forall fun p => by
            rw [norm_mul]
            exact mul_le_mul ((a i).norm_coe_le_norm p.1) ((b i).norm_coe_le_norm p.2)
              (norm_nonneg _) (norm_nonneg _))
      calc ∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)
          = ∫ p : K × K, ∑ i : Fin n, a i p.1 * b i p.2 ∂(μ.toMeasure.prod μ.toMeasure) := by
              congr 1; ext p; exact hh p
        _ = ∑ i : Fin n, ∫ p : K × K, a i p.1 * b i p.2 ∂(μ.toMeasure.prod μ.toMeasure) :=
              integral_finsetSum _ fun i _ => hint_term i
        _ = ∑ i : Fin n, (∫ x : K, a i x ∂μ) * (∫ y : K, b i y ∂μ) := by
              congr 1; ext i; exact integral_prod_mul (a i) (b i)
    rw [hrew]
    refine continuous_finsetSum _ fun i _ => ?_
    have hcont_c : ∀ f : C(K, ℝ), Continuous (fun μ : ProbabilityMeasure K => ∫ x : K, f x ∂μ) := by
      intro f
      rw [continuous_iff_continuousAt]
      intro μ₀
      let fb : BoundedContinuousFunction K ℝ := BoundedContinuousFunction.mkOfCompact f
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) fb
    exact (hcont_c (a i)).mul (hcont_c (b i))
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hg_cl : g ∈ closure (T : Set C(K × K, ℝ)) := by
    have : g ∈ T.topologicalClosure := by rw [hdense]; trivial
    exact this
  rcases Metric.mem_closure_iff.mp hg_cl (ε / 3) (by positivity) with ⟨h, hhT, hgh⟩
  rw [dist_eq_norm] at hgh
  have hh_cont := Metric.continuousAt_iff'.mp ((hcont_T h hhT).continuousAt (x := μ₀)) (ε / 3) (by positivity)
  filter_upwards [hh_cont] with μ hμ
  have hlip : ∀ ν : ProbabilityMeasure K,
      |(∫ p : K × K, g p ∂(ν.toMeasure.prod ν.toMeasure)) -
        (∫ p : K × K, h p ∂(ν.toMeasure.prod ν.toMeasure))| ≤ ‖g - h‖ := by
    intro ν
    have hint_f : ∀ f : C(K × K, ℝ), Integrable f (ν.toMeasure.prod ν.toMeasure) := fun f =>
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun p => f.norm_coe_le_norm p)
    rw [← integral_sub (hint_f g) (hint_f h), ← Real.norm_eq_abs]
    calc ‖∫ p : K × K, (g p - h p) ∂(ν.toMeasure.prod ν.toMeasure)‖
        ≤ ∫ _p : K × K, ‖g - h‖ ∂(ν.toMeasure.prod ν.toMeasure) :=
          norm_integral_le_of_norm_le (integrable_const _)
            (Filter.Eventually.of_forall fun p => (g - h).norm_coe_le_norm p)
      _ = ‖g - h‖ := by simp
  have h1 := hlip μ
  have h2 := hlip μ₀
  rw [Real.dist_eq] at hμ ⊢
  have heq : (∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) =
    ((∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure))) +
    (((∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure))) +
    ((∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)))) := by ring
  rw [heq]
  have ha := abs_add_le
    ((∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)))
    (((∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure))) +
    ((∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure))))
  have hb := abs_add_le
    ((∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)))
    ((∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)))
  have hrev : |(∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure))| =
    |(∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure))| := abs_sub_comm _ _
  linarith


lemma toComplexMeasure_compl_eq_zero {K : Set ℂ} (hK : IsClosed K) (μ : ProbabilityMeasure K) :
    toComplexMeasure μ Kᶜ = 0 := by
  unfold toComplexMeasure
  rw [Measure.map_apply continuous_subtype_val.measurable hK.isOpen_compl.measurableSet]
  have : ((↑) : K → ℂ) ⁻¹' Kᶜ = ∅ := by ext ⟨x, hx⟩; simp
  rw [this, measure_empty]


lemma toComplexMeasure_injective {K : Set ℂ} (hK : IsClosed K) :
    Function.Injective (toComplexMeasure (K := K)) := by
  intro μ₁ μ₂ hEq
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
    hK.isClosedEmbedding_subtypeVal.measurableEmbedding
  refine Measure.ext fun s hs => ?_
  have hs' : MeasurableSet (((↑) : K → ℂ) '' s) := hinj.measurableSet_image.mpr hs
  have h1 := congr_arg (fun m : Measure ℂ => m (((↑) : K → ℂ) '' s)) hEq
  simp only [toComplexMeasure, Measure.map_apply continuous_subtype_val.measurable hs',
    Set.preimage_image_eq _ Subtype.val_injective] at h1
  exact h1


lemma toComplexMeasure_prod_eq_map {K : Set ℂ} (μ ν : ProbabilityMeasure K) :
    (toComplexMeasure μ).prod (toComplexMeasure ν) =
      (μ.toMeasure.prod ν.toMeasure).map (Prod.map ((↑) : K → ℂ) ((↑) : K → ℂ)) := by
  unfold toComplexMeasure
  exact Measure.map_prod_map μ.toMeasure ν.toMeasure
    continuous_subtype_val.measurable continuous_subtype_val.measurable



lemma mutualLogEnergy_eq_lintegral_logKernelENN
    (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    mutualLogEnergy ν₁ ν₂ =
      ((∫⁻ p : ℂ × ℂ, logKernelENN (2 * max R 1) p.1 p.2 ∂(ν₁.prod ν₂) : ℝ≥0∞) : EReal) -
        (Real.log (2 * max R 1) : EReal) := by
  set D := 2 * max R 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hsupp₁ hsupp₂
  have hpt : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂),
      logInvPosENN p.1 p.2 + ENNReal.ofReal (Real.log D) =
        logKernelENN D p.1 p.2 + logPosENN p.1 p.2 := by
    filter_upwards [hae] with p hp
    by_cases hEq : p.1 = p.2
    · simp [logInvPosENN, logKernelENN, hEq]
    · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      have hlog_le : Real.log ‖p.1 - p.2‖ ≤ Real.log D := Real.log_le_log hpos hp
      simp only [logInvPosENN, logKernelENN, logPosENN, hEq, ↓reduceIte]
      rw [← ENNReal.ofReal_add (le_max_left _ _) hlogD_nn,
        ← ENNReal.ofReal_add (by linarith) (le_max_left _ _)]
      congr 1
      by_cases h1 : 0 ≤ Real.log ‖p.1 - p.2‖
      · rw [max_eq_left (by linarith), max_eq_right h1]; ring
      · push Not at h1
        rw [max_eq_right (by linarith), max_eq_left h1.le]; ring
  have hsum : (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)) + ENNReal.ofReal (Real.log D) =
      (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
        (∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)) := by
    calc (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)) + ENNReal.ofReal (Real.log D)
        = (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)) +
            ∫⁻ _p : ℂ × ℂ, ENNReal.ofReal (Real.log D) ∂(ν₁.prod ν₂) := by simp
      _ = ∫⁻ p : ℂ × ℂ, (logInvPosENN p.1 p.2 + ENNReal.ofReal (Real.log D)) ∂(ν₁.prod ν₂) :=
            (lintegral_add_left measurable_logInvPosENN _).symm
      _ = ∫⁻ p : ℂ × ℂ, (logKernelENN D p.1 p.2 + logPosENN p.1 p.2) ∂(ν₁.prod ν₂) :=
            lintegral_congr_ae hpt
      _ = (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
            (∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)) :=
            lintegral_add_left (measurable_logKernelENN D) _
  have hpos_lt : ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := Real.log D)))
    calc ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)
        ≤ ∫⁻ _p : ℂ × ℂ, ENNReal.ofReal (Real.log D) ∂(ν₁.prod ν₂) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with p hp
          unfold logPosENN
          refine ENNReal.ofReal_le_ofReal (max_le hlogD_nn ?_)
          by_cases h0 : ‖p.1 - p.2‖ = 0
          · rw [h0, Real.log_zero]; exact hlogD_nn
          · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hp
      _ = ENNReal.ofReal (Real.log D) := by simp
  have hD_lt : ENNReal.ofReal (Real.log D) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold mutualLogEnergy
  set A := ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)
  set B := ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)
  set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)
  set C := ENNReal.ofReal (Real.log D)
  by_cases hA : A = ⊤
  · have hK : Kval = ⊤ := by
      by_contra hK_ne
      have h1 : A + C = ⊤ := by rw [hA, top_add]
      rw [hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hK_ne, hpos_lt⟩ h1
    rw [hA, hK, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_lt,
      EReal.top_sub_coe, EReal.top_sub_coe]
  · have hK : Kval ≠ ⊤ := by
      intro hKt
      have h1 : Kval + B = ⊤ := by rw [hKt, top_add]
      rw [← hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hA, hD_lt⟩ h1
    have hreal : A.toReal + Real.log D = Kval.toReal + B.toReal := by
      have := congr_arg ENNReal.toReal hsum
      rw [ENNReal.toReal_add hA hD_lt, ENNReal.toReal_add hK hpos_lt,
        ENNReal.toReal_ofReal hlogD_nn] at this
      exact this
    rw [ereal_coe_ennreal_eq_toReal hA, ereal_coe_ennreal_eq_toReal hpos_lt,
      ereal_coe_ennreal_eq_toReal hK, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; linarith



lemma lintegral_logKernelENN_eq_iSup_trunc {K : Set ℂ} (hK : IsCompact K)
    {R : ℝ} (hKR : K ⊆ closedBall (0 : ℂ) R) (μ : ProbabilityMeasure K) :
    ∫⁻ p : ℂ × ℂ, logKernelENN (2 * max R 1) p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ)) =
      ⨆ n : ℕ, ENNReal.ofReal (∫ p : K × K, logKernelTrunc (2 * max R 1) (n : ℝ) p.1.1 p.2.1
        ∂(μ.toMeasure.prod μ.toMeasure)) := by
  set D := 2 * max R 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hnorm_le : ∀ p : K × K, ‖(p.1 : ℂ) - (p.2 : ℂ)‖ ≤ D := fun p => by
    have h1 : ‖(p.1 : ℂ)‖ ≤ R := by simpa using hKR p.1.2
    have h2 : ‖(p.2 : ℂ)‖ ≤ R := by simpa using hKR p.2.2
    calc ‖(p.1 : ℂ) - (p.2 : ℂ)‖ ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add h1 h2
      _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
  have htrunc_nn : ∀ (n : ℕ) (p : K × K), 0 ≤ logKernelTrunc D (n : ℝ) p.1.1 p.2.1 := by
    intro n p
    unfold logKernelTrunc
    split_ifs with heq
    · exact Nat.cast_nonneg n
    · refine le_min ?_ (Nat.cast_nonneg n)
      have hpos : 0 < ‖(p.1 : ℂ) - (p.2 : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      exact sub_nonneg.mpr (Real.log_le_log hpos (hnorm_le p))
  have hmono : Monotone fun (n : ℕ) (p : K × K) =>
      ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1) := by
    intro m n hmn p
    refine ENNReal.ofReal_le_ofReal ?_
    unfold logKernelTrunc
    split_ifs
    · exact Nat.cast_le.mpr hmn
    · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hsup_pt : ∀ p : K × K,
      (⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1)) =
        logKernelENN D p.1.1 p.2.1 := by
    intro p
    unfold logKernelENN logKernelTrunc
    split_ifs with heq
    · simp_rw [ENNReal.ofReal_natCast]
      exact ENNReal.iSup_natCast
    · refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      refine le_iSup_of_le ⌈Real.log D - Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖⌉₊ ?_
      exact ENNReal.ofReal_le_ofReal (le_min le_rfl (Nat.le_ceil _))
  have hmeas_n : ∀ n : ℕ, Measurable (fun p : K × K =>
      ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1)) := fun n =>
    ENNReal.measurable_ofReal.comp ((continuous_logKernelTrunc D n hD_pos).comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).measurable
  rw [toComplexMeasure_prod_eq_map,
    lintegral_map (measurable_logKernelENN D) (continuous_subtype_val.prodMap continuous_subtype_val).measurable]
  calc ∫⁻ p : K × K, logKernelENN D p.1.1 p.2.1 ∂(μ.toMeasure.prod μ.toMeasure)
      = ∫⁻ p : K × K, (⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1))
          ∂(μ.toMeasure.prod μ.toMeasure) := by
            congr 1; ext p; exact (hsup_pt p).symm
    _ = ⨆ n : ℕ, ∫⁻ p : K × K, ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1)
          ∂(μ.toMeasure.prod μ.toMeasure) := lintegral_iSup hmeas_n hmono
    _ = ⨆ n : ℕ, ENNReal.ofReal (∫ p : K × K, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂(μ.toMeasure.prod μ.toMeasure)) := by
            congr 1; ext n
            have hcont_n : Continuous (fun p : K × K => logKernelTrunc D (n : ℝ) p.1.1 p.2.1) :=
              (continuous_logKernelTrunc D n hD_pos).comp
                (continuous_subtype_val.prodMap continuous_subtype_val)
            let gn : C(K × K, ℝ) := ⟨_, hcont_n⟩
            have hint_n : Integrable (fun p : K × K => logKernelTrunc D (n : ℝ) p.1.1 p.2.1)
                (μ.toMeasure.prod μ.toMeasure) :=
              Integrable.of_bound hcont_n.aestronglyMeasurable ‖gn‖
                (Filter.Eventually.of_forall fun p => gn.norm_coe_le_norm p)
            exact (ofReal_integral_eq_lintegral_ofReal hint_n
              (Filter.Eventually.of_forall (htrunc_nn n))).symm


lemma logEnergy_ge_neg_log {R : ℝ} (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) :
    (-Real.log (2 * max R 1) : EReal) ≤ logEnergy ν := by
  rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN ν ν hsupp hsupp]
  have hsub := ereal_coe_ennreal_sub_le_sub_right (c := Real.log (2 * max R 1))
    (a := 0) (b := ∫⁻ p : ℂ × ℂ, logKernelENN (2 * max R 1) p.1 p.2 ∂(ν.prod ν)) bot_le
  simpa using hsub

lemma robinConst_ne_bot {K : Set ℂ} (hK : Bornology.IsBounded K) (hclosed : IsClosed K) :
    robinConst K ≠ ⊥ := by
  rcases hK.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hle : (-Real.log (2 * max R 1) : EReal) ≤ robinConst K := by
    refine le_iInf fun μ => ?_
    have hsupp : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hclosed μ)
    exact logEnergy_ge_neg_log (toComplexMeasure μ) hsupp
  intro hbot
  rw [hbot] at hle
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)


theorem exists_logEnergy_minimizer {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure K, logEnergy (toComplexMeasure μ) = robinConst K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  let F : ProbabilityMeasure K → ℝ≥0∞ := fun μ =>
    ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ))
  have hF_lsc : ∀ c : ℝ≥0∞, IsClosed {μ : ProbabilityMeasure K | F μ ≤ c} := by
    intro c
    have heq : {μ : ProbabilityMeasure K | F μ ≤ c} =
        ⋂ n : ℕ, {μ : ProbabilityMeasure K |
          ENNReal.ofReal (∫ p : K × K, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
            ∂(μ.toMeasure.prod μ.toMeasure)) ≤ c} := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      dsimp [F]
      rw [lintegral_logKernelENN_eq_iSup_trunc hK hKR μ, iSup_le_iff]
    rw [heq]
    refine isClosed_iInter fun n => ?_
    let gn : C(K × K, ℝ) :=
      ⟨fun p => logKernelTrunc D (n : ℝ) p.1.1 p.2.1,
        (continuous_logKernelTrunc D n hD_pos).comp
          (continuous_subtype_val.prodMap continuous_subtype_val)⟩
    have hcont : Continuous (fun μ : ProbabilityMeasure K =>
        ENNReal.ofReal (∫ p : K × K, gn p ∂(μ.toMeasure.prod μ.toMeasure))) :=
      ENNReal.continuous_ofReal.comp (continuous_integral_prod_of_continuous hK gn)
    exact isClosed_le hcont continuous_const
  set m : ℝ≥0∞ := ⨅ μ : ProbabilityMeasure K, F μ
  have hex_F : ∃ μ : ProbabilityMeasure K, F μ = m := by
    by_cases hm : m = ⊤
    · obtain ⟨μ₀⟩ := ‹Nonempty K›
      let δ : ProbabilityMeasure K := ⟨Measure.dirac μ₀, Measure.dirac.isProbabilityMeasure⟩
      refine ⟨δ, le_antisymm (hm.symm ▸ le_top) (iInf_le F δ)⟩
    · have hseq : ∀ k : ℕ, ∃ μ : ProbabilityMeasure K, F μ < m + ((k : ℝ≥0∞) + 1)⁻¹ := by
        intro k
        have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
        have hlt : m < m + ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hm hpos.ne'
        simpa [m, iInf_lt_iff] using hlt
      choose μs hμs using hseq
      obtain ⟨μ, -, hcl⟩ := (isCompact_univ (X := ProbabilityMeasure K)).exists_clusterPt
        (f := Filter.map μs atTop) (by simp)
      refine ⟨μ, le_antisymm ?_ (iInf_le F μ)⟩
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (ε : ℝ)⁻¹
      have hN_inv : (((N : ℝ≥0∞) + 1)⁻¹) ≤ (ε : ℝ≥0∞) := by
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        have h1 : (ε : ℝ)⁻¹ < (N : ℝ) + 1 := by linarith
        have h2 : ((N : ℝ) + 1)⁻¹ ≤ (ε : ℝ) := by
          rw [inv_le_comm₀ (by positivity) hε_pos]; exact h1.le
        have h3 : ENNReal.ofReal ((N : ℝ) + 1)⁻¹ ≤ ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_le_ofReal h2
        rw [ENNReal.ofReal_coe_nnreal] at h3
        have h4 : (((N : ℝ≥0∞) + 1)⁻¹) = ENNReal.ofReal ((N : ℝ) + 1)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rwa [h4]
      have hmem : ∀ n ≥ N, μs n ∈ {ν : ProbabilityMeasure K | F ν ≤ m + (ε : ℝ≥0∞)} := by
        intro n hn
        have hn_le : ((n : ℝ≥0∞) + 1)⁻¹ ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by gcongr
        have hadd : m + ((n : ℝ≥0∞) + 1)⁻¹ ≤ m + (ε : ℝ≥0∞) := by
          gcongr; exact hn_le.trans hN_inv
        exact (hμs n).le.trans hadd
      have hcl_mem : μ ∈ closure {ν : ProbabilityMeasure K | F ν ≤ m + (ε : ℝ≥0∞)} := by
        rw [mem_closure_iff_clusterPt]
        exact hcl.mono (Filter.le_principal_iff.mpr
          (Filter.eventually_map.mpr (Filter.eventually_ge_atTop N |>.mono hmem)))
      rwa [(hF_lsc (m + (ε : ℝ≥0∞))).closure_eq] at hcl_mem
  rcases hex_F with ⟨μ, hμ⟩
  refine ⟨μ, le_antisymm ?_ (iInf_le _ μ)⟩
  refine le_iInf fun ν => ?_
  have hsupp : ∀ ρ : ProbabilityMeasure K, toComplexMeasure ρ (closedBall (0 : ℂ) R)ᶜ = 0 := fun ρ =>
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed ρ)
  rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ (hsupp μ) (hsupp μ),
    ← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ (hsupp ν) (hsupp ν)]
  exact ereal_coe_ennreal_sub_le_sub_right (hμ.le.trans (iInf_le F ν))


noncomputable def convexCombProb {K : Set ℂ} (μ₁ μ₂ : ProbabilityMeasure K) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProbabilityMeasure K :=
  ⟨ENNReal.ofReal (1 - t) • μ₁.toMeasure + ENNReal.ofReal t • μ₂.toMeasure, by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    norm_num⟩

lemma toComplexMeasure_convexCombProb {K : Set ℂ} (μ₁ μ₂ : ProbabilityMeasure K) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    toComplexMeasure (convexCombProb μ₁ μ₂ ht0 ht1) =
      ENNReal.ofReal (1 - t) • toComplexMeasure μ₁ + ENNReal.ofReal t • toComplexMeasure μ₂ := by
  change Measure.map ((↑) : K → ℂ)
      (ENNReal.ofReal (1 - t) • μ₁.toMeasure + ENNReal.ofReal t • μ₂.toMeasure) = _
  rw [Measure.map_add _ _ continuous_subtype_val.measurable, Measure.map_smul, Measure.map_smul]
  rfl
  all_goals exact continuous_subtype_val.measurable.aemeasurable



lemma logEnergy_convexComb
    (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin₁ : logEnergy ν₁ ≠ ⊤) (hfin₂ : logEnergy ν₂ ≠ ⊤)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    logEnergy (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂) ≠ ⊤ ∧
      (logEnergy (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂)).toReal =
        (1 - t) ^ 2 * (logEnergy ν₁).toReal +
        2 * t * (1 - t) * (mutualLogEnergy ν₁ ν₂).toReal +
        t ^ 2 * (logEnergy ν₂).toReal := by
  set ρ : Measure ℂ := ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂
  have : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    norm_num
  have hsupp_ρ : ρ (closedBall (0 : ℂ) R)ᶜ = 0 := by
    simp [ρ, hsupp₁, hsupp₂]
  set D := 2 * max R 1
  have hmut_nt : mutualLogEnergy ν₁ ν₂ ≠ ⊤ :=
    (mutualLogEnergy_ne_top_and_le ν₁ ν₂ hsupp₁ hsupp₂ hfin₁ hfin₂).1
  have hK_eq : ∀ (σ₁ σ₂ : Measure ℂ) [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂],
      σ₁ (closedBall (0 : ℂ) R)ᶜ = 0 → σ₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
      mutualLogEnergy σ₁ σ₂ ≠ ⊤ →
      (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(σ₁.prod σ₂) ≠ ⊤) ∧
        (mutualLogEnergy σ₁ σ₂).toReal =
          (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(σ₁.prod σ₂)).toReal - Real.log D := by
    intro σ₁ σ₂ _ _ hs₁ hs₂ hnt
    have heq := mutualLogEnergy_eq_lintegral_logKernelENN σ₁ σ₂ hs₁ hs₂
    set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(σ₁.prod σ₂)
    have hK_nt : Kval ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at heq
      exact hnt heq
    refine ⟨hK_nt, ?_⟩
    rw [heq, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.toReal_coe]
  have ⟨hK11_nt, hK11_r⟩ := hK_eq ν₁ ν₁ hsupp₁ hsupp₁ hfin₁
  have ⟨hK22_nt, hK22_r⟩ := hK_eq ν₂ ν₂ hsupp₂ hsupp₂ hfin₂
  have ⟨hK12_nt, hK12_r⟩ := hK_eq ν₁ ν₂ hsupp₁ hsupp₂ hmut_nt
  have hsymm : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₂.prod ν₁) =
      ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂) := by
    rw [lintegral_prod _ (measurable_logKernelENN D).aemeasurable,
      lintegral_prod _ (measurable_logKernelENN D).aemeasurable]
    have hcomm : ∀ x y : ℂ, logKernelENN D y x = logKernelENN D x y := fun x y => by
      unfold logKernelENN
      by_cases h : y = x
      · simp [h]
      · simp [h, Ne.symm h, norm_sub_rev]
    calc ∫⁻ x, ∫⁻ y, logKernelENN D x y ∂ν₁ ∂ν₂
        = ∫⁻ y, ∫⁻ x, logKernelENN D x y ∂ν₂ ∂ν₁ :=
            lintegral_lintegral_swap (measurable_logKernelENN D).aemeasurable
      _ = ∫⁻ y, ∫⁻ x, logKernelENN D y x ∂ν₂ ∂ν₁ := by
            congr 1; ext y; congr 1; ext x; exact hcomm y x
  set a := ENNReal.ofReal (1 - t)
  set b := ENNReal.ofReal t
  have ha_nt : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb_nt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprod_expand : ρ.prod ρ =
      (a * a) • (ν₁.prod ν₁) + (a * b) • (ν₁.prod ν₂) +
      (b * a) • (ν₂.prod ν₁) + (b * b) • (ν₂.prod ν₂) := by
    have : IsFiniteMeasure (a • ν₁) := ⟨by simp [a]⟩
    have : IsFiniteMeasure (b • ν₂) := ⟨by simp [b]⟩
    dsimp [ρ]
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
      measure_smul_prod a ha_nt, measure_prod_smul a ha_nt, measure_smul_prod a ha_nt, measure_prod_smul b hb_nt,
      measure_smul_prod b hb_nt, measure_prod_smul a ha_nt, measure_smul_prod b hb_nt, measure_prod_smul b hb_nt,
      smul_smul, smul_smul, smul_smul, smul_smul]
    abel
  have hKρ : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ρ.prod ρ) =
      (a * a) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₁)) +
      (a * b) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
      (b * a) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
      (b * b) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₂.prod ν₂)) := by
    rw [hprod_expand, lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
      hsymm]
    simp [smul_eq_mul]
  have hKρ_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ρ.prod ρ) ≠ ⊤ := by
    rw [hKρ]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt ha_nt) hK12_nt
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt hb_nt) hK22_nt
  have hρ_nt : logEnergy ρ ≠ ⊤ := by
    rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN ρ ρ hsupp_ρ hsupp_ρ,
      ereal_coe_ennreal_eq_toReal hKρ_nt, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  refine ⟨hρ_nt, ?_⟩
  have ⟨_, hKρ_r⟩ := hK_eq ρ ρ hsupp_ρ hsupp_ρ hρ_nt
  rw [mutualLogEnergy_self] at hKρ_r hK11_r hK22_r
  have hKρ_toReal : (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ρ.prod ρ)).toReal =
      (1 - t) ^ 2 * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₁)).toReal +
      2 * t * (1 - t) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)).toReal +
      t ^ 2 * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₂.prod ν₂)).toReal := by
    rw [hKρ,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt,
         ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt ha_nt) hK12_nt⟩)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt hb_nt) hK22_nt),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt,
         ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt⟩)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt ha_nt) hK12_nt),
      ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt)]
    simp only [ENNReal.toReal_mul, a, b, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
      ENNReal.toReal_ofReal ht0]
    ring
  rw [hKρ_r, hKρ_toReal, hK11_r, hK12_r, hK22_r]
  ring


theorem eq_of_isMin_logEnergy {K : Set ℂ} (hK : IsCompact K) (hcap : robinConst K ≠ ⊤)
    {μ₁ μ₂ : ProbabilityMeasure K}
    (h₁ : logEnergy (toComplexMeasure μ₁) = robinConst K)
    (h₂ : logEnergy (toComplexMeasure μ₂) = robinConst K) :
    μ₁ = μ₂ := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsupp₁ : toComplexMeasure μ₁ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ₁)
  have hsupp₂ : toComplexMeasure μ₂ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ₂)
  have hfin₁ : logEnergy (toComplexMeasure μ₁) ≠ ⊤ := h₁.symm ▸ hcap
  have hfin₂ : logEnergy (toComplexMeasure μ₂) ≠ ⊤ := h₂.symm ▸ hcap
  have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
  have ht0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let ρ := convexCombProb μ₁ μ₂ ht0 ht1
  have hρ_exp := logEnergy_convexComb (toComplexMeasure μ₁) (toComplexMeasure μ₂)
    hsupp₁ hsupp₂ hfin₁ hfin₂ ht0 ht1
  rw [← toComplexMeasure_convexCombProb μ₁ μ₂ ht0 ht1] at hρ_exp
  have hmin_ρ : robinConst K ≤ logEnergy (toComplexMeasure ρ) := iInf_le _ ρ
  have hmin_real : (robinConst K).toReal ≤ (logEnergy (toComplexMeasure ρ)).toReal :=
    EReal.toReal_le_toReal hmin_ρ hV_nb hρ_exp.1
  have hle_mut := (mutualLogEnergy_ne_top_and_le (toComplexMeasure μ₁) (toComplexMeasure μ₂)
    hsupp₁ hsupp₂ hfin₁ hfin₂).2
  have hzero : (logEnergy (toComplexMeasure μ₁)).toReal + (logEnergy (toComplexMeasure μ₂)).toReal -
      2 * (mutualLogEnergy (toComplexMeasure μ₁) (toComplexMeasure μ₂)).toReal = 0 := by
    have hρ_val : (logEnergy (toComplexMeasure ρ)).toReal =
        (1 - 1 / 2) ^ 2 * (robinConst K).toReal +
          2 * (1 / 2) * (1 - 1 / 2) * (mutualLogEnergy (toComplexMeasure μ₁) (toComplexMeasure μ₂)).toReal +
          (1 / 2) ^ 2 * (robinConst K).toReal := by
      have h := hρ_exp.2
      rw [h₁, h₂] at h
      exact h
    rw [h₁, h₂] at hle_mut ⊢
    linarith
  have hEqC := eq_of_energy_diff_eq_zero (toComplexMeasure μ₁) (toComplexMeasure μ₂)
    hsupp₁ hsupp₂ hfin₁ hfin₂ hzero
  exact toComplexMeasure_injective hK.isClosed hEqC


noncomputable def equilibMeasure {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ProbabilityMeasure K :=
  (exists_logEnergy_minimizer hK hne).choose

lemma logEnergy_equilibMeasure {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    logEnergy (toComplexMeasure (equilibMeasure hK hne)) = robinConst K :=
  (exists_logEnergy_minimizer hK hne).choose_spec

lemma logCap_pos_iff {K : Set ℂ} (hK : IsCompact K) :
    0 < logCap K ↔ K.Nonempty ∧ robinConst K ≠ ⊤ := by
  unfold logCap
  constructor
  · intro h
    split_ifs at h with hcond
    · exact ⟨hcond.1, hcond.2.1⟩
    · linarith
  · rintro ⟨hne, hnt⟩
    have hnb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
    rw [if_pos ⟨hne, hnt, hnb⟩]
    exact Real.exp_pos _

lemma log_logCap {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    Real.log (logCap K) = -(robinConst K).toReal := by
  rcases (logCap_pos_iff hK).mp hcap with ⟨hne, hnt⟩
  have hnb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
  unfold logCap
  rw [if_pos ⟨hne, hnt, hnb⟩, Real.log_exp]





private lemma map_pair_pi_eq_prod {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun x : Fin n → ℂ => (x i, x j)) = μ.prod μ := by
  have hmeas : Measurable (fun x : Fin n → ℂ => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hmeas (hA.prod hB)]
  have hpre : (fun x : Fin n → ℂ => (x i, x j)) ⁻¹' (A ×ˢ B) =
      Set.univ.pi (fun k : Fin n => if k = i then A else if k = j then B else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hxi, hxj⟩ k
      split_ifs with h1 h2
      · rwa [h1]
      · rwa [h2]
      · trivial
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · simpa [hij.symm] using h j
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ k : Fin n, μ (if k = i then A else if k = j then B else Set.univ) =
      μ A * μ B := by
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert i (insert j ((Finset.univ.erase i).erase j)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff, and_true]
      by_cases h1 : k = i
      · left; exact h1
      · by_cases h2 : k = j
        · right; left; exact h2
        · right; right; exact ⟨h2, h1⟩
    have hi_not : i ∉ insert j ((Finset.univ.erase i).erase j) := by simp [hij]
    have hj_not : j ∉ (Finset.univ.erase i).erase j := by simp
    rw [hsplit, Finset.prod_insert hi_not, Finset.prod_insert hj_not]
    simp only [↓reduceIte, hij.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        μ (if k = i then A else if k = j then B else Set.univ) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, mul_one]
  exact hprod


private lemma card_lt_pairs (n : ℕ) :
    (∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card = n * (n - 1) := by
    have hsum : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card +
        (Finset.univ.filter (fun j : Fin n => j < i)).card = n - 1 := by
      intro i
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
          (Finset.univ.filter (fun j : Fin n => j < i)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2
      have hunion : Finset.univ.filter (fun j : Fin n => i < j) ∪
          Finset.univ.filter (fun j : Fin n => j < i) = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro (h | h)
          · exact ne_of_gt h
          · exact ne_of_lt h
        · intro hne
          rcases lt_or_gt_of_ne hne with h | h
          · right; exact h
          · left; exact h
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hsymm : ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => j < i)).card =
        ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    calc 2 * ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card
        = (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card) +
          (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => j < i)).card) := by rw [hsymm, two_mul]
      _ = ∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card +
            (Finset.univ.filter (fun j : Fin n => j < i)).card) := (Finset.sum_add_distrib).symm
      _ = ∑ _i : Fin n, (n - 1) := Finset.sum_congr rfl fun i _ => hsum i
      _ = n * (n - 1) := by simp
  rcases n with _ | m
  · simp
  · have hcast : (2 : ℝ) * ∑ i : Fin (m + 1), ((Finset.univ.filter (fun j : Fin (m + 1) => i < j)).card : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith


theorem logCap_le_compactTransfiniteDiam {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    logCap K ≤ compactTransfiniteDiam K := by
  by_cases hcap : 0 < logCap K
  · rcases (logCap_pos_iff hK).mp hcap with ⟨_, hnt⟩
    rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
    set D := 2 * max R 1
    let μ := equilibMeasure hK hne
    let μC := toComplexMeasure μ
    have hsuppK : μC Kᶜ = 0 := toComplexMeasure_compl_eq_zero hK.isClosed μ
    have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hKR) hsuppK
    have hE_eq : logEnergy μC = robinConst K := logEnergy_equilibMeasure hK hne
    unfold compactTransfiniteDiam
    refine le_ciInf fun k => ?_
    set n := k + 2
    have hn2 : 2 ≤ n := by omega
    have hn_r2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
    let P : Measure (Fin n → ℂ) := Measure.pi (fun _ : Fin n => μC)
    have hP_K : ∀ᵐ x : Fin n → ℂ ∂P, ∀ i : Fin n, x i ∈ K := by
      rw [ae_all_iff]
      intro i
      have h1 : P {x : Fin n → ℂ | x i ∈ Kᶜ} = 0 := by
        have hpre : {x : Fin n → ℂ | x i ∈ Kᶜ} =
            Set.univ.pi (fun j : Fin n => if j = i then Kᶜ else Set.univ) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
          constructor
          · intro hx j; split_ifs with h; exact h ▸ hx; trivial
          · intro h; simpa using h i
        rw [hpre, Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hsuppK])
      simpa [ae_iff] using h1
    have hK_fin : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) ≠ ⊤ := by
      have heq := mutualLogEnergy_eq_lintegral_logKernelENN μC μC hsuppR hsuppR
      rw [mutualLogEnergy_self, hE_eq] at heq
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at heq
      exact hnt heq
    have hmeas_pair : ∀ (i j : Fin n), Measurable fun x : Fin n → ℂ => logKernelENN D (x i) (x j) :=
      fun i j => (measurable_logKernelENN D).comp (f := fun x : Fin n → ℂ => (x i, x j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have hsum_int : ∫⁻ x : Fin n → ℂ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) ∂P =
        ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) := by
      rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hmeas_pair i j]
      have hterm : ∀ i : Fin n, ∫⁻ x : Fin n → ℂ,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) ∂P =
          ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ≥0∞) *
            ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) := by
        intro i
        rw [lintegral_finsetSum _ fun j _ => hmeas_pair i j]
        have hpair : ∀ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            ∫⁻ x : Fin n → ℂ, logKernelENN D (x i) (x j) ∂P =
              ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) := by
          intro j hj
          have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
          rw [← map_pair_pi_eq_prod μC hij,
            lintegral_map (measurable_logKernelENN D) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      rw [← card_lt_pairs n, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      congr 1; ext i; exact (ENNReal.ofReal_natCast _).symm
    have hsum_lt_top : ∫⁻ x : Fin n → ℂ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) ∂P < ⊤ := by
      rw [hsum_int]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin.lt_top
    have hae_fin : ∀ᵐ x : Fin n → ℂ ∂P,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j)) ≠ ⊤ :=
      (ae_lt_top (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        hmeas_pair i j) hsum_lt_top.ne).mono fun _ hx => hx.ne
    have hdist_of_fin : ∀ x : Fin n → ℂ,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j)) ≠ ⊤ →
        ∀ i j : Fin n, i < j → x i ≠ x j := by
      intro x hxfin i j hij hEq
      have htop : logKernelENN D (x i) (x j) = ⊤ := by simp [logKernelENN, hEq]
      have hle1 : logKernelENN D (x i) (x j) ≤
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i < j'), logKernelENN D (x i) (x j') :=
        Finset.single_le_sum (f := fun j' => logKernelENN D (x i) (x j')) (fun _ _ => bot_le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      have hle2 : (∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i < j'), logKernelENN D (x i) (x j')) ≤
          ∑ i' : Fin n, ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i' < j'), logKernelENN D (x i') (x j') :=
        Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i' < j'), logKernelENN D (x i') (x j'))
          (fun _ _ => bot_le) (Finset.mem_univ i)
      rw [htop] at hle1
      exact hxfin (top_unique (hle1.trans hle2))
    have hd_pos : 0 < nthDiam K n := by
      rcases (hP_K.and hae_fin).exists with ⟨x, hxK, hxfin⟩
      have hdist := hdist_of_fin x hxfin
      have hvp_pos : 0 < vandermondeProd x := by
        unfold vandermondeProd
        exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
          norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))
      have hle_d : (vandermondeProd x) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiam K n :=
        le_csSup (nthDiam_bddAbove hK.isBounded n) ⟨x, hxK, rfl⟩
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hvp_pos _) hle_d
    have hpt_ge : ∀ᵐ x : Fin n → ℂ ∂P,
        ENNReal.ofReal (((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (nthDiam K n))) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) := by
      filter_upwards [hP_K, hae_fin] with x hxK hxfin
      have hdist := hdist_of_fin x hxfin
      have hnorm_le : ∀ i j : Fin n, ‖x i - x j‖ ≤ D := fun i j => by
        have h1 : ‖x i‖ ≤ R := by simpa using hKR (hxK i)
        have h2 : ‖x j‖ ≤ R := by simpa using hKR (hxK j)
        calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add h1 h2
          _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
      have hterm_nn : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          0 ≤ Real.log D - Real.log ‖x i - x j‖ := fun i j hj => by
        have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))
        exact sub_nonneg.mpr (Real.log_le_log hpos (hnorm_le i j))
      have hsum_eq : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j)) =
          ENNReal.ofReal (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (Real.log D - Real.log ‖x i - x j‖)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (hterm_nn i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (hterm_nn i)]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [logKernelENN, hdist i j (Finset.mem_filter.mp hj).2]
      rw [hsum_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvp_pos : 0 < vandermondeProd x := by
        unfold vandermondeProd
        exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
          norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))
      have hvp_le : (vandermondeProd x) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiam K n :=
        le_csSup (nthDiam_bddAbove hK.isBounded n) ⟨x, hxK, rfl⟩
      have hlog_vp : Real.log (vandermondeProd x) ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.log (nthDiam K n) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hvp_pos _) hvp_le
        rw [Real.log_rpow hvp_pos] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
        have hcancel : ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) = 1 := by
          have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          field_simp [hn_ne, hn1_ne]
        linarith [show ((n : ℝ) * ((n : ℝ) - 1) / 2) * (((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * Real.log (vandermondeProd x)) =
            Real.log (vandermondeProd x) by rw [← mul_assoc, hcancel, one_mul]]
      have hlog_sum : Real.log (vandermondeProd x) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), Real.log ‖x i - x j‖ := by
        unfold vandermondeProd
        rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j hj =>
          norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))).ne')]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Real.log_prod fun j hj =>
          (norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))).ne'
      have hsum_split : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (Real.log D - Real.log ‖x i - x j‖)) =
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.log D - Real.log (vandermondeProd x) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
          card_lt_pairs n, hlog_sum]
      rw [hsum_split]
      linarith
    have hint_ge := lintegral_mono_ae hpt_ge
    rw [lintegral_const, measure_univ, mul_one, hsum_int] at hint_ge
    have hK_real : Real.log D - Real.log (nthDiam K n) ≤
        (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC)).toReal := by
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin) hint_ge
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn_pos.le] at htoReal
      by_cases hsign : 0 ≤ Real.log D - Real.log (nthDiam K n)
      · rw [ENNReal.toReal_ofReal (mul_nonneg hn_pos.le hsign)] at htoReal
        exact (mul_le_mul_iff_right₀ hn_pos).mp htoReal
      · push Not at hsign
        exact le_trans hsign.le ENNReal.toReal_nonneg
    have hE_real : (robinConst K).toReal =
        (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC)).toReal - Real.log D := by
      have heq := mutualLogEnergy_eq_lintegral_logKernelENN μC μC hsuppR hsuppR
      rw [mutualLogEnergy_self, hE_eq] at heq
      rw [heq, ereal_coe_ennreal_eq_toReal hK_fin, ← EReal.coe_sub, EReal.toReal_coe]
    have hlog_le : Real.log (logCap K) ≤ Real.log (nthDiam K n) := by
      rw [log_logCap hK hcap, hE_real]; linarith
    exact (Real.log_le_log_iff hcap hd_pos).mp hlog_le
  · push Not at hcap
    exact le_trans hcap (compactTransfiniteDiam_nonneg hne)


private lemma exists_fekete_points {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ z : Fin n → K,
      (vandermondeProd (fun i => (z i : ℂ))) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
        nthDiam K n := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  have hexp_nn : 0 ≤ (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (by norm_num) (by nlinarith)
  let f : (Fin n → K) → ℝ := fun z =>
    (vandermondeProd (fun i => (z i : ℂ))) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
  have hf_cont : Continuous f := by
    have hvp_cont : Continuous (fun z : Fin n → K => vandermondeProd (fun i => (z i : ℂ))) := by
      unfold vandermondeProd
      refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      exact ((continuous_subtype_val.comp (continuous_apply i)).sub
        (continuous_subtype_val.comp (continuous_apply j))).norm
    exact hvp_cont.rpow_const fun _ => Or.inr hexp_nn
  obtain ⟨z, -, hz_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  refine ⟨z, le_antisymm ?_ ?_⟩
  · exact le_csSup (nthDiam_bddAbove hK.isBounded n) ⟨fun i => (z i : ℂ), fun i => (z i).2, rfl⟩
  · refine csSup_le ?_ ?_
    · rcases hne with ⟨x₀, hx₀⟩
      exact ⟨_, fun _ => x₀, fun _ => hx₀, rfl⟩
    · rintro r ⟨w, hwK, rfl⟩
      have hmax := hz_max (Set.mem_univ (fun i : Fin n => (⟨w i, hwK i⟩ : K)))
      exact hmax


theorem compactTransfiniteDiam_le_logCap {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    compactTransfiniteDiam K ≤ logCap K := by
  by_cases hd : 0 < compactTransfiniteDiam K
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hne.to_subtype
    rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
    set D := 2 * max R 1
    have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
    have hfek : ∀ k : ℕ, ∃ z : Fin (k + 2) → K,
        (vandermondeProd (fun i => (z i : ℂ))) ^ ((2 : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) =
          nthDiam K (k + 2) := fun k => exists_fekete_points hK hne (by omega)
    choose zF hzF using hfek
    let μs : ℕ → ProbabilityMeasure K := fun k => empiricalProb (by omega : 0 < k + 2) (zF k)
    obtain ⟨μ, -, hcl⟩ := (isCompact_univ (X := ProbabilityMeasure K)).exists_clusterPt
      (f := Filter.map μs atTop) (by simp)
    have htrunc_bound : ∀ L : ℕ,
        ∫ p : K × K, logKernelTrunc D (L : ℝ) p.1.1 p.2.1 ∂(μ.toMeasure.prod μ.toMeasure) ≤
          Real.log D - Real.log (compactTransfiniteDiam K) := by
      intro L
      let gL : C(K × K, ℝ) :=
        ⟨fun p => logKernelTrunc D (L : ℝ) p.1.1 p.2.1,
          (continuous_logKernelTrunc D L hD_pos).comp
            (continuous_subtype_val.prodMap continuous_subtype_val)⟩
      have hcont := continuous_integral_prod_of_continuous hK gL
      have hk_bound : ∀ k : ℕ,
          ∫ p : K × K, gL p ∂((μs k).toMeasure.prod (μs k).toMeasure) ≤
            (L : ℝ) / ((k + 2 : ℕ) : ℝ) +
              ((((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) *
                (Real.log D - Real.log (compactTransfiniteDiam K)) := by
        intro k
        set n := k + 2
        have hn_pos : 0 < n := by omega
        have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hd_ge : compactTransfiniteDiam K ≤ nthDiam K n :=
          compactTransfiniteDiam_le_nthDiam hne (by omega : 2 ≤ n)
        have hd_n_pos : 0 < nthDiam K n := lt_of_lt_of_le hd hd_ge
        have hint_emp : ∫ p : K × K, gL p ∂((μs k).toMeasure.prod (μs k).toMeasure) =
            ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
              ∑ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) := by
          have hint_g : Integrable gL ((μs k).toMeasure.prod (μs k).toMeasure) :=
            Integrable.of_bound gL.continuous.aestronglyMeasurable ‖gL‖
              (Filter.Eventually.of_forall fun p => gL.norm_coe_le_norm p)
          rw [integral_prod _ hint_g]
          have hinner : ∀ x : K, ∫ y : K, gL (x, y) ∂(μs k).toMeasure =
              (n : ℝ)⁻¹ * ∑ j : Fin n, gL (x, zF k j) := by
            intro x
            let fx : BoundedContinuousFunction K ℝ :=
              BoundedContinuousFunction.mkOfCompact ⟨fun y => gL (x, y),
                gL.continuous.comp (continuous_const.prodMk continuous_id)⟩
            exact integral_empiricalProb hn_pos (zF k) fx
          simp_rw [hinner]
          let fouter : BoundedContinuousFunction K ℝ :=
            BoundedContinuousFunction.mkOfCompact
              ⟨fun x => (n : ℝ)⁻¹ * ∑ j : Fin n, gL (x, zF k j),
                continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
                  gL.continuous.comp (continuous_id.prodMk
                    (continuous_const : Continuous fun _ : K => zF k j)))⟩
          have h2 := integral_empiricalProb hn_pos (zF k) fouter
          simpa [fouter, Finset.mul_sum, mul_assoc] using h2
        rw [hint_emp]
        have hvp_pos : 0 < vandermondeProd (fun i => (zF k i : ℂ)) := by
          by_contra hle
          push Not at hle
          have h0 : vandermondeProd (fun i => (zF k i : ℂ)) = 0 :=
            le_antisymm hle (vandermondeProd_nonneg _)
          have hexp_ne : (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
            exact (div_pos (by norm_num) hden).ne'
          have hz0 : nthDiam K n = 0 := by rw [← hzF k, h0, Real.zero_rpow hexp_ne]
          linarith
        have hdist : ∀ i j : Fin n, i ≠ j → (zF k i : ℂ) ≠ (zF k j : ℂ) := by
          intro i j hij hEq
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have h0 : vandermondeProd (fun i => (zF k i : ℂ)) = 0 := by
              unfold vandermondeProd
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (by simp [hEq])
            linarith
          · have h0 : vandermondeProd (fun i => (zF k i : ℂ)) = 0 := by
              unfold vandermondeProd
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) (by simp [hEq])
            linarith
        have hsplit : ∑ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) =
            (n : ℝ) * (L : ℝ) +
              2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                gL (zF k i, zF k j) := by
          have hrow : ∀ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) =
              (L : ℝ) + (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), gL (zF k i, zF k j)) +
                (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), gL (zF k i, zF k j)) := by
            intro i
            have h1 : ∑ j : Fin n, gL (zF k i, zF k j) =
                gL (zF k i, zF k i) + ∑ j ∈ Finset.univ.erase i, gL (zF k i, zF k j) :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
            rw [h1]
            have hdiag : gL (zF k i, zF k i) = (L : ℝ) := by simp [gL, logKernelTrunc]
            rw [hdiag]
            have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
                (Finset.univ.filter (fun j : Fin n => j < i)) :=
              Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2
            have hunion : Finset.univ.filter (fun j : Fin n => i < j) ∪
                Finset.univ.filter (fun j : Fin n => j < i) = Finset.univ.erase i := by
              ext j
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, and_true]
              constructor
              · rintro (h | h); exact ne_of_gt h; exact ne_of_lt h
              · intro hne; rcases lt_or_gt_of_ne hne with h | h; right; exact h; left; exact h
            rw [← hunion, Finset.sum_union hdisj, add_assoc]
          simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hsymm : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), gL (zF k i, zF k j) =
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), gL (zF k i, zF k j) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : i < j
            · simp only [h, ↓reduceIte]
              change logKernelTrunc D (L : ℝ) (zF k j : ℂ) (zF k i : ℂ) =
                logKernelTrunc D (L : ℝ) (zF k i : ℂ) (zF k j : ℂ)
              unfold logKernelTrunc
              by_cases hEq : (zF k i : ℂ) = (zF k j : ℂ)
              · simp [hEq]
              · simp [hEq, Ne.symm hEq, norm_sub_rev]
            · simp [h]
          rw [hsymm]; ring
        have hoff_le : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              gL (zF k i, zF k j) ≤
            ((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (nthDiam K n)) := by
          have hpt : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              gL (zF k i, zF k j) ≤ Real.log D - Real.log ‖(zF k i : ℂ) - (zF k j : ℂ)‖ := fun i j hj => by
            have hij : (zF k i : ℂ) ≠ (zF k j : ℂ) := hdist i j (ne_of_lt (Finset.mem_filter.mp hj).2)
            simp [gL, logKernelTrunc, hij]
          calc ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), gL (zF k i, zF k j)
              ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                  (Real.log D - Real.log ‖(zF k i : ℂ) - (zF k j : ℂ)‖) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpt i j hj
            _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.log D -
                  Real.log (vandermondeProd (fun i => (zF k i : ℂ))) := by
                have hlog_sum : Real.log (vandermondeProd (fun i => (zF k i : ℂ))) =
                    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                      Real.log ‖(zF k i : ℂ) - (zF k j : ℂ)‖ := by
                  unfold vandermondeProd
                  rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j hj =>
                    norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (ne_of_lt (Finset.mem_filter.mp hj).2)))).ne')]
                  refine Finset.sum_congr rfl fun i _ => Real.log_prod fun j hj =>
                    (norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (ne_of_lt (Finset.mem_filter.mp hj).2)))).ne'
                simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
                  card_lt_pairs n, hlog_sum]
            _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (nthDiam K n)) := by
                have hlog_n : Real.log (nthDiam K n) =
                    ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * Real.log (vandermondeProd (fun i => (zF k i : ℂ))) := by
                  rw [← hzF k, Real.log_rpow hvp_pos]
                have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
                  linarith
                rw [hlog_n]
                field_simp [hn_rpos.ne', hn1_ne]
        have hlog_mono : Real.log D - Real.log (nthDiam K n) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) :=
          sub_le_sub_left (Real.log_le_log hd hd_ge) _
        have hcomb : ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) ≤
            ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ((n : ℝ) * (L : ℝ) +
              2 * (((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (compactTransfiniteDiam K)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsplit]
          have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            nlinarith
          have hstep := hoff_le.trans (mul_le_mul_of_nonneg_left hlog_mono hnn)
          linarith
        refine hcomb.trans_eq ?_
        field_simp [hn_rpos.ne']
      have hlim : Tendsto (fun k : ℕ =>
          (L : ℝ) / ((k + 2 : ℕ) : ℝ) +
            ((((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) *
              (Real.log D - Real.log (compactTransfiniteDiam K)))
          atTop (𝓝 (Real.log D - Real.log (compactTransfiniteDiam K))) := by
        have h1 : Tendsto (fun k : ℕ => (L : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        have h2 : Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
          have hrew : (fun k : ℕ => (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) =
              fun k : ℕ => 1 - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
            ext k
            have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk]
          rw [hrew]
          have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
          simpa using tendsto_const_nhds.sub hinv
        simpa using h1.add (h2.mul_const (Real.log D - Real.log (compactTransfiniteDiam K)))
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev_k : ∀ᶠ k in atTop,
          ∫ p : K × K, gL p ∂((μs k).toMeasure.prod (μs k).toMeasure) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) + ε := by
        filter_upwards [(tendsto_order.mp hlim).2 _ (lt_add_of_pos_right _ hε)] with k hk
        exact (hk_bound k).trans hk.le
      have hclosed : IsClosed {ν : ProbabilityMeasure K |
          ∫ p : K × K, gL p ∂(ν.toMeasure.prod ν.toMeasure) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) + ε} :=
        isClosed_le hcont continuous_const
      have hmem : μ ∈ closure {ν : ProbabilityMeasure K |
          ∫ p : K × K, gL p ∂(ν.toMeasure.prod ν.toMeasure) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) + ε} := by
        rw [mem_closure_iff_clusterPt]
        exact hcl.mono (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hev_k))
      rwa [hclosed.closure_eq] at hmem
    have hK_le : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ)) ≤
        ENNReal.ofReal (Real.log D - Real.log (compactTransfiniteDiam K)) := by
      rw [lintegral_logKernelENN_eq_iSup_trunc hK hKR μ]
      exact iSup_le fun L => ENNReal.ofReal_le_ofReal (htrunc_bound L)
    have hsuppμ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
    have hK_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hK_le ENNReal.ofReal_lt_top)
    have hE_le : logEnergy (toComplexMeasure μ) ≤ (-Real.log (compactTransfiniteDiam K) : EReal) := by
      rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ hsuppμ hsuppμ,
        ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub]
      refine EReal.coe_le_coe_iff.mpr ?_
      have h1 : (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ))).toReal ≤
          (ENNReal.ofReal (Real.log D - Real.log (compactTransfiniteDiam K))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_le
      have hd_le_D : compactTransfiniteDiam K ≤ D := by
        refine (compactTransfiniteDiam_le_nthDiam hne le_rfl).trans ?_
        refine csSup_le ?_ ?_
        · rcases hne with ⟨x₀, hx₀⟩; exact ⟨_, fun _ => x₀, fun _ => hx₀, rfl⟩
        · rintro r ⟨w, hwK, rfl⟩
          have h01 : ‖w 0 - w 1‖ ≤ D := by
            have h1' : ‖w 0‖ ≤ R := by simpa using hKR (hwK 0)
            have h2' : ‖w 1‖ ≤ R := by simpa using hKR (hwK 1)
            calc ‖w 0 - w 1‖ ≤ ‖w 0‖ + ‖w 1‖ := norm_sub_le _ _
              _ ≤ R + R := add_le_add h1' h2'
              _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
          have hvp2 : vandermondeProd w = ‖w 0 - w 1‖ := by
            unfold vandermondeProd
            rw [Fin.prod_univ_two]
            have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
            have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
            rw [hf0, hf1]; simp
          rw [hvp2, show (2 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 by norm_num, Real.rpow_one]
          exact h01
      have hdiff_nn : 0 ≤ Real.log D - Real.log (compactTransfiniteDiam K) :=
        sub_nonneg.mpr (Real.log_le_log hd hd_le_D)
      rw [ENNReal.toReal_ofReal hdiff_nn] at h1
      linarith
    have hV_le : robinConst K ≤ (-Real.log (compactTransfiniteDiam K) : EReal) :=
      (iInf_le _ μ).trans hE_le
    have hV_nt : robinConst K ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hV_le (EReal.coe_lt_top _))
    have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
    have hcap_pos : 0 < logCap K := (logCap_pos_iff hK).mpr ⟨hne, hV_nt⟩
    have hV_real : (robinConst K).toReal ≤ -Real.log (compactTransfiniteDiam K) := by
      simpa using EReal.toReal_le_toReal hV_le hV_nb (EReal.coe_ne_top _)
    have hlog_le : Real.log (compactTransfiniteDiam K) ≤ Real.log (logCap K) := by
      rw [log_logCap hK hcap_pos]; linarith
    exact (Real.log_le_log_iff hd hcap_pos).mp hlog_le
  · push Not at hd
    exact le_trans hd (logCap_nonneg K)



theorem compactTransfiniteDiam_eq_logCap {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    compactTransfiniteDiam K = logCap K :=
  le_antisymm (compactTransfiniteDiam_le_logCap hK hne) (logCap_le_compactTransfiniteDiam hK hne)

theorem transfiniteDiam_eq_logCap {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    transfiniteDiam K = logCap K := by
  rw [transfiniteDiam_eq_compactTransfiniteDiam hK hne, compactTransfiniteDiam_eq_logCap hK hne]

end Jsp0863


























open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863



private lemma ereal_coe_sub_top (r : ℝ) : (r : EReal) - ⊤ = ⊥ := by
  rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]


noncomputable def logPotentialEReal (μ : Measure ℂ) (z : ℂ) : EReal :=
  ((∫⁻ t : ℂ, logPosENN z t ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ t : ℂ, logInvPosENN z t ∂μ : ℝ≥0∞) : EReal)

lemma lintegral_logPosENN_pt_lt_top (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z : ℂ) :
    ∫⁻ t : ℂ, logPosENN z t ∂μ < ⊤ := by
  set M := max (‖z‖ + max R 0) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  calc ∫⁻ t : ℂ, logPosENN z t ∂μ
      ≤ ∫⁻ _t : ℂ, ENNReal.ofReal (Real.log M) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmem] with t ht
        unfold logPosENN
        refine ENNReal.ofReal_le_ofReal (max_le hlogM_nn ?_)
        have htR : ‖t‖ ≤ R := by simpa using ht
        have hzt : ‖z - t‖ ≤ M := calc
          ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ ‖z‖ + max R 0 := by gcongr; exact htR.trans (le_max_left R 0)
          _ ≤ M := le_max_left _ _
        by_cases h0 : ‖z - t‖ = 0
        · rw [h0, Real.log_zero]; exact hlogM_nn
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hzt
    _ = ENNReal.ofReal (Real.log M) * μ Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

lemma logPotentialEReal_ne_top (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z : ℂ) :
    logPotentialEReal μ z ≠ ⊤ := by
  unfold logPotentialEReal
  have hpos_nt : ∫⁻ t : ℂ, logPosENN z t ∂μ ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μ hsupp z).ne
  set A := ∫⁻ t : ℂ, logPosENN z t ∂μ
  set B := ∫⁻ t : ℂ, logInvPosENN z t ∂μ
  by_cases hB : B = ⊤
  · rw [hB, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_sub_top]
    exact bot_ne_top
  · rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hB, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

lemma logPotentialEReal_ne_bot_iff (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z : ℂ) :
    logPotentialEReal μ z ≠ ⊥ ↔ ∫⁻ t : ℂ, logInvPosENN z t ∂μ ≠ ⊤ := by
  unfold logPotentialEReal
  have hpos_nt : ∫⁻ t : ℂ, logPosENN z t ∂μ ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μ hsupp z).ne
  set A := ∫⁻ t : ℂ, logPosENN z t ∂μ
  set B := ∫⁻ t : ℂ, logInvPosENN z t ∂μ
  constructor
  · intro hnb hB
    apply hnb
    rw [hB, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_sub_top]
  · intro hB
    rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hB, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _

lemma integrable_and_eq_of_logPotentialEReal_ne_bot (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) {z : ℂ}
    (hnb : logPotentialEReal μ z ≠ ⊥) :
    Integrable (fun t : ℂ => Real.log ‖z - t‖) μ ∧
      μ {z} = 0 ∧
      logPotentialEReal μ z = (logPotential μ z : EReal) := by
  have hpos_lt := lintegral_logPosENN_pt_lt_top μ hsupp z
  have hinv_nt : ∫⁻ t : ℂ, logInvPosENN z t ∂μ ≠ ⊤ :=
    (logPotentialEReal_ne_bot_iff μ hsupp z).mp hnb
  have hmeas_inv : Measurable (fun t : ℂ => logInvPosENN z t) :=
    measurable_logInvPosENN.comp (measurable_const.prodMk measurable_id)
  have hae_ne : ∀ᵐ t ∂μ, z ≠ t := by
    filter_upwards [ae_lt_top hmeas_inv hinv_nt] with t ht heq
    simp [logInvPosENN, heq] at ht
  have hsing : μ {z} = 0 := by
    have : {z} = {t : ℂ | ¬z ≠ t} := by ext t; simp [eq_comm]
    rw [this]; exact ae_iff.mp hae_ne
  have hint_pos : Integrable (fun t : ℂ => max 0 (Real.log ‖z - t‖)) μ := by
    refine ⟨(by fun_prop : Measurable fun t : ℂ => max 0 (Real.log ‖z - t‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ t : ℂ, ‖max 0 (Real.log ‖z - t‖)‖ₑ = logPosENN z t := fun t => by
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]; rfl
    simp_rw [hrew]; exact hpos_lt
  have hint_neg : Integrable (fun t : ℂ => max 0 (-Real.log ‖z - t‖)) μ := by
    refine ⟨(by fun_prop : Measurable fun t : ℂ => max 0 (-Real.log ‖z - t‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ᵐ t ∂μ, ‖max 0 (-Real.log ‖z - t‖)‖ₑ = logInvPosENN z t := by
      filter_upwards [hae_ne] with t ht
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]
      simp [logInvPosENN, ht]
    rw [lintegral_congr_ae hrew]; exact hinv_nt.lt_top
  have hlog_eq : (fun t : ℂ => Real.log ‖z - t‖) =
      fun t : ℂ => max 0 (Real.log ‖z - t‖) - max 0 (-Real.log ‖z - t‖) := by
    ext t
    rcases le_total 0 (Real.log ‖z - t‖) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  have hint : Integrable (fun t : ℂ => Real.log ‖z - t‖) μ := by
    rw [hlog_eq]; exact hint_pos.sub hint_neg
  refine ⟨hint, hsing, ?_⟩
  have h1 : (∫⁻ t : ℂ, logPosENN z t ∂μ).toReal = ∫ t : ℂ, max 0 (Real.log ‖z - t‖) ∂μ := by
    have := integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => le_max_left (0 : ℝ) (Real.log ‖z - t‖))
      hint_pos.aestronglyMeasurable
    exact this.symm
  have h2 : (∫⁻ t : ℂ, logInvPosENN z t ∂μ).toReal = ∫ t : ℂ, max 0 (-Real.log ‖z - t‖) ∂μ := by
    have := integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => le_max_left (0 : ℝ) (-Real.log ‖z - t‖))
      hint_neg.aestronglyMeasurable
    rw [this]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne] with t ht
    simp [logInvPosENN, ht]
  unfold logPotentialEReal logPotential
  rw [ereal_coe_ennreal_eq_toReal hpos_lt.ne, ereal_coe_ennreal_eq_toReal hinv_nt,
    h1, h2, ← EReal.coe_sub, ← integral_sub hint_pos hint_neg, ← hlog_eq]

lemma logPotentialEReal_add_measure (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (z : ℂ) :
    logPotentialEReal (μ₁ + μ₂) z = logPotentialEReal μ₁ z + logPotentialEReal μ₂ z := by
  have hpos1 := (lintegral_logPosENN_pt_lt_top μ₁ hsupp₁ z).ne
  have hpos2 := (lintegral_logPosENN_pt_lt_top μ₂ hsupp₂ z).ne
  unfold logPotentialEReal
  rw [lintegral_add_measure, lintegral_add_measure]
  set A₁ := ∫⁻ t : ℂ, logPosENN z t ∂μ₁
  set A₂ := ∫⁻ t : ℂ, logPosENN z t ∂μ₂
  set B₁ := ∫⁻ t : ℂ, logInvPosENN z t ∂μ₁
  set B₂ := ∫⁻ t : ℂ, logInvPosENN z t ∂μ₂
  by_cases hB₁ : B₁ = ⊤
  · rw [hB₁, top_add, EReal.coe_ennreal_top,
      ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hpos1, hpos2⟩),
      ereal_coe_ennreal_eq_toReal hpos1,
      ereal_coe_sub_top, ereal_coe_sub_top]
    exact (EReal.bot_add _).symm
  · by_cases hB₂ : B₂ = ⊤
    · rw [hB₂, add_top, EReal.coe_ennreal_top,
        ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hpos1, hpos2⟩),
        ereal_coe_ennreal_eq_toReal hpos2,
        ereal_coe_sub_top, ereal_coe_sub_top]
      exact (EReal.add_bot _).symm
    · rw [ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hpos1, hpos2⟩),
        ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩),
        ereal_coe_ennreal_eq_toReal hpos1, ereal_coe_ennreal_eq_toReal hB₁,
        ereal_coe_ennreal_eq_toReal hpos2, ereal_coe_ennreal_eq_toReal hB₂,
        ENNReal.toReal_add hpos1 hpos2, ENNReal.toReal_add hB₁ hB₂,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring


lemma logPotentialEReal_eq_sub_lintegral_logKernelENN (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R M : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) {z : ℂ} (hz : ‖z‖ ≤ M) :
    logPotentialEReal μ z =
      (((μ Set.univ).toReal * Real.log (2 * max (max R M) 1) : ℝ) : EReal) -
        ((∫⁻ t : ℂ, logKernelENN (2 * max (max R M) 1) z t ∂μ : ℝ≥0∞) : EReal) := by
  set D := 2 * max (max R M) 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right (max R M) (1 : ℝ)]
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hpt : ∀ᵐ t ∂μ,
      logInvPosENN z t + ENNReal.ofReal (Real.log D) = logKernelENN D z t + logPosENN z t := by
    filter_upwards [hmem] with t ht
    have hzt : ‖z - t‖ ≤ D := by
      have htR : ‖t‖ ≤ R := by simpa using ht
      calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
        _ ≤ M + R := add_le_add hz htR
        _ ≤ max R M + max R M := add_le_add (le_max_right R M) (le_max_left R M)
        _ ≤ D := by dsimp [D]; linarith [le_max_left (max R M) (1 : ℝ)]
    by_cases hEq : z = t
    · simp [logInvPosENN, logKernelENN, hEq]
    · have hpos : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      have hlog_le : Real.log ‖z - t‖ ≤ Real.log D := Real.log_le_log hpos hzt
      simp only [logInvPosENN, logKernelENN, logPosENN, hEq, ↓reduceIte]
      rw [← ENNReal.ofReal_add (le_max_left _ _) hlogD_nn,
        ← ENNReal.ofReal_add (by linarith) (le_max_left _ _)]
      congr 1
      by_cases h1 : 0 ≤ Real.log ‖z - t‖
      · rw [max_eq_left (by linarith), max_eq_right h1]; ring
      · push Not at h1
        rw [max_eq_right (by linarith), max_eq_left h1.le]; ring
  have hsum : (∫⁻ t : ℂ, logInvPosENN z t ∂μ) + ENNReal.ofReal (Real.log D) * μ Set.univ =
      (∫⁻ t : ℂ, logKernelENN D z t ∂μ) + (∫⁻ t : ℂ, logPosENN z t ∂μ) := by
    have hmeas1 : Measurable (fun t : ℂ => logInvPosENN z t) :=
      measurable_logInvPosENN.comp (measurable_const.prodMk measurable_id)
    have hmeas2 : Measurable (fun t : ℂ => logKernelENN D z t) :=
      (measurable_logKernelENN D).comp (measurable_const.prodMk measurable_id)
    calc (∫⁻ t : ℂ, logInvPosENN z t ∂μ) + ENNReal.ofReal (Real.log D) * μ Set.univ
        = (∫⁻ t : ℂ, logInvPosENN z t ∂μ) + ∫⁻ _t : ℂ, ENNReal.ofReal (Real.log D) ∂μ := by
            rw [lintegral_const]
      _ = ∫⁻ t : ℂ, (logInvPosENN z t + ENNReal.ofReal (Real.log D)) ∂μ :=
            (lintegral_add_left hmeas1 _).symm
      _ = ∫⁻ t : ℂ, (logKernelENN D z t + logPosENN z t) ∂μ := lintegral_congr_ae hpt
      _ = (∫⁻ t : ℂ, logKernelENN D z t ∂μ) + (∫⁻ t : ℂ, logPosENN z t ∂μ) :=
            lintegral_add_left hmeas2 _
  have hpos_nt := (lintegral_logPosENN_pt_lt_top μ hsupp z).ne
  have hC_nt : ENNReal.ofReal (Real.log D) * μ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)
  unfold logPotentialEReal
  set A := ∫⁻ t : ℂ, logPosENN z t ∂μ
  set B := ∫⁻ t : ℂ, logInvPosENN z t ∂μ
  set Kval := ∫⁻ t : ℂ, logKernelENN D z t ∂μ
  set C := ENNReal.ofReal (Real.log D) * μ Set.univ
  have hC_real : C.toReal = (μ Set.univ).toReal * Real.log D := by
    dsimp [C]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlogD_nn, mul_comm]
  by_cases hB : B = ⊤
  · have hK : Kval = ⊤ := by
      by_contra hK_ne
      have h1 : B + C = ⊤ := by rw [hB, top_add]
      rw [hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hK_ne, hpos_nt⟩ h1
    rw [hB, hK, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt,
      ereal_coe_sub_top, ereal_coe_sub_top]
  · have hK : Kval ≠ ⊤ := by
      intro hKt
      have h1 : Kval + A = ⊤ := by rw [hKt, top_add]
      rw [← hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hB, hC_nt⟩ h1
    have hreal : B.toReal + C.toReal = Kval.toReal + A.toReal := by
      have := congr_arg ENNReal.toReal hsum
      rwa [ENNReal.toReal_add hB hC_nt, ENNReal.toReal_add hK hpos_nt] at this
    rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hB,
      ereal_coe_ennreal_eq_toReal hK, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; linarith



lemma logPotentialEReal_upperSemicontinuous (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z₀ : ℂ) {a : ℝ}
    (hlt : logPotentialEReal μ z₀ < (a : EReal)) :
    ∀ᶠ z in 𝓝 z₀, logPotentialEReal μ z < (a : EReal) := by
  set M := ‖z₀‖ + 1
  set D := 2 * max (max R M) 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right (max R M) (1 : ℝ)]
  have hD_pos : 0 < D := by linarith
  have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hz₀_le : ‖z₀‖ ≤ M := by dsimp [M]; linarith
  have hrep : ∀ z ∈ ball z₀ 1,
      logPotentialEReal μ z = (((μ Set.univ).toReal * Real.log D : ℝ) : EReal) -
        ((∫⁻ t : ℂ, logKernelENN D z t ∂μ : ℝ≥0∞) : EReal) := fun z hz => by
    have hzM : ‖z‖ ≤ M := by
      have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_sub_le z z₀
      have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      dsimp [M]; linarith
    exact logPotentialEReal_eq_sub_lintegral_logKernelENN μ hsupp hzM
  set c := (μ Set.univ).toReal * Real.log D - a
  by_cases hc_neg : c < 0
  ·
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [hrep z hz]
    set Kz := ∫⁻ t : ℂ, logKernelENN D z t ∂μ
    by_cases hKz : Kz = ⊤
    · rw [hKz, EReal.coe_ennreal_top, ereal_coe_sub_top]; exact EReal.bot_lt_coe a
    · rw [ereal_coe_ennreal_eq_toReal hKz, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      dsimp [c] at hc_neg
      linarith [ENNReal.toReal_nonneg (a := Kz)]
  push Not at hc_neg
  have hc_lt : ENNReal.ofReal c < ∫⁻ t : ℂ, logKernelENN D z₀ t ∂μ := by
    have h0 := hrep z₀ (mem_ball_self zero_lt_one)
    rw [h0] at hlt
    set K0 := ∫⁻ t : ℂ, logKernelENN D z₀ t ∂μ
    by_cases hK0 : K0 = ⊤
    · rw [hK0]; exact ENNReal.ofReal_lt_top
    · rw [ereal_coe_ennreal_eq_toReal hK0, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt
      have h1 : c < K0.toReal := by dsimp [c]; linarith
      rw [← ENNReal.ofReal_toReal hK0]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc_neg h1)).mpr h1

  have hsup : ∀ z ∈ ball z₀ 1,
      ∫⁻ t : ℂ, logKernelENN D z t ∂μ =
        ⨆ n : ℕ, ∫⁻ t : ℂ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) ∂μ := by
    intro z hz
    have hzM : ‖z‖ ≤ M := by
      have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      dsimp [M]; linarith
    have hmono : Monotone fun (n : ℕ) (t : ℂ) => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) := by
      intro m n hmn t
      refine ENNReal.ofReal_le_ofReal ?_
      unfold logKernelTrunc
      split_ifs
      · exact Nat.cast_le.mpr hmn
      · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    have hmeas : ∀ n : ℕ, Measurable fun t : ℂ => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) := fun n =>
      ENNReal.measurable_ofReal.comp
        ((continuous_logKernelTrunc D n hD_pos).comp (continuous_const.prodMk continuous_id)).measurable
    rw [← lintegral_iSup hmeas hmono]
    refine lintegral_congr_ae ?_
    filter_upwards [hmem] with t ht
    unfold logKernelENN logKernelTrunc
    split_ifs with heq
    · simp_rw [ENNReal.ofReal_natCast]; exact ENNReal.iSup_natCast.symm
    · symm
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      exact le_iSup_of_le ⌈Real.log D - Real.log ‖z - t‖⌉₊
        (ENNReal.ofReal_le_ofReal (le_min le_rfl (Nat.le_ceil _)))
  rw [hsup z₀ (mem_ball_self zero_lt_one), lt_iSup_iff] at hc_lt
  rcases hc_lt with ⟨n, hn⟩

  have hcont_n : ContinuousAt (fun z : ℂ => ∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ) z₀ := by
    refine continuousAt_of_dominated (bound := fun _ => (n : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun z =>
        ((continuous_logKernelTrunc D n hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      have hzM : ‖z‖ ≤ M := by
        have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        dsimp [M]; linarith
      filter_upwards [hmem] with t ht
      have hzt : ‖z - t‖ ≤ D := by
        have htR : ‖t‖ ≤ R := by simpa using ht
        calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ M + R := add_le_add hzM htR
          _ ≤ max R M + max R M := add_le_add (le_max_right R M) (le_max_left R M)
          _ ≤ D := by dsimp [D]; linarith [le_max_left (max R M) (1 : ℝ)]
      have hnn : 0 ≤ logKernelTrunc D (n : ℝ) z t := by
        unfold logKernelTrunc
        split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) hzt)
      have hle : logKernelTrunc D (n : ℝ) z t ≤ (n : ℝ) := by
        unfold logKernelTrunc; split_ifs; exact le_rfl; exact min_le_right _ _
      rw [Real.norm_of_nonneg hnn]; exact hle
    · filter_upwards [hmem] with t _
      exact ((continuous_logKernelTrunc D n hD_pos).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hcont_enn : ContinuousAt (fun z : ℂ => ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ)) z₀ :=
    (ENNReal.continuous_ofReal.continuousAt).comp hcont_n
  have htrunc_eq : ∀ z ∈ ball z₀ 1,
      ∫⁻ t : ℂ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) ∂μ =
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ) := by
    intro z hz
    have hzM : ‖z‖ ≤ M := by
      have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      dsimp [M]; linarith
    have hae_nn : ∀ᵐ t ∂μ, 0 ≤ logKernelTrunc D (n : ℝ) z t := by
      filter_upwards [hmem] with t ht
      have hzt : ‖z - t‖ ≤ D := by
        have htR : ‖t‖ ≤ R := by simpa using ht
        calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ M + R := add_le_add hzM htR
          _ ≤ max R M + max R M := add_le_add (le_max_right R M) (le_max_left R M)
          _ ≤ D := by dsimp [D]; linarith [le_max_left (max R M) (1 : ℝ)]
      unfold logKernelTrunc
      split_ifs with heq
      · exact Nat.cast_nonneg n
      · refine le_min ?_ (Nat.cast_nonneg n)
        exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) hzt)
    have hint_n : Integrable (fun t : ℂ => logKernelTrunc D (n : ℝ) z t) μ := by
      refine Integrable.mono' (integrable_const (n : ℝ))
        ((continuous_logKernelTrunc D n hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      filter_upwards [hae_nn] with t ht
      rw [Real.norm_of_nonneg ht]
      unfold logKernelTrunc; split_ifs; exact le_rfl; exact min_le_right _ _
    exact (ofReal_integral_eq_lintegral_ofReal hint_n hae_nn).symm
  rw [htrunc_eq z₀ (mem_ball_self zero_lt_one)] at hn
  have hev_lt : ∀ᶠ z in 𝓝 z₀, ENNReal.ofReal c < ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ) :=
    hcont_enn.eventually (isOpen_Ioi.mem_nhds hn)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hev_lt] with z hz hz_lt
  rw [hrep z hz]
  have hK_gt : ENNReal.ofReal c < ∫⁻ t : ℂ, logKernelENN D z t ∂μ := by
    rw [hsup z hz]
    exact lt_of_lt_of_le (htrunc_eq z hz ▸ hz_lt) (le_iSup _ n)
  set Kz := ∫⁻ t : ℂ, logKernelENN D z t ∂μ
  by_cases hKz : Kz = ⊤
  · rw [hKz, EReal.coe_ennreal_top, ereal_coe_sub_top]; exact EReal.bot_lt_coe a
  · rw [ereal_coe_ennreal_eq_toReal hKz, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hK_gt' : ENNReal.ofReal c < ENNReal.ofReal Kz.toReal := by
      rwa [ENNReal.ofReal_toReal hKz]
    have hKz_pos : 0 < Kz.toReal :=
      (ENNReal.toReal_pos_iff.mpr ⟨lt_of_le_of_lt bot_le hK_gt, lt_top_iff_ne_top.mpr hKz⟩)
    have htoReal : c < Kz.toReal := (ENNReal.ofReal_lt_ofReal_iff hKz_pos).mp hK_gt'
    dsimp [c] at htoReal; linarith





theorem frostman_integral_le {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    (σ : ProbabilityMeasure K) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σ) ≤ Real.log (logCap K) := by
  intro hne μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hsupp_σ : toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σ)
  have hV_nt : robinConst K ≠ ⊤ := ((logCap_pos_iff hK).mp hcap).2
  have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
  have hμ_eq : logEnergy (toComplexMeasure μ) = robinConst K := logEnergy_equilibMeasure hK hne
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ := hμ_eq.symm ▸ hV_nt
  have hmut_nt : mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ) ≠ ⊤ :=
    (mutualLogEnergy_ne_top_and_le _ _ hsupp_μ hsupp_σ hμ_nt hσ).1

  have hV_le_mut : (robinConst K).toReal ≤
      (mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ)).toReal := by
    set V := (robinConst K).toReal
    set M := (mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ)).toReal
    set S := (logEnergy (toComplexMeasure σ)).toReal
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < V - M := sub_pos.mpr hlt

    set B := |V - 2 * M + S| + 1
    set t := min (1 / 2 : ℝ) ((V - M) / B)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hdiff (by positivity))
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let ρ := convexCombProb μ σ ht0.le ht1
    have hρ := logEnergy_convexComb (toComplexMeasure μ) (toComplexMeasure σ)
      hsupp_μ hsupp_σ hμ_nt hσ ht0.le ht1
    rw [← toComplexMeasure_convexCombProb μ σ ht0.le ht1] at hρ
    have hmin : robinConst K ≤ logEnergy (toComplexMeasure ρ) := iInf_le _ ρ
    have hmin_r : V ≤ (logEnergy (toComplexMeasure ρ)).toReal :=
      EReal.toReal_le_toReal hmin hV_nb hρ.1
    rw [hρ.2, hμ_eq] at hmin_r
    have hquad : (1 - t) ^ 2 * V + 2 * t * (1 - t) * M + t ^ 2 * S - V =
        t * (2 * (M - V) + t * (V - 2 * M + S)) := by ring
    have hge0 : 0 ≤ t * (2 * (M - V) + t * (V - 2 * M + S)) := by linarith
    have hge0' : 0 ≤ 2 * (M - V) + t * (V - 2 * M + S) :=
      nonneg_of_mul_nonneg_right hge0 ht0
    have htb : t * (V - 2 * M + S) ≤ V - M := by
      have h1 : t * (V - 2 * M + S) ≤ t * B := by
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        exact (le_abs_self _).trans (by dsimp [B]; linarith)
      have h2 : t * B ≤ ((V - M) / B) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      rw [div_mul_cancel₀ _ (by dsimp [B]; positivity)] at h2
      exact h1.trans h2
    linarith

  have hmut_symm : mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure μ) =
      mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ) := by
    have hcomm : ∀ (f : ℂ → ℂ → ℝ≥0∞), (∀ x y, f x y = f y x) → Measurable (fun p : ℂ × ℂ => f p.1 p.2) →
        ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure μ)) =
          ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure σ)) := by
      intro f hf hmf
      rw [lintegral_prod _ hmf.aemeasurable, lintegral_prod _ hmf.aemeasurable,
        lintegral_lintegral_swap hmf.aemeasurable]
      congr 1; ext x; congr 1; ext y; exact hf y x
    unfold mutualLogEnergy
    rw [hcomm logInvPosENN (fun x y => by
        unfold logInvPosENN; by_cases h : x = y
        · simp [h]
        · simp [h, Ne.symm h, norm_sub_rev]) measurable_logInvPosENN,
      hcomm logPosENN (fun x y => by unfold logPosENN; rw [norm_sub_rev]) measurable_logPosENN]
  have hint := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σ) (toComplexMeasure μ)
    hsupp_σ hsupp_μ (hmut_symm.symm ▸ hmut_nt)
  have hFub : ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂((toComplexMeasure σ).prod (toComplexMeasure μ)) =
      ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σ) :=
    integral_prod (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) hint.1
  rw [log_logCap hK hcap]
  have hEq : (mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ)).toReal =
      -∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σ) := by
    rw [← hmut_symm, hint.2.2, hFub]
  linarith


set_option maxHeartbeats 3000000 in
theorem frostman_ae_le_of_finite_energy {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    (σ : ProbabilityMeasure K) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∀ᵐ z ∂(toComplexMeasure σ),
      logPotentialEReal (toComplexMeasure μ) z ≠ ⊥ ∧
        logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) := by
  intro hne μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  set D := 2 * max R 1
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hsupp_σ : toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σ)
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ :=
    (logEnergy_equilibMeasure hK hne).symm ▸ ((logCap_pos_iff hK).mp hcap).2
  have hmut_nt : mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure μ) ≠ ⊤ :=
    (mutualLogEnergy_ne_top_and_le _ _ hsupp_σ hsupp_μ hσ hμ_nt).1
  have hint_prod := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σ) (toComplexMeasure μ)
    hsupp_σ hsupp_μ hmut_nt

  have hae_nb : ∀ᵐ z ∂(toComplexMeasure σ), logPotentialEReal (toComplexMeasure μ) z ≠ ⊥ := by
    have hinv_nt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure μ)) ≠ ⊤ := by
      intro htop
      apply hmut_nt
      unfold mutualLogEnergy
      have hpos_lt := lintegral_logPosENN_lt_top (toComplexMeasure σ) (toComplexMeasure μ) hsupp_σ hsupp_μ
      rw [htop, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_lt.ne, EReal.top_sub_coe]
    rw [lintegral_prod _ measurable_logInvPosENN.aemeasurable] at hinv_nt
    have hae_fin := ae_lt_top (measurable_logInvPosENN.lintegral_prod_right') hinv_nt
    filter_upwards [hae_fin] with z hz
    exact (logPotentialEReal_ne_bot_iff (toComplexMeasure μ) hsupp_μ z).mpr hz.ne

  have hae_le : ∀ᵐ z ∂(toComplexMeasure σ),
      logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) := by
    let A : Set ℂ := {z : ℂ | Real.log (logCap K) < logPotential (toComplexMeasure μ) z}
    have hmeas_U : Measurable (logPotential (toComplexMeasure μ)) :=
      ((by fun_prop : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖).stronglyMeasurable.integral_prod_right').measurable
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hmeas_U
    rw [ae_iff]
    have hEqA : {a : ℂ | ¬logPotential (toComplexMeasure μ) a ≤ Real.log (logCap K)} = A := by
      ext z; simp [A]
    rw [hEqA]
    by_contra hpos_ne
    have hA_pos : 0 < toComplexMeasure σ A := pos_iff_ne_zero.mpr hpos_ne
    have hA_lt : toComplexMeasure σ A < ⊤ := measure_lt_top _ _

    let AK : Set K := ((↑) : K → ℂ) ⁻¹' A
    have hAK_meas : MeasurableSet AK := continuous_subtype_val.measurable hA_meas
    have hAK_mass : σ.toMeasure AK = toComplexMeasure σ A :=
      (Measure.map_apply continuous_subtype_val.measurable hA_meas).symm
    let σA : ProbabilityMeasure K :=
      ⟨(σ.toMeasure AK)⁻¹ • σ.toMeasure.restrict AK, by
        constructor
        rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel (hAK_mass ▸ hpos_ne) (hAK_mass ▸ hA_lt.ne)]⟩
    have hσA_C : toComplexMeasure σA = (toComplexMeasure σ A)⁻¹ • (toComplexMeasure σ).restrict A := by
      change Measure.map ((↑) : K → ℂ) ((σ.toMeasure AK)⁻¹ • σ.toMeasure.restrict AK) =
        (toComplexMeasure σ A)⁻¹ • (toComplexMeasure σ).restrict A
      rw [Measure.map_smul ((σ.toMeasure AK)⁻¹) continuous_subtype_val.measurable.aemeasurable, hAK_mass]
      congr 1
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply continuous_subtype_val.measurable hs,
        Measure.restrict_apply (continuous_subtype_val.measurable hs),
        Measure.restrict_apply hs, toComplexMeasure,
        Measure.map_apply continuous_subtype_val.measurable (hs.inter hA_meas)]
      rfl
    have hσA_le : toComplexMeasure σA ≤ (toComplexMeasure σ A)⁻¹ • toComplexMeasure σ := by
      rw [hσA_C]
      exact Measure.le_iff.mpr fun s _ => by
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact Measure.restrict_le_self
    have hσA_fin : logEnergy (toComplexMeasure σA) ≠ ⊤ := by
      have hsupp_A : toComplexMeasure σA (closedBall (0 : ℂ) R)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σA)
      have hK_σ_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure σ)) ≠ ⊤ := by
        have heq := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ) (toComplexMeasure σ) hsupp_σ hsupp_σ
        rw [mutualLogEnergy_self] at heq
        intro htop
        rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at heq
        exact hσ heq
      have hprod_le : (toComplexMeasure σA).prod (toComplexMeasure σA) ≤
          ((toComplexMeasure σ A)⁻¹ * (toComplexMeasure σ A)⁻¹) •
            ((toComplexMeasure σ).prod (toComplexMeasure σ)) := by
        have hinv_nt : (toComplexMeasure σ A)⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr hA_pos).ne
        have : IsFiniteMeasure ((toComplexMeasure σ A)⁻¹ • toComplexMeasure σ) :=
          ⟨by
            rw [Measure.smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hA_pos) (measure_lt_top _ _)⟩
        calc (toComplexMeasure σA).prod (toComplexMeasure σA)
            ≤ ((toComplexMeasure σ A)⁻¹ • toComplexMeasure σ).prod
                ((toComplexMeasure σ A)⁻¹ • toComplexMeasure σ) := Measure.prod_mono hσA_le hσA_le
          _ = ((toComplexMeasure σ A)⁻¹ * (toComplexMeasure σ A)⁻¹) •
                ((toComplexMeasure σ).prod (toComplexMeasure σ)) := by
                rw [measure_smul_prod _ hinv_nt, measure_prod_smul _ hinv_nt, smul_smul]
      have hK_A_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σA).prod (toComplexMeasure σA)) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono' hprod_le le_rfl) ?_)
        rw [lintegral_smul_measure, smul_eq_mul]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hA_pos) (ENNReal.inv_lt_top.mpr hA_pos))
          (lt_top_iff_ne_top.mpr hK_σ_nt)
      rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ hsupp_A hsupp_A,
        ereal_coe_ennreal_eq_toReal hK_A_nt, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hupper := frostman_integral_le hK hcap σA hσA_fin

    have hint_U : Integrable (logPotential (toComplexMeasure μ)) (toComplexMeasure σA) := by
      have hmut_A := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σA) (toComplexMeasure μ)
        (measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σA))
        hsupp_μ hσA_fin hμ_nt).1
      have hp := (integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σA) (toComplexMeasure μ)
        (measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σA))
        hsupp_μ hmut_A).1
      exact hp.integral_prod_left
    have hae_gt : ∀ᵐ z ∂(toComplexMeasure σA), Real.log (logCap K) < logPotential (toComplexMeasure μ) z := by
      rw [hσA_C, ae_iff, Measure.smul_apply, smul_eq_mul]
      have h0 : (toComplexMeasure σ).restrict A
          {a : ℂ | ¬Real.log (logCap K) < logPotential (toComplexMeasure μ) a} = 0 :=
        ae_iff.mp (by filter_upwards [ae_restrict_mem hA_meas] with z hz; exact hz)
      rw [h0, mul_zero]
    have hgt : Real.log (logCap K) < ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σA) := by
      have h1 : 0 < ∫ z : ℂ, (logPotential (toComplexMeasure μ) z - Real.log (logCap K)) ∂(toComplexMeasure σA) := by
        refine integral_pos_iff_support_of_nonneg_ae ?_ (hint_U.sub (integrable_const _)) |>.mpr ?_
        · filter_upwards [hae_gt] with z hz
          dsimp only [Pi.zero_apply, Pi.sub_apply]
          linarith
        · have hsub : A ⊆ Function.support (fun z => logPotential (toComplexMeasure μ) z - Real.log (logCap K)) :=
            fun z hz => ne_of_gt (sub_pos.mpr hz)
          have hmeas_A : toComplexMeasure σA A = 1 := by
            rw [hσA_C, Measure.smul_apply, Measure.restrict_apply hA_meas, Set.inter_self,
              smul_eq_mul, ENNReal.inv_mul_cancel hpos_ne hA_lt.ne]
          exact lt_of_lt_of_le zero_lt_one (hmeas_A ▸ measure_mono hsub)
      rw [integral_sub hint_U (integrable_const _), integral_const, probReal_univ, one_smul] at h1
      linarith
    linarith
  exact hae_nb.and hae_le


theorem frostman_ae_eq_self {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∀ᵐ z ∂(toComplexMeasure μ),
      logPotentialEReal (toComplexMeasure μ) z = (Real.log (logCap K) : EReal) := by
  intro hne μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hμ_eq : logEnergy (toComplexMeasure μ) = robinConst K := logEnergy_equilibMeasure hK hne
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ := hμ_eq.symm ▸ ((logCap_pos_iff hK).mp hcap).2
  have hae := frostman_ae_le_of_finite_energy hK hcap μ hμ_nt
  have hint_prod := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure μ) (toComplexMeasure μ)
    hsupp_μ hsupp_μ hμ_nt
  have hint_U : Integrable (logPotential (toComplexMeasure μ)) (toComplexMeasure μ) :=
    hint_prod.1.integral_prod_left
  have hint_val : ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure μ) =
      Real.log (logCap K) := by
    rw [log_logCap hK hcap, ← hμ_eq, ← mutualLogEnergy_self, hint_prod.2.2,
      integral_prod _ hint_prod.1, neg_neg]
    rfl
  have hzero : ∫ z : ℂ, (Real.log (logCap K) - logPotential (toComplexMeasure μ) z)
      ∂(toComplexMeasure μ) = 0 := by
    rw [integral_sub (integrable_const _) hint_U, integral_const, probReal_univ, one_smul, hint_val, sub_self]
  have hae_eq : ∀ᵐ z ∂(toComplexMeasure μ),
      Real.log (logCap K) - logPotential (toComplexMeasure μ) z = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ((integrable_const _).sub hint_U)).mp hzero
    filter_upwards [hae] with z hz
    dsimp only [Pi.sub_apply, Pi.zero_apply]
    linarith [hz.2]
  filter_upwards [hae, hae_eq] with z hz heq
  have hval : logPotential (toComplexMeasure μ) z = Real.log (logCap K) := by linarith
  rw [(integrable_and_eq_of_logPotentialEReal_ne_bot (toComplexMeasure μ) hsupp_μ hz.1).2.2, hval]


set_option maxHeartbeats 3000000 in
lemma volume_restrict_has_finite_energy {A : Set ℂ} (_hA_meas : MeasurableSet A)
    (hA_bdd : Bornology.IsBounded A) (hA_pos : 0 < volume A) :
    logEnergy ((volume A)⁻¹ • volume.restrict A) ≠ ⊤ := by
  rcases hA_bdd.subset_closedBall (0 : ℂ) with ⟨R, hAR⟩
  have hA_lt : volume A < ⊤ := lt_of_le_of_lt (measure_mono hAR) measure_closedBall_lt_top
  let ν : Measure ℂ := (volume A)⁻¹ • volume.restrict A
  have : IsProbabilityMeasure ν := by
    constructor
    simp [ν, ENNReal.inv_mul_cancel hA_pos.ne' hA_lt.ne]
  have hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0 := by
    dsimp [ν]
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
    have : (closedBall (0 : ℂ) R)ᶜ ∩ A = ∅ := Set.subset_eq_empty (fun z hz => hz.1 (hAR hz.2)) rfl
    rw [this, measure_empty, mul_zero]
  obtain ⟨C, hC_nn, hC⟩ := lintegral_abs_log_norm_le_const R R
  have hinv_lt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν) < ⊤ := by
    rw [lintegral_prod _ measurable_logInvPosENN.aemeasurable]
    have hinner : ∀ t ∈ closedBall (0 : ℂ) R, ∫⁻ z : ℂ, logInvPosENN z t ∂ν ≤
        (volume A)⁻¹ * ENNReal.ofReal C := by
      intro t ht
      dsimp [ν]
      rw [lintegral_smul_measure, smul_eq_mul]
      gcongr
      calc ∫⁻ z in A, logInvPosENN z t ∂volume
          ≤ ∫⁻ z in closedBall (0 : ℂ) R, logInvPosENN z t ∂volume :=
            lintegral_mono_set hAR
        _ ≤ ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume := by
            refine lintegral_mono_ae ?_
            have hae_ne' : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R)), z ≠ t := by
              rw [ae_iff]
              have : {z : ℂ | ¬z ≠ t} = {t} := by ext z; simp
              rw [this, Measure.restrict_apply (measurableSet_singleton t)]
              exact measure_mono_null Set.inter_subset_left (measure_singleton t)
            filter_upwards [hae_ne'] with z hne
            simp only [logInvPosENN, hne, ↓reduceIte]
            refine ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))
        _ ≤ ENNReal.ofReal C := hC t ht
    have hmem : ∀ᵐ t ∂ν, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
    have hsymm : ∫⁻ z : ℂ, ∫⁻ t : ℂ, logInvPosENN z t ∂ν ∂ν =
        ∫⁻ t : ℂ, ∫⁻ z : ℂ, logInvPosENN z t ∂ν ∂ν :=
      lintegral_lintegral_swap measurable_logInvPosENN.aemeasurable
    rw [hsymm]
    calc ∫⁻ t : ℂ, ∫⁻ z : ℂ, logInvPosENN z t ∂ν ∂ν
        ≤ ∫⁻ _t : ℂ, (volume A)⁻¹ * ENNReal.ofReal C ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hmem] with t ht
          exact hinner t ht
      _ = (volume A)⁻¹ * ENNReal.ofReal C := by simp
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hA_pos) ENNReal.ofReal_lt_top
  unfold logEnergy
  have hpos_lt := lintegral_logPosENN_lt_top ν ν hsupp hsupp
  rw [ereal_coe_ennreal_eq_toReal hinv_lt.ne, ereal_coe_ennreal_eq_toReal hpos_lt.ne, ← EReal.coe_sub]
  exact EReal.coe_ne_top _


theorem frostman_ae_le_volume {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∀ᵐ z ∂(volume.restrict K), logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) := by
  intro hne μ
  by_cases hvol : volume K = 0
  · simp [Measure.restrict_eq_zero.mpr hvol]
  · have hpos : 0 < volume K := pos_iff_ne_zero.mpr hvol
    have hlt : volume K < ⊤ := hK.measure_lt_top
    let νC : Measure ℂ := (volume K)⁻¹ • volume.restrict K
    have hνC_fin : logEnergy νC ≠ ⊤ :=
      volume_restrict_has_finite_energy hK.measurableSet hK.isBounded hpos

    let σ : ProbabilityMeasure K :=
      ⟨νC.comap ((↑) : K → ℂ), by
        constructor
        have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
          hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
        rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinj.measurableSet_image.mpr hs)
          _ MeasurableSet.univ]
        simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, νC,
          Measure.smul_apply, smul_eq_mul]
        rw [Measure.restrict_apply hK.measurableSet, Set.inter_self,
          ENNReal.inv_mul_cancel hvol hlt.ne]⟩
    have hσC : toComplexMeasure σ = νC := by
      have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
        hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
      refine Measure.ext fun s hs => ?_
      change Measure.map ((↑) : K → ℂ) (νC.comap ((↑) : K → ℂ)) s = νC s
      rw [Measure.map_apply continuous_subtype_val.measurable hs,
        Measure.comap_apply _ Subtype.val_injective (fun t ht => hinj.measurableSet_image.mpr ht)
          _ (continuous_subtype_val.measurable hs)]
      have himg : ((↑) : K → ℂ) '' (((↑) : K → ℂ) ⁻¹' s) = s ∩ K := by
        ext z; simp [and_comm]
      rw [himg]
      dsimp only [νC]
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.restrict_apply (hs.inter hK.measurableSet), Set.inter_assoc, Set.inter_self,
        Measure.restrict_apply hs]
    have hae := frostman_ae_le_of_finite_energy hK hcap σ (hσC.symm ▸ hνC_fin)
    rw [hσC] at hae
    have hae' : ∀ᵐ z ∂νC, logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) :=
      hae.mono fun _ hz => hz.2
    rw [ae_iff] at hae' ⊢
    dsimp [νC] at hae'
    exact (mul_eq_zero.mp hae').resolve_left (ENNReal.inv_ne_zero.mpr hlt.ne)




lemma circleAverage_log_norm_sub_eq_max {c a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    circleAverage (fun z : ℂ => Real.log ‖z - a‖) c ρ =
      if c = a then Real.log ρ else max (Real.log ρ) (Real.log ‖c - a‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hρ.ne']
  split_ifs with hca
  · simp [hca]
  · have hpos : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hca)
    rw [Real.posLog_def]
    simp only [Pi.sup_apply, Pi.zero_apply]
    change Real.log ρ + max (0 : ℝ) (Real.log (ρ⁻¹ * ‖c - a‖)) = max (Real.log ρ) (Real.log ‖c - a‖)
    rw [Real.log_mul (inv_ne_zero hρ.ne') hpos.ne', Real.log_inv]
    by_cases h : ‖c - a‖ ≤ ρ
    · have hle : -Real.log ρ + Real.log ‖c - a‖ ≤ 0 := by
        have := Real.log_le_log hpos h; linarith
      rw [max_eq_left hle, add_zero, max_eq_left (Real.log_le_log hpos h)]
    · push Not at h
      have hgt : 0 ≤ -Real.log ρ + Real.log ‖c - a‖ := by
        have := Real.log_lt_log hρ h; linarith
      rw [max_eq_right hgt, max_eq_right (Real.log_lt_log hρ h).le]
      ring


lemma circleAverage_logPotential_eq (ν : Measure ℂ) [IsFiniteMeasure ν]
    {R : ℝ} (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    circleAverage (logPotential ν) c ρ =
      ∫ t : ℂ, (if c = t then Real.log ρ else max (Real.log ρ) (Real.log ‖c - t‖)) ∂ν := by
  have hmem : ∀ᵐ t ∂ν, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  set M := ‖c‖ + ρ + max R 0 + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg c, le_max_right R 0]
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1

  have hprod_int : Integrable (fun p : ℝ × ℂ => Real.log ‖circleMap c ρ p.1 - p.2‖)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod ν) := by
    refine ⟨(by fun_prop : Measurable fun p : ℝ × ℂ => Real.log ‖circleMap c ρ p.1 - p.2‖).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℂ => ‖Real.log ‖circleMap c ρ p.1 - p.2‖‖ₑ).aemeasurable,
      lintegral_lintegral_swap (by fun_prop : Measurable fun p : ℝ × ℂ => ‖Real.log ‖circleMap c ρ p.1 - p.2‖‖ₑ).aemeasurable]
    have hinner : ∀ t ∈ closedBall (0 : ℂ) R,
        ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖Real.log ‖circleMap c ρ θ - t‖‖ₑ ∂volume ≤
          ENNReal.ofReal ((2 * Real.pi) * (2 * Real.log M - Real.log ρ)) := by
      intro t ht
      have hci : CircleIntegrable (fun z : ℂ => Real.log ‖z - t‖) c ρ :=
        circleIntegrable_log_norm_sub_const ρ
      have hint_θ : IntegrableOn (fun θ : ℝ => Real.log ‖circleMap c ρ θ - t‖) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hci
      have hbd_θ : ∀ θ : ℝ, Real.log ‖circleMap c ρ θ - t‖ ≤ Real.log M := fun θ => by
        have htR : ‖t‖ ≤ R := by simpa using ht
        have hdist : ‖circleMap c ρ θ - t‖ ≤ M := calc
          ‖circleMap c ρ θ - t‖ = ‖(circleMap c ρ θ - c) + (c - t)‖ := by ring_nf
          _ ≤ ‖circleMap c ρ θ - c‖ + ‖c - t‖ := norm_add_le _ _
          _ ≤ |ρ| + (‖c‖ + ‖t‖) := by
              rw [circleMap_sub_center, norm_circleMap_zero]
              gcongr
              exact norm_sub_le c t
          _ ≤ ρ + (‖c‖ + max R 0) := by
              rw [abs_of_pos hρ]; linarith [htR.trans (le_max_left R 0)]
          _ ≤ M := by dsimp [M]; linarith
        by_cases h0 : ‖circleMap c ρ θ - t‖ = 0
        · rw [h0, Real.log_zero]; exact hlogM_nn
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hdist
      have habs_le : ∀ θ : ℝ, |Real.log ‖circleMap c ρ θ - t‖| ≤
          2 * Real.log M - Real.log ‖circleMap c ρ θ - t‖ := fun θ => by
        have h1 := hbd_θ θ
        rcases le_total 0 (Real.log ‖circleMap c ρ θ - t‖) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      have hint_abs : IntegrableOn (fun θ : ℝ => |Real.log ‖circleMap c ρ θ - t‖|) (Set.Ioc 0 (2 * Real.pi)) volume :=
        hint_θ.abs
      have hl : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖Real.log ‖circleMap c ρ θ - t‖‖ₑ ∂volume =
          ENNReal.ofReal (∫ θ in Set.Ioc 0 (2 * Real.pi), |Real.log ‖circleMap c ρ θ - t‖| ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
        congr 1; ext θ; rw [Real.enorm_eq_ofReal_abs]
      rw [hl]
      refine ENNReal.ofReal_le_ofReal ?_
      have havg_ge : Real.log ρ ≤ circleAverage (fun z : ℂ => Real.log ‖z - t‖) c ρ := by
        rw [circleAverage_log_norm_sub_eq_max hρ]
        split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      have hint_eq : ∫ θ in Set.Ioc 0 (2 * Real.pi), Real.log ‖circleMap c ρ θ - t‖ ∂volume =
          (2 * Real.pi) * circleAverage (fun z : ℂ => Real.log ‖z - t‖) c ρ := by
        rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
        field_simp [Real.pi_pos.ne']
      calc ∫ θ in Set.Ioc 0 (2 * Real.pi), |Real.log ‖circleMap c ρ θ - t‖| ∂volume
          ≤ ∫ θ in Set.Ioc 0 (2 * Real.pi), (2 * Real.log M - Real.log ‖circleMap c ρ θ - t‖) ∂volume :=
            integral_mono hint_abs ((integrableOn_const (C := 2 * Real.log M) (hs := measure_Ioc_lt_top.ne)).sub hint_θ) habs_le
        _ = (2 * Real.pi) * (2 * Real.log M) -
              ∫ θ in Set.Ioc 0 (2 * Real.pi), Real.log ‖circleMap c ρ θ - t‖ ∂volume := by
            rw [integral_sub (integrableOn_const (C := 2 * Real.log M) (hs := measure_Ioc_lt_top.ne)) hint_θ,
              setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        _ ≤ (2 * Real.pi) * (2 * Real.log M - Real.log ρ) := by
            rw [hint_eq]; nlinarith [Real.pi_pos]
    calc ∫⁻ t : ℂ, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖Real.log ‖circleMap c ρ θ - t‖‖ₑ ∂volume ∂ν
        ≤ ∫⁻ _t : ℂ, ENNReal.ofReal ((2 * Real.pi) * (2 * Real.log M - Real.log ρ)) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hmem] with t ht
          exact hinner t ht
      _ = ENNReal.ofReal ((2 * Real.pi) * (2 * Real.log M - Real.log ρ)) * ν Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)

  rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
  change (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ t : ℂ, Real.log ‖circleMap c ρ θ - t‖ ∂ν ∂volume = _
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hca : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Real.log ‖circleMap c ρ θ - t‖ ∂volume =
      circleAverage (fun z : ℂ => Real.log ‖z - t‖) c ρ := by
    rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
  rw [hca, circleAverage_log_norm_sub_eq_max hρ]


lemma circleAverage_logPotential_off_support (ν : Measure ℂ) [IsFiniteMeasure ν]
    {S : Set ℂ} {R : ℝ} (hSR : S ⊆ closedBall (0 : ℂ) R) (hsuppS : ν Sᶜ = 0)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hdisj : closedBall c ρ ⊆ Sᶜ) :
    circleAverage (logPotential ν) c ρ = logPotential ν c := by
  have hsuppR : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hSR) hsuppS
  rw [circleAverage_logPotential_eq ν hsuppR c hρ]
  unfold logPotential
  refine integral_congr_ae ?_
  have hmem : ∀ᵐ t ∂ν, t ∈ S := by rwa [ae_iff]
  filter_upwards [hmem] with t ht
  have hgt : ρ < ‖c - t‖ := by
    by_contra hle
    push Not at hle
    exact hdisj (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle) ht
  have hne : c ≠ t := by intro heq; rw [heq, sub_self, norm_zero] at hgt; linarith
  rw [if_neg hne, max_eq_right (Real.log_lt_log hρ hgt).le]


lemma continuousOn_logPotential_compl {S : Set ℂ} (hS : IsCompact S)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hsupp : ν Sᶜ = 0) :
    ContinuousOn (logPotential ν) Sᶜ := by
  intro w₀ hw₀
  have hopen : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen w₀ hw₀ with ⟨r, hr, hball⟩
  rcases hS.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hSR⟩
  have hmem : ∀ᵐ t ∂ν, t ∈ S := by rwa [ae_iff]
  have hdist : ∀ z ∈ ball w₀ (r / 2), ∀ t ∈ S, r / 2 ≤ ‖z - t‖ := by
    intro z hz t ht
    have h1 : r ≤ ‖w₀ - t‖ := by
      by_contra hlt; push Not at hlt
      exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) ht
    have h2 : ‖z - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h3 : ‖w₀ - t‖ ≤ ‖w₀ - z‖ + ‖z - t‖ := norm_sub_le_norm_sub_add_norm_sub w₀ z t
    rw [norm_sub_rev w₀ z] at h3
    linarith
  set M := ‖w₀‖ + r / 2 + max R 0 + 1
  set B := max |Real.log (r / 2)| |Real.log M|
  have hcont : ContinuousAt (logPotential ν) w₀ := by
    refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun z =>
        (by fun_prop : Measurable fun t : ℂ => Real.log ‖z - t‖).aestronglyMeasurable
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r / 2))] with z hz
      filter_upwards [hmem] with t ht
      have hlo : r / 2 ≤ ‖z - t‖ := hdist z hz t ht
      have hhi : ‖z - t‖ ≤ M := by
        have htR : ‖t‖ ≤ R := by simpa using hSR ht
        have hz_le : ‖z‖ ≤ ‖w₀‖ + r / 2 := by
          have : ‖z - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have := norm_sub_norm_le z w₀; linarith
        calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ (‖w₀‖ + r / 2) + max R 0 := add_le_add hz_le (htR.trans (le_max_left R 0))
          _ ≤ M := by dsimp [M]; linarith
      have h1 : Real.log (r / 2) ≤ Real.log ‖z - t‖ := Real.log_le_log (by positivity) hlo
      have h2 : Real.log ‖z - t‖ ≤ Real.log M := Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_trans (neg_le_abs _) (le_max_left _ _))) (by linarith)
      · exact h2.trans (le_trans (le_abs_self _) (le_max_right _ _))
    · filter_upwards [hmem] with t ht
      have hne : ‖w₀ - t‖ ≠ 0 := by
        have := hdist w₀ (mem_ball_self (by positivity : 0 < r / 2)) t ht
        linarith
      exact ContinuousAt.comp (g := Real.log) (f := fun z : ℂ => ‖z - t‖)
        (Real.continuousAt_log hne) (by fun_prop)
  exact hcont.continuousWithinAt



lemma strong_min_principle_circleMVP {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {u : ℂ → ℝ} (hu_cont : ContinuousOn u U)
    (hMVP : ∀ w ∈ U, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ U ∧ circleAverage u w ρ = u w)
    {m : ℝ} (hge : ∀ w ∈ U, m ≤ u w) {w₀ : ℂ} (hw₀ : w₀ ∈ U) (hatt : u w₀ = m) :
    ∀ w ∈ U, u w = m := by
  let S : Set ℂ := {w ∈ U | u w = m}
  have hS_ne : S.Nonempty := ⟨w₀, hw₀, hatt⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwU, hwm⟩
    rcases hMVP w hwU with ⟨ρ₀, hρ₀, hball_mvp⟩
    refine ⟨ρ₀, hρ₀, fun z hz => ?_⟩
    have hz_dist : ‖z - w‖ < ρ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    by_cases hzw : z = w
    · exact hzw ▸ ⟨hwU, hwm⟩
    · set ρ := ‖z - w‖
      have hρ_pos : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
      have ⟨hcb, havg⟩ := hball_mvp ρ ⟨hρ_pos, hz_dist⟩
      have hzU : z ∈ U := hcb (by simp [Metric.mem_closedBall, dist_eq_norm, ρ])
      refine ⟨hzU, ?_⟩

      by_contra hne
      have hgt : m < u z := lt_of_le_of_ne (hge z hzU) (Ne.symm hne)

      let θ₀ := Complex.arg (z - w)
      have hmap_z : circleMap w ρ θ₀ = z := by
        unfold circleMap
        have h1 := Complex.norm_mul_exp_arg_mul_I (z - w)
        dsimp [ρ, θ₀]
        rw [h1]; ring

      set θ₁ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      have hθ₁_mem : θ₁ ∈ Set.Ico 0 (2 * Real.pi) := by
        have harg := Complex.neg_pi_lt_arg (z - w)
        have harg2 := Complex.arg_le_pi (z - w)
        dsimp [θ₁]
        split_ifs with h0
        · exact ⟨h0, by linarith [Real.pi_pos]⟩
        · push Not at h0; exact ⟨by linarith, by linarith⟩
      have hmap_z1 : circleMap w ρ θ₁ = z := by
        dsimp [θ₁]
        split_ifs
        · exact hmap_z
        · have hper : circleMap w ρ (θ₀ + 2 * Real.pi) = circleMap w ρ θ₀ := by
            simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
          rw [hper]; exact hmap_z
      have hcont_θ : Continuous (fun θ : ℝ => u (circleMap w ρ θ) - m) := by
        have hcm : Continuous (circleMap w ρ) := continuous_circleMap w ρ
        have hsub : ∀ θ : ℝ, circleMap w ρ θ ∈ U := fun θ =>
          hcb (by simp [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, abs_of_pos hρ_pos])
        exact ((hu_cont.comp_continuous hcm hsub)).sub continuous_const
      have hpos1 : 0 < u (circleMap w ρ θ₁) - m := by rw [hmap_z1]; linarith
      rcases Metric.continuousAt_iff.mp hcont_θ.continuousAt ((u (circleMap w ρ θ₁) - m) / 2) (by linarith) with ⟨δ, hδ, hδ_ball⟩

      set a := max 0 (θ₁ - δ / 2)
      set b := min (2 * Real.pi) (θ₁ + δ / 2)
      have hab : a < b := by
        have h1 : 0 < 2 * Real.pi := by positivity
        have h2 : 0 < θ₁ + δ / 2 := by linarith [hθ₁_mem.1]
        have h3 : θ₁ - δ / 2 < 2 * Real.pi := by linarith [hθ₁_mem.2]
        have h4 : θ₁ - δ / 2 < θ₁ + δ / 2 := by linarith
        exact max_lt (lt_min h1 h2) (lt_min h3 h4)
      have hsub_ivl : Set.Ioc a b ⊆ Set.Ioc 0 (2 * Real.pi) :=
        Set.Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
      have hge_ab : ∀ θ ∈ Set.Ioc a b, (u (circleMap w ρ θ₁) - m) / 2 ≤ u (circleMap w ρ θ) - m := by
        intro θ hθ
        have hdist_θ : dist θ θ₁ < δ := by
          rw [Real.dist_eq, abs_lt]
          have ha_le : θ₁ - δ / 2 ≤ a := le_max_right _ _
          have hb_le : b ≤ θ₁ + δ / 2 := min_le_right _ _
          constructor <;> linarith [hθ.1, hθ.2]
        have := hδ_ball hdist_θ
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hint_all : IntegrableOn (fun θ : ℝ => u (circleMap w ρ θ) - m) (Set.Ioc 0 (2 * Real.pi)) volume :=
        hcont_θ.integrableOn_Ioc
      have hpos_int : 0 < ∫ θ in Set.Ioc 0 (2 * Real.pi), (u (circleMap w ρ θ) - m) ∂volume := by
        have h1 : 0 < (b - a) * ((u (circleMap w ρ θ₁) - m) / 2) := mul_pos (sub_pos.mpr hab) (by linarith)
        have h2 : (b - a) * ((u (circleMap w ρ θ₁) - m) / 2) ≤
            ∫ θ in Set.Ioc a b, (u (circleMap w ρ θ) - m) ∂volume := by
          have hconst := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hint_all.mono_set hsub_ivl) measurableSet_Ioc hge_ab
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le,
            smul_eq_mul] at hconst
          exact hconst
        have h3 : ∫ θ in Set.Ioc a b, (u (circleMap w ρ θ) - m) ∂volume ≤
            ∫ θ in Set.Ioc 0 (2 * Real.pi), (u (circleMap w ρ θ) - m) ∂volume := by
          refine setIntegral_mono_set hint_all ?_ (Filter.Eventually.of_forall hsub_ivl)
          filter_upwards with θ
          have hcm : circleMap w ρ θ ∈ U :=
            hcb (by simp [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, abs_of_pos hρ_pos])
          dsimp only [Pi.zero_apply]
          linarith [hge _ hcm]
        linarith
      have hzero_int : ∫ θ in Set.Ioc 0 (2 * Real.pi), (u (circleMap w ρ θ) - m) ∂volume = 0 := by
        have hint_u : IntegrableOn (fun θ : ℝ => u (circleMap w ρ θ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
          (hcont_θ.add (continuous_const (y := m))).integrableOn_Ioc.congr
            (Filter.Eventually.of_forall fun θ => by dsimp only [Pi.add_apply]; ring)
        rw [integral_sub hint_u (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
          setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        have hca : ∫ θ in Set.Ioc 0 (2 * Real.pi), u (circleMap w ρ θ) ∂volume =
            (2 * Real.pi) * circleAverage u w ρ := by
          rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
          field_simp [Real.pi_pos.ne']
        rw [hca, havg, hwm, sub_self]
      linarith
  have hS_compl_open : IsOpen (U \ S) := by
    have heq : U \ S = U ∩ u ⁻¹' {y : ℝ | y ≠ m} := by ext z; simp [S]
    rw [heq]
    have hcont_sub := continuousOn_iff_continuous_domRestrict.mp hu_cont
    have hopen_pre : IsOpen ((U.domRestrict u) ⁻¹' {y : ℝ | y ≠ m}) :=
      isOpen_ne.preimage hcont_sub
    rw [isOpen_induced_iff] at hopen_pre
    rcases hopen_pre with ⟨V, hV_open, hV_eq⟩
    have : U ∩ u ⁻¹' {y : ℝ | y ≠ m} = U ∩ V := by
      ext z
      constructor
      · rintro ⟨hzU, hzu⟩
        have : (⟨z, hzU⟩ : U) ∈ (U.domRestrict u) ⁻¹' {y : ℝ | y ≠ m} := hzu
        rw [← hV_eq] at this
        exact ⟨hzU, this⟩
      · rintro ⟨hzU, hzV⟩
        have : (⟨z, hzU⟩ : U) ∈ ((↑) : U → ℂ) ⁻¹' V := hzV
        rw [hV_eq] at this
        exact ⟨hzU, this⟩
    rw [this]
    exact hU_open.inter hV_open
  have hdisj : Disjoint S (U \ S) := disjoint_sdiff_self_right
  have hsub : U ⊆ S ∪ (U \ S) := fun z hz => by by_cases h : z ∈ S; exact Or.inl h; exact Or.inr ⟨hz, h⟩
  have hUS_empty : (U ∩ (U \ S)) = ∅ := by
    by_contra hne
    have hne' : (U ∩ (U \ S)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hneS : (U ∩ S).Nonempty := ⟨w₀, hw₀, hw₀, hatt⟩
    rcases hU_conn.isPreconnected S (U \ S) hS_open hS_compl_open hsub hneS hne' with ⟨z, _, hzS, hzNS⟩
    exact hzNS.2 hzS
  intro w hw
  by_contra hne
  have : w ∈ U ∩ (U \ S) := ⟨hw, hw, fun h => hne h.2⟩
  rw [hUS_empty] at this
  exact this



set_option maxHeartbeats 3000000 in
lemma min_principle_compl_compact {F : Set ℂ} (hF : IsCompact F)
    {u : ℂ → ℝ} (hu_cont : Continuous u)
    (hMVP : ∀ w ∈ Fᶜ, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ Fᶜ ∧ circleAverage u w ρ = u w)
    (hinf : ∀ M : ℝ, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → M ≤ u z)
    {m : ℝ} (hF_ge : ∀ x ∈ F, m ≤ u x) :
    ∀ z : ℂ, m ≤ u z := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z₁, hz₁⟩

  obtain ⟨R₀, hR₀⟩ := hinf (m + 1)
  set R := max R₀ (‖z₁‖ + 1)
  obtain ⟨z_min, hz_min_cb, hmin_cb⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
      ⟨z₁, by simp [Metric.mem_closedBall, R]⟩ hu_cont.continuousOn
  have hmin_all : ∀ z : ℂ, u z_min ≤ u z := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · exact hmin_cb (by simpa using hz)
    · push Not at hz
      have h1 : m + 1 ≤ u z := hR₀ z (le_trans (le_max_left _ _) hz.le)
      have h2 : u z_min ≤ u z₁ := hmin_cb (by simp [Metric.mem_closedBall, R])
      linarith
  have hmin_lt : u z_min < m := lt_of_le_of_lt (hmin_all z₁) hz₁
  have hz_min_compl : z_min ∈ Fᶜ := fun hmem => by linarith [hF_ge z_min hmem]

  let W : Set ℂ := connectedComponentIn Fᶜ z_min
  have hW_sub : W ⊆ Fᶜ := connectedComponentIn_subset Fᶜ z_min
  have hW_open : IsOpen W := hF.isClosed.isOpen_compl.connectedComponentIn
  have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hz_min_compl
  have hW_mvp : ∀ w ∈ W, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ W ∧ circleAverage u w ρ = u w := by
    intro w hw
    rcases hMVP w (hW_sub hw) with ⟨ρ₀, hρ₀, h1⟩
    refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
    have ⟨hcb, havg⟩ := h1 ρ hρ
    refine ⟨?_, havg⟩
    have hcb_conn : IsConnected (closedBall w ρ) := (convex_closedBall w ρ).isConnected (nonempty_closedBall.mpr hρ.1.le)
    have hw_cb : w ∈ closedBall w ρ := mem_closedBall_self hρ.1.le
    have hcb_sub_comp : closedBall w ρ ⊆ connectedComponentIn Fᶜ w :=
      hcb_conn.isPreconnected.subset_connectedComponentIn hw_cb hcb
    have hcomp_eq : connectedComponentIn Fᶜ w = W := (connectedComponentIn_eq hw).symm
    rwa [← hcomp_eq]
  have hW_const : ∀ w ∈ W, u w = u z_min :=
    strong_min_principle_circleMVP hW_open hW_conn hu_cont.continuousOn hW_mvp
      (fun w _ => hmin_all w) (mem_connectedComponentIn hz_min_compl) rfl

  have hW_bdd : W ⊆ closedBall (0 : ℂ) R₀ := by
    intro w hw
    by_contra hnot_cb
    have hgt : R₀ < ‖w‖ := by simpa [Metric.mem_closedBall] using hnot_cb
    have h1 := hR₀ w hgt.le
    have h2 := hW_const w hw
    linarith

  have hfr_ne : (frontier W).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclopen : IsClopen W := ⟨by rw [← frontier_subset_iff_isClosed, hemp]; exact empty_subset _, hW_open⟩
    have hW_univ : W = Set.univ :=
      isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨z_min, mem_connectedComponentIn hz_min_compl⟩)
    have hbig : ((max R₀ 0 + 1 : ℝ) : ℂ) ∈ W := by rw [hW_univ]; trivial
    have hcb := hW_bdd hbig
    have hnorm : ‖((max R₀ 0 + 1 : ℝ) : ℂ)‖ = max R₀ 0 + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R₀ 0])]
    have : ‖((max R₀ 0 + 1 : ℝ) : ℂ)‖ ≤ R₀ := by simpa using hcb
    linarith [le_max_left R₀ 0]
  rcases hfr_ne with ⟨a, ha_cl, ha_not_int⟩
  have ha_not_W : a ∉ W := by rwa [hW_open.interior_eq] at ha_not_int
  have ha_F : a ∈ F := by
    by_contra ha_compl

    rcases Metric.isOpen_iff.mp hF.isClosed.isOpen_compl a ha_compl with ⟨r, hr, hball⟩
    rcases Metric.mem_closure_iff.mp ha_cl r hr with ⟨w, hwW, haw⟩
    have hball_conn : IsConnected (ball a r) := (convex_ball a r).isConnected ⟨a, mem_ball_self hr⟩
    have hball_sub : ball a r ⊆ connectedComponentIn Fᶜ w :=
      hball_conn.isPreconnected.subset_connectedComponentIn (by simpa [Metric.mem_ball, dist_comm] using haw) hball
    rw [← connectedComponentIn_eq hwW] at hball_sub
    exact ha_not_W (hball_sub (mem_ball_self hr))

  have hua : u a = u z_min := by
    have hW_level : W ⊆ {w : ℂ | u w = u z_min} := fun w hw => hW_const w hw
    have hmem : a ∈ closure {w : ℂ | u w = u z_min} := closure_mono hW_level ha_cl
    have hclosed : IsClosed {w : ℂ | u w = u z_min} := isClosed_eq hu_cont continuous_const
    rwa [hclosed.closure_eq] at hmem
  linarith [hF_ge a ha_F]






theorem evans_vasilesco {F : Set ℂ} (hF : IsCompact F)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hsuppF : ν Fᶜ = 0)
    (hnb_F : ∀ z ∈ F, logPotentialEReal ν z ≠ ⊥)
    (hcont_F : ContinuousOn (logPotential ν) F) :
    Continuous (logPotential ν) ∧
      ∀ z : ℂ, logPotentialEReal ν z = (logPotential ν z : EReal) := by
  rcases hF.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hFR⟩
  have hsuppR : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hFR) hsuppF
  have hmemF : ∀ᵐ t ∂ν, t ∈ F := by rwa [ae_iff]

  have hnb_all : ∀ z : ℂ, logPotentialEReal ν z ≠ ⊥ := by
    intro z
    by_cases hz : z ∈ F
    · exact hnb_F z hz
    ·
      rcases Metric.isOpen_iff.mp hF.isClosed.isOpen_compl z hz with ⟨r, hr, hball⟩
      rw [logPotentialEReal_ne_bot_iff ν hsuppR z]
      refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := max 0 (-Real.log r))) (measure_lt_top ν Set.univ)))
      rw [← lintegral_const (ENNReal.ofReal (max 0 (-Real.log r)))]
      refine lintegral_mono_ae ?_
      filter_upwards [hmemF] with t ht
      have hdist : r ≤ ‖z - t‖ := by
        by_contra hlt; push Not at hlt
        exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) ht
      have hne : z ≠ t := by intro heq; rw [heq, sub_self, norm_zero] at hdist; linarith
      simp only [logInvPosENN, hne, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (max_le_max_left 0 (neg_le_neg (Real.log_le_log hr hdist)))
  have heq_all : ∀ z : ℂ, logPotentialEReal ν z = (logPotential ν z : EReal) := fun z =>
    (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z)).2.2
  refine ⟨?_, heq_all⟩
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ ∈ F
  ·
    rw [Metric.continuousAt_iff]
    intro ε hε

    have husc : ∀ᶠ z in 𝓝 z₀, logPotential ν z < logPotential ν z₀ + ε := by
      have hlt : logPotentialEReal ν z₀ < ((logPotential ν z₀ + ε : ℝ) : EReal) := by
        rw [heq_all z₀, EReal.coe_lt_coe_iff]; linarith
      filter_upwards [logPotentialEReal_upperSemicontinuous ν hsuppR z₀ hlt] with z hz
      rwa [heq_all z, EReal.coe_lt_coe_iff] at hz

    have hsing : ν {z₀} = 0 :=
      (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_F z₀ hz₀)).2.1

    have hlim_ball : Tendsto (fun n : ℕ => ν (closedBall z₀ (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, closedBall z₀ (1 / ((n : ℝ) + 1))) = {z₀} := by
        ext t
        simp only [Set.mem_iInter, Metric.mem_closedBall, Set.mem_singleton_iff]
        constructor
        · intro h
          refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
          refine le_of_forall_pos_le_add fun δ hδ => ?_
          rw [zero_add]
          obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
          have h1 : 1 / ((N : ℝ) + 1) ≤ δ := by
            rw [div_le_iff₀ (by positivity)]
            have : 1 < δ * (N : ℝ) := (inv_lt_iff_one_lt_mul₀' hδ).mp hN
            nlinarith
          exact (h N).trans h1
        · rintro rfl n; simp; positivity
      have hanti : Antitone (fun n : ℕ => closedBall z₀ (1 / ((n : ℝ) + 1))) := fun m n hmn =>
        closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn))
      have h1 := tendsto_measure_iInter_atTop (fun n => (isClosed_closedBall.measurableSet).nullMeasurableSet)
        hanti ⟨0, measure_ne_top ν _⟩
      rwa [hinter, hsing] at h1
    have hlim_toReal : Tendsto (fun n : ℕ => (ν (closedBall z₀ (1 / ((n : ℝ) + 1)))).toReal) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim_ball
      simpa [Function.comp_def] using h
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp hlim_toReal).2 (ε / (3 * Real.log 2)) (by positivity)).exists
    set r := 1 / ((n₀ : ℝ) + 1)
    have hr : 0 < r := by positivity
    set B := closedBall z₀ r
    have hB_small : Real.log 2 * (ν B).toReal < ε / 3 := by
      have := (lt_div_iff₀' (by positivity : 0 < 3 * Real.log 2)).mp hn₀
      nlinarith

    let ν_out : Measure ℂ := ν.restrict Bᶜ
    have : IsFiniteMeasure ν_out := inferInstance
    have hF_out_comp : IsCompact (F \ ball z₀ r) := hF.diff isOpen_ball
    have hsupp_out : ν_out (F \ ball z₀ r)ᶜ = 0 := by
      dsimp [ν_out]
      rw [Measure.restrict_apply hF_out_comp.isClosed.isOpen_compl.measurableSet]
      have hsub : (F \ ball z₀ r)ᶜ ∩ Bᶜ ⊆ Fᶜ := by
        intro t ⟨h1, h2⟩ htF
        apply h1
        refine ⟨htF, fun htb => h2 (ball_subset_closedBall htb)⟩
      exact measure_mono_null hsub hsuppF
    have hcont_out : ContinuousAt (logPotential ν_out) z₀ := by
      have hcon := continuousOn_logPotential_compl hF_out_comp ν_out hsupp_out
      exact hcon.continuousAt (hF_out_comp.isClosed.isOpen_compl.mem_nhds (fun h => h.2 (mem_ball_self hr)))



    rcases Metric.continuousAt_iff.mp hcont_out (ε / 6) (by positivity) with ⟨δ₁, hδ₁, hball₁⟩
    rcases Metric.continuousWithinAt_iff.mp (hcont_F z₀ hz₀) (ε / 3) (by positivity) with ⟨δ₂, hδ₂, hball₂⟩
    rcases Metric.mem_nhds_iff.mp husc with ⟨δ₃, hδ₃, hball₃⟩
    set δ := min (min (δ₁ / 2) (δ₂ / 2)) δ₃
    have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) hδ₃
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have hz_upper : logPotential ν z < logPotential ν z₀ + ε :=
      hball₃ (ball_subset_ball (min_le_right _ _) hz)

    obtain ⟨z', hz'F, hz'_min⟩ := hF.exists_isMinOn ⟨z₀, hz₀⟩
      ((continuous_id.dist (continuous_const : Continuous fun _ : ℂ => z)).continuousOn)
    have hz'_dist : dist z' z ≤ dist z₀ z := hz'_min hz₀
    have hz'_z₀ : dist z' z₀ < 2 * δ := by
      have h1 : dist z' z₀ ≤ dist z' z + dist z z₀ := dist_triangle z' z z₀
      rw [dist_comm z₀ z] at hz'_dist
      have hzδ : dist z z₀ < δ := by simpa [Metric.mem_ball] using hz
      linarith
    have hz'_δ₁ : dist z' z₀ < δ₁ := lt_of_lt_of_le hz'_z₀ (by linarith [min_le_left (δ₁ / 2) (δ₂ / 2), min_le_left (min (δ₁ / 2) (δ₂ / 2)) δ₃])
    have hz'_δ₂ : dist z' z₀ < δ₂ := lt_of_lt_of_le hz'_z₀ (by linarith [min_le_right (δ₁ / 2) (δ₂ / 2), min_le_left (min (δ₁ / 2) (δ₂ / 2)) δ₃])
    have hz_δ₁ : dist z z₀ < δ₁ := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hz)
      (by linarith [min_le_left (δ₁ / 2) (δ₂ / 2), min_le_left (min (δ₁ / 2) (δ₂ / 2)) δ₃])
    have hout_z : |logPotential ν_out z - logPotential ν_out z₀| < ε / 6 := by
      simpa [Real.dist_eq] using hball₁ hz_δ₁
    have hout_z' : |logPotential ν_out z' - logPotential ν_out z₀| < ε / 6 := by
      simpa [Real.dist_eq] using hball₁ hz'_δ₁
    have hF_z' : |logPotential ν z' - logPotential ν z₀| < ε / 3 := by
      simpa [Real.dist_eq] using hball₂ hz'F hz'_δ₂

    have hint_z : Integrable (fun t : ℂ => Real.log ‖z - t‖) ν :=
      (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z)).1
    have hint_z' : Integrable (fun t : ℂ => Real.log ‖z' - t‖) ν :=
      (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z')).1
    have hsplit : ∀ w : ℂ, Integrable (fun t : ℂ => Real.log ‖w - t‖) ν →
        logPotential ν w = (∫ t in B, Real.log ‖w - t‖ ∂ν) + logPotential ν_out w := fun w hw => by
      unfold logPotential ν_out
      rw [← integral_add_compl isClosed_closedBall.measurableSet hw]
    have hB_cmp : (∫ t in B, Real.log ‖z' - t‖ ∂ν) - Real.log 2 * (ν B).toReal ≤
        ∫ t in B, Real.log ‖z - t‖ ∂ν := by
      have hae_z_ne : ∀ᵐ t ∂(ν.restrict B), z ≠ t := by
        have hsing_z := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z)).2.1
        rw [ae_iff]
        have : {t : ℂ | ¬z ≠ t} = {z} := by ext t; simp [eq_comm]
        rw [this, Measure.restrict_apply (measurableSet_singleton z)]
        exact measure_mono_null Set.inter_subset_left hsing_z
      have hae_z'_ne : ∀ᵐ t ∂(ν.restrict B), z' ≠ t := by
        have hsing_z' := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z')).2.1
        rw [ae_iff]
        have : {t : ℂ | ¬z' ≠ t} = {z'} := by ext t; simp [eq_comm]
        rw [this, Measure.restrict_apply (measurableSet_singleton z')]
        exact measure_mono_null Set.inter_subset_left hsing_z'
      have hae_F_B : ∀ᵐ t ∂(ν.restrict B), t ∈ F := by
        rw [ae_iff]
        have : {a : ℂ | a ∉ F} = Fᶜ := rfl
        rw [this, Measure.restrict_apply hF.isClosed.isOpen_compl.measurableSet]
        exact measure_mono_null Set.inter_subset_left hsuppF
      have h1 : ∫ t in B, (Real.log ‖z' - t‖ - Real.log 2) ∂ν ≤ ∫ t in B, Real.log ‖z - t‖ ∂ν := by
        refine integral_mono_ae (hint_z'.integrableOn.sub (integrable_const (Real.log 2)))
          hint_z.integrableOn ?_
        filter_upwards [hae_z_ne, hae_z'_ne, hae_F_B] with t hzt hz't htF
        have hmin_t : dist z' z ≤ dist t z := hz'_min htF
        have htri : ‖z' - t‖ ≤ 2 * ‖z - t‖ := by
          have h1' : dist z' t ≤ dist z' z + dist z t := dist_triangle z' z t
          rw [dist_comm t z] at hmin_t
          simp only [dist_eq_norm] at h1' hmin_t
          linarith
        have hpos_z : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzt)
        have hpos_z' : 0 < ‖z' - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz't)
        have hlog := Real.log_le_log hpos_z' htri
        rw [Real.log_mul (by norm_num) hpos_z.ne'] at hlog
        linarith
      rw [integral_sub hint_z'.integrableOn (integrable_const (Real.log 2)),
        setIntegral_const, Measure.real, smul_eq_mul, mul_comm (ν B).toReal] at h1
      exact h1
    have hsp_z := hsplit z hint_z
    have hsp_z' := hsplit z' hint_z'
    rw [Real.dist_eq, abs_lt]
    have h1 := (abs_lt.mp hout_z).1
    have h2 := (abs_lt.mp hout_z').2
    have h3 := (abs_lt.mp hF_z').1
    constructor <;> linarith
  ·
    exact (continuousOn_logPotential_compl hF ν hsuppF).continuousAt
      (hF.isClosed.isOpen_compl.mem_nhds hz₀)




set_option maxHeartbeats 3000000 in
theorem frostman_ge_everywhere {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) (z : ℂ) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    logPotentialEReal (toComplexMeasure μ) z ≠ ⊥ ∧
      Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure μ) ∧
      Real.log (logCap K) ≤ logPotential (toComplexMeasure μ) z := by
  intro hne μ
  let μC := toComplexMeasure μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  set D := 2 * max R 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hsuppK : μC Kᶜ = 0 := toComplexMeasure_compl_eq_zero hK.isClosed μ
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) hsuppK
  set c := Real.log (logCap K)

  let S_eq : Set ℂ := {x ∈ K | logPotentialEReal μC x = (c : EReal)}
  have hS_meas : MeasurableSet S_eq := by
    have hmeas_pos : Measurable (fun x : ℂ => ∫⁻ t : ℂ, logPosENN x t ∂μC) :=
      measurable_logPosENN.lintegral_prod_right'
    have hmeas_inv : Measurable (fun x : ℂ => ∫⁻ t : ℂ, logInvPosENN x t ∂μC) :=
      measurable_logInvPosENN.lintegral_prod_right'
    have hEq_set : S_eq = K ∩ ({x : ℂ | ∫⁻ t : ℂ, logInvPosENN x t ∂μC ≠ ⊤} ∩
        {x : ℂ | (∫⁻ t : ℂ, logPosENN x t ∂μC).toReal - (∫⁻ t : ℂ, logInvPosENN x t ∂μC).toReal = c}) := by
      ext x
      simp only [S_eq, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hxK, hU⟩
        have hnb : logPotentialEReal μC x ≠ ⊥ := hU ▸ EReal.coe_ne_bot c
        have hinv_nt : ∫⁻ t : ℂ, logInvPosENN x t ∂μC ≠ ⊤ :=
          (logPotentialEReal_ne_bot_iff μC hsuppR x).mp hnb
        have hpos_nt : ∫⁻ t : ℂ, logPosENN x t ∂μC ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μC hsuppR x).ne
        unfold logPotentialEReal at hU
        rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hinv_nt,
          ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hU
        exact ⟨hxK, hinv_nt, hU⟩
      · rintro ⟨hxK, hinv_nt, hdiff⟩
        refine ⟨hxK, ?_⟩
        have hpos_nt : ∫⁻ t : ℂ, logPosENN x t ∂μC ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μC hsuppR x).ne
        unfold logPotentialEReal
        rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hinv_nt,
          ← EReal.coe_sub, hdiff]
    rw [hEq_set]
    exact hK.measurableSet.inter
      ((measurableSet_eq_fun hmeas_inv measurable_const).compl.inter
        (measurableSet_eq_fun ((ENNReal.measurable_toReal.comp hmeas_pos).sub
          (ENNReal.measurable_toReal.comp hmeas_inv)) measurable_const))
  have hS_full : μC S_eqᶜ = 0 := by
    have hae := frostman_ae_eq_self hK hcap
    have hmem : ∀ᵐ x ∂μC, x ∈ K := by rwa [ae_iff]
    change μC {x : ℂ | ¬x ∈ S_eq} = 0
    rw [← ae_iff]
    filter_upwards [hmem, hae] with x hxK hxeq
    exact ⟨hxK, hxeq⟩
  have hS_mass : μC S_eq = 1 := by
    have h1 := measure_add_measure_compl hS_meas (μ := μC)
    rw [hS_full, add_zero, measure_univ] at h1
    exact h1

  have hex_comp : ∀ n : ℕ, ∃ F : Set ℂ, F ⊆ S_eq ∧ IsCompact F ∧
      μC (S_eq \ F) < ((n : ℝ≥0∞) + 2)⁻¹ := by
    intro n
    have hpos : ((n : ℝ≥0∞) + 2)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, by simp⟩)
    exact hS_meas.exists_isCompact_sdiff_lt (measure_ne_top μC S_eq) hpos
  choose G hG_sub hG_comp hG_diff using hex_comp
  let F : ℕ → Set ℂ := fun n => ⋃ k ≤ n, G k
  have hF_mono : Monotone F := by
    intro m n hmn x hx
    dsimp [F] at hx ⊢
    rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxG⟩
    exact Set.mem_iUnion₂.mpr ⟨k, hk.trans hmn, hxG⟩
  have hF_sub : ∀ n : ℕ, F n ⊆ S_eq := fun n => Set.iUnion₂_subset fun k _ => hG_sub k
  have hF_comp : ∀ n : ℕ, IsCompact (F n) := fun n =>
    (Set.finite_le_nat n).isCompact_biUnion fun k _ => hG_comp k
  have hF_diff : ∀ n : ℕ, μC (F n)ᶜ < ((n : ℝ≥0∞) + 2)⁻¹ := fun n => by
    have hsub : (F n)ᶜ ⊆ (S_eq \ G n) ∪ S_eqᶜ := by
      intro x hx
      by_cases hS : x ∈ S_eq
      · left; exact ⟨hS, fun hGn => hx (Set.mem_iUnion₂.mpr ⟨n, le_rfl, hGn⟩)⟩
      · right; exact hS
    calc μC (F n)ᶜ ≤ μC ((S_eq \ G n) ∪ S_eqᶜ) := measure_mono hsub
      _ ≤ μC (S_eq \ G n) + μC S_eqᶜ := measure_union_le _ _
      _ = μC (S_eq \ G n) := by rw [hS_full, add_zero]
      _ < ((n : ℝ≥0∞) + 2)⁻¹ := hG_diff n

  have hFn_bound : ∀ n : ℕ,
      let ν := μC.restrict (F n)
      (∀ w : ℂ, Integrable (fun t : ℂ => Real.log ‖w - t‖) ν ∧
        (ν Set.univ).toReal * Real.log D - logPotential ν w ≤ Real.log D - c) := by
    intro n ν
    have hFn_K : F n ⊆ K := fun x hx => (hF_sub n hx).1
    have hsupp_ν : ν (F n)ᶜ = 0 := by
      dsimp [ν]
      rw [Measure.restrict_apply (hF_comp n).isClosed.isOpen_compl.measurableSet,
        Set.compl_inter_self, measure_empty]
    have hsupp_νR : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (hFn_K.trans hKR)) hsupp_ν
    let ν' : Measure ℂ := μC.restrict (F n)ᶜ
    have hsupp_ν'R : ν' (closedBall (0 : ℂ) R)ᶜ = 0 := by
      dsimp [ν']
      rw [Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
      exact measure_mono_null Set.inter_subset_left hsuppR
    have hμ_split : μC = ν + ν' :=
      (Measure.restrict_add_restrict_compl (hF_comp n).measurableSet).symm

    have hnb_pair : ∀ x ∈ F n,
        logPotentialEReal ν x ≠ ⊥ ∧ logPotentialEReal ν' x ≠ ⊥ ∧
          logPotential ν x + logPotential ν' x = c := by
      intro x hx
      have hsum : logPotentialEReal ν x + logPotentialEReal ν' x = (c : EReal) := by
        rw [← logPotentialEReal_add_measure ν ν' hsupp_νR hsupp_ν'R x, ← hμ_split]
        exact (hF_sub n hx).2
      have hnb1 : logPotentialEReal ν x ≠ ⊥ := by
        intro hbot
        rw [hbot, EReal.bot_add] at hsum
        exact EReal.coe_ne_bot c hsum.symm
      have hnb2 : logPotentialEReal ν' x ≠ ⊥ := by
        intro hbot
        rw [hbot, EReal.add_bot] at hsum
        exact EReal.coe_ne_bot c hsum.symm
      have heq1 := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR hnb1).2.2
      have heq2 := (integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R hnb2).2.2
      rw [heq1, heq2, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsum
      exact ⟨hnb1, hnb2, hsum⟩

    have hcont_Fn : ContinuousOn (logPotential ν) (F n) := by
      intro x hx
      rw [Metric.continuousWithinAt_iff]
      intro ε hε

      have h1 : ∀ᶠ w in 𝓝 x, logPotentialEReal ν w < ((logPotential ν x + ε : ℝ) : EReal) :=
        logPotentialEReal_upperSemicontinuous ν hsupp_νR x (by
          rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR (hnb_pair x hx).1).2.2,
            EReal.coe_lt_coe_iff]; linarith)

      have h2 : ∀ᶠ w in 𝓝 x, logPotentialEReal ν' w < ((logPotential ν' x + ε : ℝ) : EReal) :=
        logPotentialEReal_upperSemicontinuous ν' hsupp_ν'R x (by
          rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair x hx).2.1).2.2,
            EReal.coe_lt_coe_iff]; linarith)
      rcases Metric.mem_nhds_iff.mp (h1.and h2) with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun y hyF hyx => ?_⟩
      have ⟨hy1, hy2⟩ := hball hyx
      rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR (hnb_pair y hyF).1).2.2,
        EReal.coe_lt_coe_iff] at hy1
      rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair y hyF).2.1).2.2,
        EReal.coe_lt_coe_iff] at hy2
      have hsum_x := (hnb_pair x hx).2.2
      have hsum_y := (hnb_pair y hyF).2.2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

    have ⟨hcont_ν, heq_ν⟩ := evans_vasilesco (hF_comp n) ν hsupp_ν (fun x hx => (hnb_pair x hx).1) hcont_Fn

    let u : ℂ → ℝ := fun w => logPotential ν w - (ν Set.univ).toReal * Real.log D
    have hu_cont : Continuous u := hcont_ν.sub continuous_const
    have hu_Fn : ∀ x ∈ F n, c - Real.log D ≤ u x := by
      intro x hx

      have hν'_le : logPotential ν' x ≤ (ν' Set.univ).toReal * Real.log D := by
        have hint' := (integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair x hx).2.1).1
        have hmem' : ∀ᵐ t ∂ν', t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
        have hsing' := (integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair x hx).2.1).2.1
        have hne' : ∀ᵐ t ∂ν', x ≠ t := by
          rw [ae_iff]; have : {t : ℂ | ¬x ≠ t} = {x} := by ext t; simp [eq_comm]
          rwa [this]
        calc logPotential ν' x = ∫ t : ℂ, Real.log ‖x - t‖ ∂ν' := rfl
          _ ≤ ∫ _t : ℂ, Real.log D ∂ν' := by
              refine integral_mono_ae hint' (integrable_const _) ?_
              filter_upwards [hmem', hne'] with t ht hxt
              have hxR : ‖x‖ ≤ R := by simpa using hKR (hFn_K hx)
              have htR : ‖t‖ ≤ R := by simpa using ht
              have hle : ‖x - t‖ ≤ D := calc
                ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
                _ ≤ R + R := add_le_add hxR htR
                _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
              exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hxt)) hle
          _ = (ν' Set.univ).toReal * Real.log D := by simp [Measure.real]
      have hmass_sum : (ν Set.univ).toReal + (ν' Set.univ).toReal = 1 := by
        have h1 : ν Set.univ + ν' Set.univ = 1 := by
          have := congr_arg (fun m : Measure ℂ => m Set.univ) hμ_split
          simpa using this.symm
        have := congr_arg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν' _), ENNReal.toReal_one] at this
      have hsum_x := (hnb_pair x hx).2.2
      dsimp [u]
      nlinarith

    have hν_pos : 0 < (ν Set.univ).toReal := by
      have hlt1 : μC (F n)ᶜ < 1 := (hF_diff n).trans_le (by
        have : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 2 := by
          have : (1 : ℕ) ≤ n + 2 := by omega
          exact_mod_cast this
        exact ENNReal.inv_le_one.mpr this)
      have hsum1 : ν Set.univ + μC (F n)ᶜ = 1 := by
        dsimp [ν]; rw [Measure.restrict_apply_univ, measure_add_measure_compl (hF_comp n).measurableSet, measure_univ]
      have hν_ne0 : ν Set.univ ≠ 0 := by
        intro h0; rw [h0, zero_add] at hsum1; exact hlt1.ne hsum1
      exact ENNReal.toReal_pos hν_ne0 (measure_ne_top ν _)

    have hu_inf : ∀ M : ℝ, ∃ R₁ : ℝ, ∀ w : ℂ, R₁ ≤ ‖w‖ → M ≤ u w := by
      intro M
      set K_r := max R 0 + Real.exp ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) + 1
      refine ⟨K_r, fun w hw => ?_⟩
      have hmem : ∀ᵐ t ∂ν, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
      have hint_w := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR
        (heq_ν w ▸ EReal.coe_ne_bot _)).1
      have hge_w : (ν Set.univ).toReal * ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) ≤
          logPotential ν w := by
        calc (ν Set.univ).toReal * ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal)
            = ∫ _t : ℂ, ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) ∂ν := by
                simp [Measure.real]
          _ ≤ ∫ t : ℂ, Real.log ‖w - t‖ ∂ν := by
              refine integral_mono_ae (integrable_const _) hint_w ?_
              filter_upwards [hmem] with t ht
              have htR : ‖t‖ ≤ R := by simpa using ht
              have hsub : Real.exp ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) ≤ ‖w - t‖ := by
                have h1 := norm_sub_norm_le w t
                dsimp [K_r] at hw
                linarith [htR.trans (le_max_left R 0)]
              rw [← Real.log_exp ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal)]
              exact Real.log_le_log (Real.exp_pos _) hsub
      rw [mul_div_cancel₀ _ hν_pos.ne'] at hge_w
      dsimp [u]; linarith

    have hu_mvp : ∀ w ∈ (F n)ᶜ, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
        closedBall w ρ ⊆ (F n)ᶜ ∧ circleAverage u w ρ = u w := by
      intro w hw
      rcases Metric.isOpen_iff.mp (hF_comp n).isClosed.isOpen_compl w hw with ⟨ρ₀, hρ₀, hball⟩
      refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
      have hcb : closedBall w ρ ⊆ (F n)ᶜ := (closedBall_subset_ball hρ.2).trans hball
      refine ⟨hcb, ?_⟩
      have hca := circleAverage_logPotential_off_support ν (hFn_K.trans hKR) hsupp_ν hρ.1 hcb
      dsimp [u]
      rw [circleAverage_fun_sub (hcont_ν.continuousOn.circleIntegrable hρ.1.le)
        (continuousOn_const.circleIntegrable hρ.1.le), hca, circleAverage_const]
    have hu_all := min_principle_compl_compact (hF_comp n) hu_cont hu_mvp hu_inf hu_Fn
    intro w
    have hint_w := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR
      (heq_ν w ▸ EReal.coe_ne_bot _)).1
    refine ⟨hint_w, ?_⟩
    have := hu_all w
    dsimp [u] at this
    linarith

  set M_z := 2 * max (max R ‖z‖) 1
  have hMz_ge_D : D ≤ M_z := by
    dsimp [D, M_z]
    gcongr
    exact le_max_left R ‖z‖
  have hlogMz_ge : Real.log D ≤ Real.log M_z := Real.log_le_log (by linarith) hMz_ge_D
  have hlogMz_nn : 0 ≤ Real.log M_z := le_trans hlogD_nn hlogMz_ge
  have hFn_K_bound : ∀ n : ℕ,
      ∫⁻ t in F n, logKernelENN M_z z t ∂μC ≤
        ENNReal.ofReal (Real.log D - c + (Real.log M_z - Real.log D) * (μC (F n)).toReal) := by
    intro n
    let ν := μC.restrict (F n)
    have hFn_K : F n ⊆ K := fun x hx => (hF_sub n hx).1
    have hsupp_νR : ν (closedBall (0 : ℂ) R)ᶜ = 0 := by
      dsimp [ν]
      rw [Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
      exact measure_mono_null Set.inter_subset_left hsuppR
    have hrep := logPotentialEReal_eq_sub_lintegral_logKernelENN ν hsupp_νR (M := ‖z‖) le_rfl
    have ⟨hint_z, hbd_z⟩ := hFn_bound n z
    have hnb_z : logPotentialEReal ν z ≠ ⊥ := by
      rw [logPotentialEReal_ne_bot_iff ν hsupp_νR z]



      by_cases hz : z ∈ F n
      · intro htop
        have hsum : logPotentialEReal μC z = (c : EReal) := (hF_sub n hz).2
        have hμ_le : ∫⁻ t : ℂ, logInvPosENN z t ∂ν ≤ ∫⁻ t : ℂ, logInvPosENN z t ∂μC :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        rw [htop] at hμ_le
        have hμ_top : ∫⁻ t : ℂ, logInvPosENN z t ∂μC = ⊤ := top_unique hμ_le
        have hbot : logPotentialEReal μC z = ⊥ := by
          by_contra hne; exact ((logPotentialEReal_ne_bot_iff μC hsuppR z).mp hne) hμ_top
        rw [hbot] at hsum; exact EReal.coe_ne_bot c hsum.symm
      · rcases Metric.isOpen_iff.mp (hF_comp n).isClosed.isOpen_compl z hz with ⟨r, hr, hball⟩
        refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := max 0 (-Real.log r))) (measure_lt_top ν Set.univ)))
        rw [← lintegral_const (ENNReal.ofReal (max 0 (-Real.log r)))]
        refine lintegral_mono_ae ?_
        have hmem_Fn : ∀ᵐ t ∂ν, t ∈ F n := ae_restrict_mem (hF_comp n).measurableSet
        filter_upwards [hmem_Fn] with t ht
        have hdist : r ≤ ‖z - t‖ := by
          by_contra hlt; push Not at hlt
          exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) ht
        have hne : z ≠ t := by intro heq; rw [heq, sub_self, norm_zero] at hdist; linarith
        simp only [logInvPosENN, hne, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (max_le_max_left 0 (neg_le_neg (Real.log_le_log hr hdist)))
    have heq_z := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR hnb_z).2.2
    rw [heq_z] at hrep
    set Kval := ∫⁻ t : ℂ, logKernelENN M_z z t ∂ν
    have hK_nt : Kval ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, ereal_coe_sub_top] at hrep
      exact EReal.coe_ne_bot _ hrep
    rw [ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep
    have hK_real : Kval.toReal ≤ Real.log D - c + (Real.log M_z - Real.log D) * (μC (F n)).toReal := by
      have hmass : (ν Set.univ).toReal = (μC (F n)).toReal := by simp [ν]
      rw [hmass] at hrep hbd_z
      linarith
    calc Kval = ENNReal.ofReal Kval.toReal := (ENNReal.ofReal_toReal hK_nt).symm
      _ ≤ ENNReal.ofReal (Real.log D - c + (Real.log M_z - Real.log D) * (μC (F n)).toReal) :=
            ENNReal.ofReal_le_ofReal hK_real

  have hunion_full : μC (⋃ n : ℕ, F n)ᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt (ε : ℝ)⁻¹
    have hN_le : ((N : ℝ≥0∞) + 2)⁻¹ ≤ (ε : ℝ≥0∞) := by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have h1 : ((N : ℝ) + 2)⁻¹ ≤ (ε : ℝ) := by
        rw [inv_le_comm₀ (by positivity) hε_pos]; linarith
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg N) (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat] at h2
      exact h2
    have hsub : (⋃ n : ℕ, F n)ᶜ ⊆ (F N)ᶜ := Set.compl_subset_compl.mpr (Set.subset_iUnion F N)
    exact (measure_mono hsub).trans ((hF_diff N).le.trans hN_le)
  have hK_total : ∫⁻ t : ℂ, logKernelENN M_z z t ∂μC ≤ ENNReal.ofReal (Real.log M_z - c) := by
    have hmeas_ind : ∀ n : ℕ, Measurable (fun t : ℂ => (F n).indicator (fun t => logKernelENN M_z z t) t) :=
      fun n => ((measurable_logKernelENN M_z).comp (measurable_const.prodMk measurable_id)).indicator
        (hF_comp n).measurableSet
    have hmono_ind : Monotone (fun (n : ℕ) (t : ℂ) => (F n).indicator (fun t => logKernelENN M_z z t) t) := by
      intro m n hmn t
      dsimp only
      by_cases hm : t ∈ F m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hF_mono hmn hm)]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    have hsup_eq : ∀ᵐ t ∂μC, (⨆ n : ℕ, (F n).indicator (fun t => logKernelENN M_z z t) t) =
        logKernelENN M_z z t := by
      have hmem : ∀ᵐ t ∂μC, t ∈ ⋃ n : ℕ, F n := by rwa [ae_iff]
      filter_upwards [hmem] with t ht
      rcases Set.mem_iUnion.mp ht with ⟨n₀, hn₀⟩
      refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ t) ?_
      exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
    calc ∫⁻ t : ℂ, logKernelENN M_z z t ∂μC
        = ∫⁻ t : ℂ, (⨆ n : ℕ, (F n).indicator (fun t => logKernelENN M_z z t) t) ∂μC :=
            (lintegral_congr_ae hsup_eq).symm
      _ = ⨆ n : ℕ, ∫⁻ t : ℂ, (F n).indicator (fun t => logKernelENN M_z z t) t ∂μC :=
            lintegral_iSup hmeas_ind hmono_ind
      _ = ⨆ n : ℕ, ∫⁻ t in F n, logKernelENN M_z z t ∂μC := by
            congr 1; ext n; exact lintegral_indicator (hF_comp n).measurableSet _
      _ ≤ ENNReal.ofReal (Real.log M_z - c) := by
            refine iSup_le fun n => (hFn_K_bound n).trans (ENNReal.ofReal_le_ofReal ?_)
            have hle1 : (μC (F n)).toReal ≤ 1 := by
              have : μC (F n) ≤ 1 := by rw [← measure_univ (μ := μC)]; exact measure_mono (Set.subset_univ _)
              exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr this |>.trans_eq ENNReal.toReal_one
            nlinarith

  have hrep_all := logPotentialEReal_eq_sub_lintegral_logKernelENN μC hsuppR (M := ‖z‖) le_rfl
  simp only [measure_univ, ENNReal.toReal_one, one_mul] at hrep_all
  have hK_nt : ∫⁻ t : ℂ, logKernelENN M_z z t ∂μC ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hK_total ENNReal.ofReal_lt_top)
  have hnb : logPotentialEReal μC z ≠ ⊥ := by
    rw [hrep_all, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  have ⟨hint, _, heq⟩ := integrable_and_eq_of_logPotentialEReal_ne_bot μC hsuppR hnb
  refine ⟨hnb, hint, ?_⟩
  rw [heq, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep_all
  have htoReal : (∫⁻ t : ℂ, logKernelENN M_z z t ∂μC).toReal ≤ Real.log M_z - c := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_total
    by_cases hsign : 0 ≤ Real.log M_z - c
    · rwa [ENNReal.toReal_ofReal hsign] at h1
    · push Not at hsign

      have hcap_le_D : logCap K ≤ D := by
        rw [← compactTransfiniteDiam_eq_logCap hK hne]
        refine (compactTransfiniteDiam_le_nthDiam hne le_rfl).trans (csSup_le ?_ ?_)
        · rcases hne with ⟨x₀, hx₀⟩; exact ⟨_, fun _ => x₀, fun _ => hx₀, rfl⟩
        · rintro r ⟨w, hwK, rfl⟩
          have h01 : ‖w 0 - w 1‖ ≤ D := by
            have h1' : ‖w 0‖ ≤ R := by simpa using hKR (hwK 0)
            have h2' : ‖w 1‖ ≤ R := by simpa using hKR (hwK 1)
            calc ‖w 0 - w 1‖ ≤ ‖w 0‖ + ‖w 1‖ := norm_sub_le _ _
              _ ≤ R + R := add_le_add h1' h2'
              _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
          have hvp2 : vandermondeProd w = ‖w 0 - w 1‖ := by
            unfold vandermondeProd; rw [Fin.prod_univ_two]
            have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
            have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
            rw [hf0, hf1]; simp
          rw [hvp2, show (2 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 by norm_num, Real.rpow_one]
          exact h01
      have : c ≤ Real.log M_z := (Real.log_le_log hcap hcap_le_D).trans hlogMz_ge
      linarith
  linarith



theorem frostman_gt_on_extDomain {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    {w : ℂ} (hw : w ∈ extDomain K) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    Real.log (logCap K) < logPotential (toComplexMeasure μ) w := by
  intro hne μ
  let μC := toComplexMeasure μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsuppK : μC Kᶜ = 0 := toComplexMeasure_compl_eq_zero hK.isClosed μ
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) hsuppK
  have hge_all : ∀ z : ℂ, Real.log (logCap K) ≤ logPotential μC z := fun z =>
    (frostman_ge_everywhere hK hcap z).2.2
  by_contra hle
  push Not at hle
  have heq : logPotential μC w = Real.log (logCap K) := le_antisymm hle (hge_all w)
  have hΩ_open : IsOpen (extDomain K) := isOpen_extDomain hK
  have hΩ_conn : IsConnected (extDomain K) := isConnected_extDomain hK.isBounded
  have hΩ_sub : extDomain K ⊆ Kᶜ := fun _ hz => hz.1
  have hcont : ContinuousOn (logPotential μC) (extDomain K) :=
    (continuousOn_logPotential_compl hK μC hsuppK).mono hΩ_sub
  have hmvp : ∀ z ∈ extDomain K, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall z ρ ⊆ extDomain K ∧ circleAverage (logPotential μC) z ρ = logPotential μC z := by
    intro z hz
    rcases Metric.isOpen_iff.mp hΩ_open z hz with ⟨ρ₀, hρ₀, hball⟩
    refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
    have hcb : closedBall z ρ ⊆ extDomain K := (closedBall_subset_ball hρ.2).trans hball
    exact ⟨hcb, circleAverage_logPotential_off_support μC hKR hsuppK hρ.1 (hcb.trans hΩ_sub)⟩
  have hconst := strong_min_principle_circleMVP hΩ_open hΩ_conn hcont hmvp
    (fun z _ => hge_all z) hw heq

  set M := max R 0 + Real.exp (Real.log (logCap K) + 1) + 1
  set z_big : ℂ := (M : ℂ)
  have hz_big_norm : ‖z_big‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [M]; positivity)]
  have hz_big_Ω : z_big ∈ extDomain K := by
    have hgtR : R < ‖z_big‖ := by rw [hz_big_norm]; dsimp [M]; linarith [le_max_left R 0, Real.exp_pos (Real.log (logCap K) + 1)]
    have hsub_compl : {z : ℂ | R < ‖z‖} ⊆ Kᶜ := fun z hz hK_mem => by
      have hz' : R < ‖z‖ := hz
      have : ‖z‖ ≤ R := by simpa using hKR hK_mem
      linarith
    refine ⟨hsub_compl hgtR, fun hbdd => ?_⟩
    have hsub_cc : {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn Kᶜ z_big :=
      (isConnected_compl_closedBall R).isPreconnected.subset_connectedComponentIn hgtR hsub_compl
    rcases hbdd.subset_closedBall (0 : ℂ) with ⟨B, hB⟩
    set w' : ℂ := ((max R (max B 0) + 1 : ℝ) : ℂ)
    have hw'_pos : 0 < max R (max B 0) + 1 := by
      have h1 : (0 : ℝ) ≤ max B 0 := le_max_right B 0
      have h2 : max B 0 ≤ max R (max B 0) := le_max_right R _
      linarith
    have hw'_norm : ‖w'‖ = max R (max B 0) + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw'_pos]
    have hw'_mem : w' ∈ {z : ℂ | R < ‖z‖} := by
      change R < ‖w'‖; rw [hw'_norm]; linarith [le_max_left R (max B 0)]
    have hw'_le : ‖w'‖ ≤ B := by simpa using hB (hsub_cc hw'_mem)
    rw [hw'_norm] at hw'_le
    linarith [le_max_left B (0 : ℝ), le_max_right R (max B 0)]
  have hint_big := (frostman_ge_everywhere hK hcap z_big).2.1
  have hmem : ∀ᵐ t ∂μC, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hge_big : Real.log (logCap K) + 1 ≤ logPotential μC z_big := by
    calc Real.log (logCap K) + 1
        = ∫ _t : ℂ, (Real.log (logCap K) + 1) ∂μC := by simp
      _ ≤ ∫ t : ℂ, Real.log ‖z_big - t‖ ∂μC := by
          refine integral_mono_ae (integrable_const _) hint_big ?_
          filter_upwards [hmem] with t ht
          have htR : ‖t‖ ≤ R := by simpa using ht
          have hsub : Real.exp (Real.log (logCap K) + 1) ≤ ‖z_big - t‖ := by
            have := norm_sub_norm_le z_big t
            rw [hz_big_norm] at this
            dsimp [M] at this
            linarith [htR.trans (le_max_left R 0)]
          rw [← Real.log_exp (Real.log (logCap K) + 1)]
          exact Real.log_le_log (Real.exp_pos _) hsub
  have := hconst z_big hz_big_Ω
  linarith





theorem equilibMeasure_polyHull_interior_eq_zero {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let H := polyHull K
    let hH := isCompact_polyHull hK
    let hHne : H.Nonempty := ((logCap_pos_iff hK).mp hcap).1.mono (subset_polyHull K)
    toComplexMeasure (equilibMeasure hH hHne) (interior H) = 0 := by
  intro H hH hHne
  have hcapH : 0 < logCap H := by
    have hKne := ((logCap_pos_iff hK).mp hcap).1
    have hmono : logCap K ≤ logCap H := by
      rw [← compactTransfiniteDiam_eq_logCap hK hKne, ← compactTransfiniteDiam_eq_logCap hH hHne]
      exact compactTransfiniteDiam_mono (subset_polyHull K) hKne hH.isBounded
    exact lt_of_lt_of_le hcap hmono
  let μ := equilibMeasure hH hHne
  let μC := toComplexMeasure μ
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsuppH : μC Hᶜ = 0 := toComplexMeasure_compl_eq_zero hH.isClosed μ
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) hsuppH
  set c := Real.log (logCap H)
  have hge_all : ∀ z : ℂ, c ≤ logPotential μC z := fun z => (frostman_ge_everywhere hH hcapH z).2.2
  have hae_le : ∀ᵐ z ∂(volume.restrict H), logPotential μC z ≤ c := frostman_ae_le_volume hH hcapH

  have hball_zero : ∀ z₀ ∈ interior H, ∀ ρ₂ > 0, closedBall z₀ ρ₂ ⊆ interior H →
      μC (ball z₀ (ρ₂ / 4)) = 0 := by
    intro z₀ _ ρ₂ hρ₂ hcb
    have hcb_H : closedBall z₀ ρ₂ ⊆ H := hcb.trans interior_subset

    have hae_eq : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ₂)), logPotential μC z = c := by
      have hae_le_b : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ₂)), logPotential μC z ≤ c :=
        ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hcb_H) hae_le
      filter_upwards [hae_le_b] with z hz
      exact le_antisymm hz (hge_all z)

    let g : ℂ → ℝ := fun w => logPotential μC (z₀ + w) - c
    have hg_ae0 : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) ρ₂)), g w = 0 := by
      have hmap : Measure.map (fun w : ℂ => z₀ + w) (volume.restrict (ball (0 : ℂ) ρ₂)) =
          volume.restrict (ball z₀ ρ₂) := by
        have h1 : Measure.map (fun w : ℂ => z₀ + w) volume = volume := map_add_left_eq_self volume z₀
        have hadd_m : Measurable (fun w : ℂ => z₀ + w) := measurable_const.add measurable_id
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply hadd_m hs, Measure.restrict_apply (hadd_m hs), Measure.restrict_apply hs]
        have hpre : (fun w : ℂ => z₀ + w) ⁻¹' s ∩ ball (0 : ℂ) ρ₂ =
            (fun w : ℂ => z₀ + w) ⁻¹' (s ∩ ball z₀ ρ₂) := by
          ext w; simp [Metric.mem_ball, dist_eq_norm]
        rw [hpre, ← Measure.map_apply hadd_m (hs.inter isOpen_ball.measurableSet), h1]
      have h2 : ∀ᵐ z ∂(Measure.map (fun w : ℂ => z₀ + w) (volume.restrict (ball (0 : ℂ) ρ₂))),
          logPotential μC z - c = 0 := by
        rw [hmap]; filter_upwards [hae_eq] with z hz; linarith
      exact ae_of_ae_map (continuous_const.add continuous_id).aemeasurable h2

    have hmeas_U : Measurable (logPotential μC) :=
      ((by fun_prop : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖).stronglyMeasurable.integral_prod_right').measurable
    have hpolar_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)),
        g (Complex.equivRealProdCLM.symm (polarCoord.symm p)) = 0 := by
      have hmeas_g : Measurable g := (hmeas_U.comp (measurable_const.add measurable_id)).sub measurable_const
      have hmeas_ne : MeasurableSet {a : ℂ | ¬g a = 0} := (measurableSet_eq_fun hmeas_g measurable_const).compl
      have hzero_set : volume {w ∈ ball (0 : ℂ) ρ₂ | g w ≠ 0} = 0 := by
        have h1 := ae_iff.mp hg_ae0
        rw [Measure.restrict_apply hmeas_ne] at h1
        have hEq : {w ∈ ball (0 : ℂ) ρ₂ | g w ≠ 0} = {a : ℂ | ¬g a = 0} ∩ ball (0 : ℂ) ρ₂ := by
          ext w; simp [and_comm]
        rwa [hEq]
      let E_set : Set ℂ := {w ∈ ball (0 : ℂ) ρ₂ | g w ≠ 0}
      have hmeas_E : MeasurableSet E_set := isOpen_ball.measurableSet.inter hmeas_ne
      have hE_ind : ∫⁻ p : ℝ × ℝ in Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * (E_set.indicator (fun _ => (1 : ℝ≥0∞))
            (Complex.equivRealProdCLM.symm (polarCoord.symm p))) ∂volume = 0 := by
        have hsub : Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
          intro p hp; exact ⟨hp.1.1, hp.2⟩
        have hle : ∫⁻ p : ℝ × ℝ in Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal p.1 * (E_set.indicator (fun _ => (1 : ℝ≥0∞))
              (Complex.equivRealProdCLM.symm (polarCoord.symm p))) ∂volume ≤
            ∫⁻ p : ℝ × ℝ in polarCoord.target,
              ENNReal.ofReal p.1 * (E_set.indicator (fun _ => (1 : ℝ≥0∞))
                (Complex.equivRealProdCLM.symm (polarCoord.symm p))) ∂volume :=
          lintegral_mono_set hsub
        refine le_antisymm (hle.trans ?_) bot_le
        have hpol := lintegral_comp_polarCoord_symm
          (fun q : ℝ × ℝ => E_set.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.equivRealProdCLM.symm q))
        simp_rw [← smul_eq_mul]
        rw [hpol]
        have hmp := Complex.volume_preserving_equiv_real_prod.symm
        change ∫⁻ p : ℝ × ℝ, E_set.indicator (fun _ => (1 : ℝ≥0∞))
          (Complex.measurableEquivRealProd.symm p) ∂volume ≤ 0
        rw [hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
        rw [lintegral_indicator hmeas_E, lintegral_const, Measure.restrict_apply_univ, one_mul, hzero_set]
      have hae_0 := (lintegral_eq_zero_iff (by
        exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
          ((measurable_const.indicator hmeas_E).comp
            (Complex.equivRealProdCLM.symm.continuous.measurable.comp continuous_polarCoord_symm.measurable)))).mp hE_ind
      filter_upwards [hae_0, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hpmem
      have hr_pos : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hpmem.1.1).ne'
      have hind0 : E_set.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.equivRealProdCLM.symm (polarCoord.symm p)) = 0 :=
        (mul_eq_zero.mp hp).resolve_left hr_pos
      have hnotE : Complex.equivRealProdCLM.symm (polarCoord.symm p) ∉ E_set := by
        intro hmem; simp at hind0; exact hind0 hmem
      have hin_ball : Complex.equivRealProdCLM.symm (polarCoord.symm p) ∈ ball (0 : ℂ) ρ₂ := by
        rw [mem_ball_zero_iff]
        have hnorm : ‖Complex.equivRealProdCLM.symm (polarCoord.symm p)‖ = p.1 := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]
          simp only [polarCoord_symm_apply, Complex.equivRealProdCLM_symm_apply,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, mul_one, zero_add]
          have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            have := Real.cos_sq_add_sin_sq p.2; nlinarith
          rw [hsq, Real.sqrt_sq hpmem.1.1.le]
        rw [hnorm]; exact hpmem.1.2
      by_contra hne
      exact hnotE ⟨hin_ball, hne⟩

    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict] at hpolar_ae
    have hae_r := Measure.ae_ae_of_ae_prod hpolar_ae
    have hcirc_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 ρ₂)),
        circleAverage (logPotential μC) z₀ r = c := by
      filter_upwards [hae_r, ae_restrict_mem measurableSet_Ioo] with r hr hrmem
      have hmap_eq : ∀ θ : ℝ, z₀ + Complex.equivRealProdCLM.symm (polarCoord.symm (r, θ)) =
          circleMap z₀ r θ := fun θ => by
        apply Complex.ext <;>
          simp [circleMap, polarCoord_symm_apply, Complex.exp_ofReal_mul_I,
            Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have hr_eq : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi)),
          logPotential μC (circleMap z₀ r θ) = c := by
        filter_upwards [hr] with θ hθ
        have : logPotential μC (z₀ + Complex.equivRealProdCLM.symm (polarCoord.symm (r, θ))) - c = 0 := hθ
        rw [hmap_eq θ] at this; linarith
      have hr_ioc : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
          logPotential μC (circleMap z₀ r θ) = c := by
        have hIoo_ae : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume] Set.Ioc (-Real.pi) Real.pi := Ioo_ae_eq_Ioc
        rwa [← Measure.restrict_congr_set hIoo_ae]
      have hper : Function.Periodic (fun θ : ℝ => logPotential μC (circleMap z₀ r θ)) (2 * Real.pi) :=
        fun θ => by
          dsimp only
          have : circleMap z₀ r (θ + 2 * Real.pi) = circleMap z₀ r θ := by
            simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
          rw [this]
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [h2, zero_add] at h1
      rw [circleAverage_def, smul_eq_mul, ← h1,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        integral_congr_ae hr_ioc, setIntegral_const, Measure.real, Real.volume_Ioc,
        show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      field_simp [Real.pi_pos.ne']

    have hex_r1 : ∃ r₁ ∈ Set.Ioo (ρ₂ / 4) (ρ₂ / 2), circleAverage (logPotential μC) z₀ r₁ = c := by
      have hsub : Set.Ioo (ρ₂ / 4) (ρ₂ / 2) ⊆ Set.Ioo 0 ρ₂ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hae1 : ∀ᵐ r ∂(volume.restrict (Set.Ioo (ρ₂ / 4) (ρ₂ / 2))),
          circleAverage (logPotential μC) z₀ r = c :=
        ae_restrict_of_ae_restrict_of_subset hsub hcirc_ae
      have hne1 : (volume.restrict (Set.Ioo (ρ₂ / 4) (ρ₂ / 2))) ≠ 0 := by
        intro h0
        have hvol : volume (Set.Ioo (ρ₂ / 4) (ρ₂ / 2)) = 0 := by
          have := congr_arg (fun m : Measure ℝ => m Set.univ) h0
          simpa using this
        rw [Real.volume_Ioo] at hvol
        have : 0 < ENNReal.ofReal (ρ₂ / 2 - ρ₂ / 4) := ENNReal.ofReal_pos.mpr (by linarith)
        exact this.ne' hvol
      have : NeBot (ae (volume.restrict (Set.Ioo (ρ₂ / 4) (ρ₂ / 2)))) := ae_neBot.mpr hne1
      exact (hae1.and (ae_restrict_mem measurableSet_Ioo)).exists |> fun ⟨r₁, h1, h2⟩ => ⟨r₁, h2, h1⟩
    have hex_r2 : ∃ r₂ ∈ Set.Ioo (ρ₂ / 2) ρ₂, circleAverage (logPotential μC) z₀ r₂ = c := by
      have hsub : Set.Ioo (ρ₂ / 2) ρ₂ ⊆ Set.Ioo 0 ρ₂ := fun r hr => ⟨by linarith [hr.1], hr.2⟩
      have hae2 : ∀ᵐ r ∂(volume.restrict (Set.Ioo (ρ₂ / 2) ρ₂)),
          circleAverage (logPotential μC) z₀ r = c :=
        ae_restrict_of_ae_restrict_of_subset hsub hcirc_ae
      have hne2 : (volume.restrict (Set.Ioo (ρ₂ / 2) ρ₂)) ≠ 0 := by
        intro h0
        have hvol : volume (Set.Ioo (ρ₂ / 2) ρ₂) = 0 := by
          have := congr_arg (fun m : Measure ℝ => m Set.univ) h0
          simpa using this
        rw [Real.volume_Ioo] at hvol
        have : 0 < ENNReal.ofReal (ρ₂ - ρ₂ / 2) := ENNReal.ofReal_pos.mpr (by linarith)
        exact this.ne' hvol
      have : NeBot (ae (volume.restrict (Set.Ioo (ρ₂ / 2) ρ₂))) := ae_neBot.mpr hne2
      exact (hae2.and (ae_restrict_mem measurableSet_Ioo)).exists |> fun ⟨r₂, h1, h2⟩ => ⟨r₂, h2, h1⟩
    rcases hex_r1 with ⟨r₁, ⟨hr1_lo, hr1_hi⟩, hca1⟩
    rcases hex_r2 with ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hca2⟩
    have hr1_pos : 0 < r₁ := by linarith
    have hr2_pos : 0 < r₂ := by linarith
    have hr12 : r₁ < r₂ := by linarith
    rw [circleAverage_logPotential_eq μC hsuppR z₀ hr1_pos] at hca1
    rw [circleAverage_logPotential_eq μC hsuppR z₀ hr2_pos] at hca2
    let f : ℝ → ℂ → ℝ := fun r t => if z₀ = t then Real.log r else max (Real.log r) (Real.log ‖z₀ - t‖)
    have hint_f : ∀ r > 0, Integrable (f r) μC := fun r hr => by
      have hmem : ∀ᵐ t ∂μC, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
      set B_r := max |Real.log r| |Real.log (‖z₀‖ + max R 0 + 1)|
      refine Integrable.mono' (integrable_const B_r) ?_ ?_
      · exact (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
          (measurable_const.max (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable))).aestronglyMeasurable
      · filter_upwards [hmem] with t ht
        dsimp [f]
        split_ifs with heq
        · exact le_max_left _ _
        · have hlo : Real.log r ≤ max (Real.log r) (Real.log ‖z₀ - t‖) := le_max_left _ _
          have hhi : Real.log ‖z₀ - t‖ ≤ Real.log (‖z₀‖ + max R 0 + 1) := by
            have htR : ‖t‖ ≤ R := by simpa using ht
            have hle : ‖z₀ - t‖ ≤ ‖z₀‖ + max R 0 + 1 := calc
              ‖z₀ - t‖ ≤ ‖z₀‖ + ‖t‖ := norm_sub_le z₀ t
              _ ≤ ‖z₀‖ + max R 0 := by gcongr; exact htR.trans (le_max_left R 0)
              _ ≤ ‖z₀‖ + max R 0 + 1 := by linarith
            exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) hle
          rw [abs_le]
          constructor
          · exact le_trans (neg_le_neg (le_trans (neg_le_abs _) (le_max_left _ _))) (by linarith)
          · exact max_le ((le_abs_self _).trans (le_max_left _ _))
              (hhi.trans ((le_abs_self _).trans (le_max_right _ _)))
    have hdiff_zero : ∫ t : ℂ, (f r₂ t - f r₁ t) ∂μC = 0 := by
      rw [integral_sub (hint_f r₂ hr2_pos) (hint_f r₁ hr1_pos), hca2, hca1, sub_self]
    have hdiff_nn : ∀ t : ℂ, 0 ≤ f r₂ t - f r₁ t := fun t => by
      dsimp [f]
      have hlog12 : Real.log r₁ ≤ Real.log r₂ := Real.log_le_log hr1_pos hr12.le
      split_ifs
      · linarith
      · linarith [max_le_max_right (Real.log ‖z₀ - t‖) hlog12]
    have hdiff_ball : ∀ t ∈ ball z₀ (ρ₂ / 4), Real.log r₂ - Real.log r₁ ≤ f r₂ t - f r₁ t := by
      intro t ht
      have hdist : ‖z₀ - t‖ < ρ₂ / 4 := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using ht
      dsimp [f]
      split_ifs with heq
      · exact le_rfl
      · have hpos : 0 < ‖z₀ - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        rw [max_eq_left (Real.log_le_log hpos (by linarith)),
          max_eq_left (Real.log_le_log hpos (by linarith))]
    have hle_zero : (Real.log r₂ - Real.log r₁) * (μC (ball z₀ (ρ₂ / 4))).toReal ≤ 0 := by
      calc (Real.log r₂ - Real.log r₁) * (μC (ball z₀ (ρ₂ / 4))).toReal
          = ∫ _t in ball z₀ (ρ₂ / 4), (Real.log r₂ - Real.log r₁) ∂μC := by
              rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in ball z₀ (ρ₂ / 4), (f r₂ t - f r₁ t) ∂μC :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μC _))
                ((hint_f r₂ hr2_pos).sub (hint_f r₁ hr1_pos)).integrableOn isOpen_ball.measurableSet hdiff_ball
        _ ≤ ∫ t : ℂ, (f r₂ t - f r₁ t) ∂μC :=
              setIntegral_le_integral ((hint_f r₂ hr2_pos).sub (hint_f r₁ hr1_pos))
                (Filter.Eventually.of_forall hdiff_nn)
        _ = 0 := hdiff_zero
    have hlog_pos : 0 < Real.log r₂ - Real.log r₁ := sub_pos.mpr (Real.log_lt_log hr1_pos hr12)
    have htoReal0 : (μC (ball z₀ (ρ₂ / 4))).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle_zero hlog_pos) ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top μC _)

  let ℬ : Set (Set ℂ) := {U | ∃ z₀ ∈ interior H, ∃ ρ₂ > 0, closedBall z₀ ρ₂ ⊆ interior H ∧ U = ball z₀ (ρ₂ / 4)}
  have hℬ_open : ∀ U ∈ ℬ, IsOpen U := by rintro U ⟨z₀, _, ρ₂, _, _, rfl⟩; exact isOpen_ball
  have hℬ_null : ∀ U ∈ ℬ, μC U = 0 := by
    rintro U ⟨z₀, hz₀, ρ₂, hρ₂, hcb, rfl⟩
    exact hball_zero z₀ hz₀ ρ₂ hρ₂ hcb
  have hcov : interior H ⊆ ⋃₀ ℬ := by
    intro z hz
    rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨r, hr, hball⟩
    refine Set.mem_sUnion.mpr ⟨ball z ((r / 2) / 4), ⟨z, hz, r / 2, by positivity,
      (closedBall_subset_ball (by linarith)).trans hball, rfl⟩, mem_ball_self (by positivity)⟩
  obtain ⟨𝒯, h𝒯_cnt, h𝒯_sub, h𝒯_eq⟩ := TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open
  rw [← h𝒯_eq] at hcov
  exact measure_mono_null hcov (measure_sUnion_null_iff h𝒯_cnt |>.mpr fun U hU => hℬ_null U (h𝒯_sub hU))




set_option maxHeartbeats 3000000 in
theorem equilibMeasure_polyHull_eq {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let H := polyHull K
    let hH := isCompact_polyHull hK
    let hKne := ((logCap_pos_iff hK).mp hcap).1
    let hHne : H.Nonempty := hKne.mono (subset_polyHull K)
    toComplexMeasure (equilibMeasure hH hHne) (frontier H)ᶜ = 0 ∧
      toComplexMeasure (equilibMeasure hH hHne) Kᶜ = 0 ∧
      robinConst H = robinConst K ∧
      logCap H = logCap K ∧
      toComplexMeasure (equilibMeasure hH hHne) = toComplexMeasure (equilibMeasure hK hKne) := by
  intro H hH hKne hHne
  let μH := equilibMeasure hH hHne
  let μHC := toComplexMeasure μH
  have hint0 : μHC (interior H) = 0 := equilibMeasure_polyHull_interior_eq_zero hK hcap
  have hsuppH : μHC Hᶜ = 0 := toComplexMeasure_compl_eq_zero hH.isClosed μH
  have hfr_compl : μHC (frontier H)ᶜ = 0 := by
    have hsub : (frontier H)ᶜ ⊆ Hᶜ ∪ interior H := by
      intro z hz
      by_cases hmem : z ∈ H
      · right
        by_contra hnot_int
        exact hz ⟨hH.isClosed.closure_eq ▸ hmem, hnot_int⟩
      · left; exact hmem
    exact measure_mono_null hsub (measure_union_null hsuppH hint0)
  have hK_compl : μHC Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (frontier_polyHull_subset hK)) hfr_compl

  let μK' : ProbabilityMeasure K :=
    ⟨μHC.comap ((↑) : K → ℂ), by
      constructor
      have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
        hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinj.measurableSet_image.mpr hs)
        _ MeasurableSet.univ]
      simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
      have h1 := measure_add_measure_compl hK.measurableSet (μ := μHC)
      rw [hK_compl, add_zero, measure_univ] at h1
      exact h1⟩
  have hμK'_C : toComplexMeasure μK' = μHC := by
    have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
      hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
    refine Measure.ext fun s hs => ?_
    change Measure.map ((↑) : K → ℂ) (μHC.comap ((↑) : K → ℂ)) s = μHC s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.comap_apply _ Subtype.val_injective (fun t ht => hinj.measurableSet_image.mpr ht)
        _ (continuous_subtype_val.measurable hs)]
    have himg : ((↑) : K → ℂ) '' (((↑) : K → ℂ) ⁻¹' s) = s ∩ K := by ext z; simp [and_comm]
    rw [himg]
    have hdiff : μHC (s \ K) = 0 := measure_mono_null (fun z hz => hz.2) hK_compl
    have hunion : s = (s ∩ K) ∪ (s \ K) := (Set.inter_union_sdiff s K).symm
    have hdisj : Disjoint (s ∩ K) (s \ K) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    conv_rhs => rw [hunion, measure_union hdisj (hs.diff hK.measurableSet), hdiff, add_zero]
  have hV_le : robinConst K ≤ robinConst H := by
    calc robinConst K ≤ logEnergy (toComplexMeasure μK') := iInf_le _ μK'
      _ = logEnergy μHC := by rw [hμK'_C]
      _ = robinConst H := logEnergy_equilibMeasure hH hHne
  have hV_ge : robinConst H ≤ robinConst K := by
    refine le_iInf fun ν => ?_

    let ι : K → H := fun x => ⟨x.1, subset_polyHull K x.2⟩
    have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
    let νH : ProbabilityMeasure H :=
      ⟨ν.toMeasure.map ι, inferInstance⟩
    have hνH_C : toComplexMeasure νH = toComplexMeasure ν := by
      change Measure.map ((↑) : H → ℂ) (ν.toMeasure.map ι) = Measure.map ((↑) : K → ℂ) ν.toMeasure
      rw [Measure.map_map continuous_subtype_val.measurable hι_cont.measurable]
      rfl
    rw [← hνH_C]
    exact iInf_le _ νH
  have hV_eq : robinConst H = robinConst K := le_antisymm hV_ge hV_le
  have hcap_eq : logCap H = logCap K := by
    have hV_nt : robinConst K ≠ ⊤ := ((logCap_pos_iff hK).mp hcap).2
    have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
    unfold logCap
    rw [hV_eq, if_pos ⟨hHne, hV_nt, hV_nb⟩, if_pos ⟨hKne, hV_nt, hV_nb⟩]
  have hμK_eq : μK' = equilibMeasure hK hKne := by
    refine eq_of_isMin_logEnergy hK ((logCap_pos_iff hK).mp hcap).2 ?_ (logEnergy_equilibMeasure hK hKne)
    rw [hμK'_C, ← hV_eq]
    exact logEnergy_equilibMeasure hH hHne
  refine ⟨hfr_compl, hK_compl, hV_eq, hcap_eq, ?_⟩
  rw [← hμK_eq, hμK'_C]

end Jsp0863


















open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real Complex InnerProductSpace

namespace Jsp0863




private lemma poissonKernel_pos {c w z : ℂ} {R : ℝ} (hw : w ∈ ball c R) (hz : z ∈ sphere c R) :
    0 < poissonKernel c w z := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hz_norm : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hw_norm : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  rw [poissonKernel_def]
  have hnum : 0 < ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 := by
    rw [hz_norm]; nlinarith [norm_nonneg (w - c)]
  have hden : 0 < ‖(z - c) - (w - c)‖ ^ 2 := by
    have hne : (z - c) - (w - c) ≠ 0 := by
      intro h0
      have : z - c = w - c := sub_eq_zero.mp h0
      rw [this] at hz_norm; linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact div_pos hnum hden

private lemma circleAverage_const_mul' (a : ℝ) (f : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    circleAverage (fun z : ℂ => a * f z) c R = a * circleAverage f c R := by
  simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

private lemma circleAverage_mul_const' (f : ℂ → ℝ) (a : ℝ) (c : ℂ) (R : ℝ) :
    circleAverage (fun z : ℂ => f z * a) c R = circleAverage f c R * a := by
  simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_mul_const]
  ring


private lemma circleAverage_poissonKernel_eq_one {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    circleAverage (poissonKernel c w) c R = 1 := by
  have hconst : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball c R) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have h := hconst.circleAverage_poissonKernel_smul hw
  have hre : Complex.reCLM (circleAverage (poissonKernel c w • fun _ : ℂ => (1 : ℂ)) c R) = 1 :=
    (congr_arg Complex.re h).trans Complex.one_re
  have hci : CircleIntegrable (poissonKernel c w • fun _ : ℂ => (1 : ℂ)) c R := by
    have hR : 0 < R := pos_of_mem_ball hw
    refine ContinuousOn.circleIntegrable hR.le ?_
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    have hcont := continuousOn_herglotzRieszKernel_sphere (by
      rw [Metric.mem_sphere, abs_of_pos hR]
      exact ne_of_lt (Metric.mem_ball.mp hw))
    rw [abs_of_pos hR] at hcont
    exact (Complex.continuous_re.comp_continuousOn hcont).smul continuousOn_const
  rw [← Complex.reCLM.circleAverage_comp_comm hci] at hre
  simpa [Function.comp_def] using hre


private lemma harmonicOnNhd_poissonIntegral {c : ℂ} {R : ℝ} (hR : 0 < R)
    {u : ℂ → ℝ} (hu : ContinuousOn u (sphere c R)) :
    HarmonicOnNhd (fun w : ℂ => circleAverage (poissonKernel c w • u) c R) (ball c R) := by

  let u₀ : ℂ → ℝ := fun ζ => u (ζ + c)
  have hu₀_cont : ContinuousOn u₀ (sphere 0 R) :=
    hu.comp (continuous_id.add continuous_const).continuousOn
      (fun ζ hζ => by simpa [Metric.mem_sphere, dist_eq_norm] using hζ)
  have hu₀_ci : CircleIntegrable u₀ 0 R := hu₀_cont.circleIntegrable hR.le
  have hu₀_ciC : CircleIntegrable (fun ζ : ℂ => (u₀ ζ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hu₀_ci ⊢
    exact Complex.ofRealCLM.integrable_comp hu₀_ci
  let F : ℂ → ℂ := fun ζ => circleAverage (fun z : ℂ => herglotzRieszKernel 0 ζ z • (u₀ z : ℂ)) 0 R
  have hF_an : AnalyticOnNhd ℂ F (ball 0 R) := by
    intro ζ hζ
    exact analyticOnNhd_circleAverage_herglotzRieszKernel_smul hu₀_ciC ζ (by
      rw [Set.mem_compl_iff, Metric.mem_sphere, abs_of_pos hR]
      exact ne_of_lt (Metric.mem_ball.mp hζ))
  have hF_eq : ∀ w ∈ ball c R,
      circleAverage (poissonKernel c w • u) c R = (F (w - c)).re := by
    intro w hw
    have hw₀ : w - c ∈ ball 0 R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [re_circleAverage_herglotzRieszKernel_smul hu₀_ci (by
      rw [Metric.mem_sphere, abs_of_pos hR]
      exact ne_of_lt (Metric.mem_ball.mp hw₀))]
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    rw [← circleAverage_map_add_const (f := (Complex.re ∘ herglotzRieszKernel c w) • u)]
    refine circleAverage_congr_sphere fun ζ _ => ?_
    change (herglotzRieszKernel c w (ζ + c)).re * u (ζ + c) =
      (herglotzRieszKernel 0 (w - c) ζ).re * u (ζ + c)
    congr 2
    simp [herglotzRieszKernel]
  intro w hw
  have hsub_an : AnalyticAt ℂ (fun x : ℂ => x - c) w := analyticAt_id.sub analyticAt_const
  have hF_pt : AnalyticAt ℂ F ((fun x : ℂ => x - c) w) :=
    hF_an (w - c) (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  have hF_shift : AnalyticAt ℂ (fun x : ℂ => F (x - c)) w :=
    AnalyticAt.comp (g := F) (f := fun x : ℂ => x - c) hF_pt hsub_an
  have hharm : HarmonicAt (fun x : ℂ => (F (x - c)).re) w := hF_shift.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).mpr hharm
  filter_upwards [isOpen_ball.mem_nhds hw] with x hx
  exact hF_eq x hx


private lemma tendsto_poissonIntegral_boundary {c z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {u : ℂ → ℝ} (hu : ContinuousOn u (sphere c R)) (hz₀ : z₀ ∈ sphere c R) :
    Tendsto (fun w : ℂ => circleAverage (poissonKernel c w • u) c R)
      (𝓝[ball c R] z₀) (𝓝 (u z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hu
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (u z₀)) (hM z₀ hz₀)
  rcases Metric.continuousWithinAt_iff.mp (hu z₀ hz₀) (ε / 2) (by positivity) with ⟨δ, hδ, hδ_ball⟩


  have hdenom_pos : 0 < (δ / 2) ^ 2 := by positivity
  set K_bd := 2 * R * (2 * M + 1) / (δ / 2) ^ 2
  set η := min (δ / 2) ((ε / 2) / (K_bd + 1))
  have hη : 0 < η := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hmem : ball z₀ η ∩ ball c R ∈ 𝓝[ball c R] z₀ :=
    Set.inter_comm (ball c R) (ball z₀ η) ▸
      inter_mem_nhdsWithin (ball c R) (isOpen_ball.mem_nhds (mem_ball_self hη))
  filter_upwards [hmem] with w ⟨hw_z₀, hw_ball⟩
  have hP_cont : ContinuousOn (poissonKernel c w) (sphere c R) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    have hcont := continuousOn_herglotzRieszKernel_sphere (by
      rw [Metric.mem_sphere, abs_of_pos hR]
      exact ne_of_lt (Metric.mem_ball.mp hw_ball))
    rw [abs_of_pos hR] at hcont
    exact Complex.continuous_re.comp_continuousOn hcont
  have hci_Pu : CircleIntegrable (poissonKernel c w • u) c R := (hP_cont.smul hu).circleIntegrable hR.le
  have hci_P : CircleIntegrable (poissonKernel c w) c R := hP_cont.circleIntegrable hR.le
  have hdiff_eq : circleAverage (poissonKernel c w • u) c R - u z₀ =
      circleAverage (fun z : ℂ => poissonKernel c w z * (u z - u z₀)) c R := by
    have h1 : u z₀ = circleAverage (fun z : ℂ => poissonKernel c w z * u z₀) c R := by
      have := circleAverage_mul_const' (poissonKernel c w) (u z₀) c R
      rw [circleAverage_poissonKernel_eq_one hw_ball, one_mul] at this
      exact this.symm
    have hci_Pu0 : CircleIntegrable (fun z : ℂ => poissonKernel c w z * u z₀) c R :=
      (hP_cont.mul continuousOn_const).circleIntegrable hR.le
    conv_lhs => rw [h1, ← circleAverage_fun_sub hci_Pu hci_Pu0]
    refine circleAverage_congr_sphere fun z _ => ?_
    change poissonKernel c w z * u z - poissonKernel c w z * u z₀ = poissonKernel c w z * (u z - u z₀)
    ring
  rw [Real.dist_eq, hdiff_eq]
  have hbound : ∀ z ∈ sphere c R,
      |poissonKernel c w z * (u z - u z₀)| ≤
        poissonKernel c w z * (ε / 2) + (ε / 2) * (K_bd / (K_bd + 1)) := by
    intro z hz
    have hP_pos := poissonKernel_pos hw_ball hz
    rw [abs_mul, abs_of_pos hP_pos]
    by_cases hnear : dist z z₀ < δ
    · have h1 : |u z - u z₀| < ε / 2 := by simpa [Real.dist_eq] using hδ_ball hz hnear
      have h2 : poissonKernel c w z * |u z - u z₀| ≤ poissonKernel c w z * (ε / 2) :=
        mul_le_mul_of_nonneg_left h1.le hP_pos.le
      linarith [show 0 ≤ (ε / 2) * (K_bd / (K_bd + 1)) by positivity]
    · push Not at hnear
      have hzw : δ / 2 ≤ ‖z - w‖ := by
        have h1 : dist z z₀ ≤ dist z w + dist w z₀ := dist_triangle z w z₀
        have h2 : dist w z₀ < δ / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hw_z₀) (min_le_left _ _)
        rw [dist_eq_norm, dist_eq_norm] at h1
        rw [dist_eq_norm] at hnear
        linarith
      have hR_sub : ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 ≤ 2 * R * η := by
        have hz_norm : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hw_norm : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
        have hz₀_norm : ‖z₀ - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz₀
        have hdiff_r : R - ‖w - c‖ ≤ η := by
          have h1 : ‖z₀ - c‖ - ‖w - c‖ ≤ ‖(z₀ - c) - (w - c)‖ := norm_sub_norm_le _ _
          have h2 : (z₀ - c) - (w - c) = z₀ - w := by ring
          rw [hz₀_norm, h2, norm_sub_rev z₀ w] at h1
          have h3 : ‖w - z₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hw_z₀
          linarith
        rw [hz_norm]
        nlinarith [norm_nonneg (w - c)]
      have hP_le : poissonKernel c w z ≤ (2 * R * η) / (δ / 2) ^ 2 := by
        rw [poissonKernel_def]
        have hsub_eq : (z - c) - (w - c) = z - w := by ring
        rw [hsub_eq]
        exact div_le_div₀ (by positivity) hR_sub hdenom_pos (sq_le_sq' (by linarith [norm_nonneg (z - w)]) hzw)
      have hu_diff : |u z - u z₀| ≤ 2 * M + 1 := by
        have h1 : |u z| ≤ M := by simpa [Real.norm_eq_abs] using hM z hz
        have h2 : |u z₀| ≤ M := by simpa [Real.norm_eq_abs] using hM z₀ hz₀
        exact (abs_sub _ _).trans (by linarith)
      have hprod : poissonKernel c w z * |u z - u z₀| ≤ K_bd * η := by
        calc poissonKernel c w z * |u z - u z₀|
            ≤ ((2 * R * η) / (δ / 2) ^ 2) * (2 * M + 1) :=
              mul_le_mul hP_le hu_diff (abs_nonneg _) (by positivity)
          _ = K_bd * η := by dsimp [K_bd]; ring
      have hKη : K_bd * η ≤ (ε / 2) * (K_bd / (K_bd + 1)) := by
        calc K_bd * η ≤ K_bd * ((ε / 2) / (K_bd + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = (ε / 2) * (K_bd / (K_bd + 1)) := by ring
      linarith [mul_nonneg hP_pos.le (by positivity : 0 ≤ ε / 2)]

  have habs_le : |circleAverage (fun z : ℂ => poissonKernel c w z * (u z - u z₀)) c R| ≤
      circleAverage (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R := by
    rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    gcongr
    exact intervalIntegral.abs_integral_le_integral_abs (by positivity)
  have havg_le : circleAverage (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R ≤
      (ε / 2) + (ε / 2) * (K_bd / (K_bd + 1)) := by
    have hci1 : CircleIntegrable (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R :=
      ((hP_cont.mul (hu.sub continuousOn_const)).abs).circleIntegrable hR.le
    have hci2 : CircleIntegrable (fun z : ℂ => poissonKernel c w z * (ε / 2) +
        (ε / 2) * (K_bd / (K_bd + 1))) c R :=
      ((hP_cont.mul continuousOn_const).add continuousOn_const).circleIntegrable hR.le
    have hmono : circleAverage (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R ≤
        circleAverage (fun z : ℂ => poissonKernel c w z * (ε / 2) + (ε / 2) * (K_bd / (K_bd + 1))) c R := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
      gcongr
      refine intervalIntegral.integral_mono_on (by positivity) hci1 hci2 fun θ _ => ?_
      exact hbound (circleMap c R θ) (circleMap_mem_sphere c hR.le θ)
    have hci_Pe : CircleIntegrable (fun z : ℂ => poissonKernel c w z * (ε / 2)) c R :=
      (hP_cont.mul continuousOn_const).circleIntegrable hR.le
    rw [circleAverage_fun_add hci_Pe (continuousOn_const.circleIntegrable hR.le),
      circleAverage_mul_const', circleAverage_poissonKernel_eq_one hw_ball, one_mul,
      circleAverage_const] at hmono
    exact hmono
  have hlt1 : K_bd / (K_bd + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith


private lemma min_principle_closedBall_circleMVP {c : ℂ} {R : ℝ} (hR : 0 < R)
    {d : ℂ → ℝ} (hd_cont : ContinuousOn d (closedBall c R))
    (hd_mvp : ∀ w ∈ ball c R, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ ball c R ∧ circleAverage d w ρ = d w)
    {m : ℝ} (hsph : ∀ z ∈ sphere c R, m ≤ d z) :
    ∀ w ∈ closedBall c R, m ≤ d w := by
  obtain ⟨w_min, hw_min_cb, hmin⟩ :=
    (isCompact_closedBall c R).exists_isMinOn (nonempty_closedBall.mpr hR.le) hd_cont
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨w₁, hw₁_cb, hw₁_lt⟩
  have hmin_lt : d w_min < m := lt_of_le_of_lt (hmin hw₁_cb) hw₁_lt
  have hw_min_ball : w_min ∈ ball c R := by
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hw_min_cb) with heq | hlt
    · exfalso; linarith [hsph w_min (Metric.mem_sphere.mpr heq)]
    · exact Metric.mem_ball.mpr hlt
  have hconst := strong_min_principle_circleMVP isOpen_ball
    ((convex_ball c R).isConnected ⟨c, mem_ball_self hR⟩)
    (hd_cont.mono ball_subset_closedBall) hd_mvp
    (fun w hw => hmin (ball_subset_closedBall hw)) hw_min_ball rfl

  set z₀ : ℂ := c + (R : ℂ)
  have hz₀_sph : z₀ ∈ sphere c R := by
    simp [z₀, abs_of_pos hR]
  have hz₀_cb : z₀ ∈ closedBall c R := sphere_subset_closedBall hz₀_sph
  have hseq : Tendsto (fun n : ℕ => c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ)) atTop (𝓝 z₀) := by
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * R) atTop (𝓝 ((1 - 0) * R)) := by
      refine (tendsto_const_nhds.sub ?_).mul_const R
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [sub_zero, one_mul] at h1
    exact tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
  have hmem_ball : ∀ n : ℕ, c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ) ∈ ball c R := fun n => by
    have hpos : 0 < (1 - 1 / ((n : ℝ) + 2)) * R := by
      have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hlt : (1 - 1 / ((n : ℝ) + 2)) * R < R := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]
    exact hlt
  have hlim_d : Tendsto (fun n : ℕ => d (c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ))) atTop (𝓝 (d z₀)) :=
    (hd_cont z₀ hz₀_cb).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hseq (Filter.Eventually.of_forall fun n => ball_subset_closedBall (hmem_ball n)))
  have hlim_const : Tendsto (fun n : ℕ => d (c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ))) atTop (𝓝 (d w_min)) := by
    have heq : (fun n : ℕ => d (c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ))) = fun _ => d w_min := by
      ext n; exact hconst _ (hmem_ball n)
    rw [heq]; exact tendsto_const_nhds
  have hdz₀ : d z₀ = d w_min := tendsto_nhds_unique hlim_d hlim_const
  linarith [hsph z₀ hz₀_sph]


theorem harmonicOnNhd_of_continuousOn_circleMVP {U : Set ℂ} (hU : IsOpen U)
    {u : ℂ → ℝ} (hu_cont : ContinuousOn u U)
    (hMVP : ∀ w ∈ U, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ U ∧ circleAverage u w ρ = u w) :
    HarmonicOnNhd u U := by
  intro c hc
  rcases Metric.isOpen_iff.mp hU c hc with ⟨r, hr, hball⟩
  set R := r / 2
  have hR : 0 < R := by positivity
  have hcb_sub : closedBall c R ⊆ U := (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  let P : ℂ → ℝ := fun w => if w ∈ ball c R then circleAverage (poissonKernel c w • u) c R else u w
  have hP_harm : HarmonicOnNhd P (ball c R) := by
    have h1 := harmonicOnNhd_poissonIntegral hR (hu_cont.mono (sphere_subset_closedBall.trans hcb_sub))
    intro w hw
    refine (harmonicAt_congr_nhds ?_).mpr (h1 w hw)
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp only [P, hz, ↓reduceIte]
  have hP_cont : ContinuousOn P (closedBall c R) := by
    intro w hw
    by_cases hwb : w ∈ ball c R
    · exact ((hP_harm w hwb).1.continuousAt).continuousWithinAt
    · have hws : w ∈ sphere c R := by
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball, not_lt] at hwb
        exact Metric.mem_sphere.mpr (le_antisymm hw hwb)
      have hPw : P w = u w := by simp only [P, hwb, ↓reduceIte]
      rw [ContinuousWithinAt, hPw, Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp (tendsto_poissonIntegral_boundary hR
        (hu_cont.mono (sphere_subset_closedBall.trans hcb_sub)) hws) ε hε
      have h2 := Metric.tendsto_nhds.mp ((hu_cont w (hcb_sub hw)).tendsto) ε hε
      rcases mem_nhdsWithin_iff.mp h1 with ⟨δ₁, hδ₁, hsub₁⟩
      rcases mem_nhdsWithin_iff.mp h2 with ⟨δ₂, hδ₂, hsub₂⟩
      refine mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ⟨hz_b, hz_cb⟩ => ?_⟩
      change dist (P z) (u w) < ε
      by_cases hzb : z ∈ ball c R
      · have hPz : P z = circleAverage (poissonKernel c z • u) c R := by simp only [P, hzb, ↓reduceIte]
        rw [hPz]
        exact hsub₁ ⟨ball_subset_ball (min_le_left _ _) hz_b, hzb⟩
      · have hPz : P z = u z := by simp only [P, hzb, ↓reduceIte]
        rw [hPz]
        exact hsub₂ ⟨ball_subset_ball (min_le_right _ _) hz_b, hcb_sub hz_cb⟩

  have hd_mvp : ∀ (s : ℝ) (w : ℂ), w ∈ ball c R → ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ ball c R ∧
        circleAverage (fun z => s * (u z - P z)) w ρ = s * (u w - P w) := by
    intro s w hw
    rcases hMVP w (hcb_sub (ball_subset_closedBall hw)) with ⟨ρ₁, hρ₁, h1⟩
    rcases Metric.isOpen_iff.mp isOpen_ball w hw with ⟨ρ₂, hρ₂, h2⟩
    refine ⟨min ρ₁ (ρ₂ / 2), lt_min hρ₁ (by positivity), fun ρ hρ => ?_⟩
    have hcb : closedBall w ρ ⊆ ball c R :=
      (closedBall_subset_ball (lt_of_lt_of_le hρ.2 ((min_le_right _ _).trans (by linarith)))).trans h2
    refine ⟨hcb, ?_⟩
    have hcu : CircleIntegrable u w ρ :=
      (hu_cont.mono (sphere_subset_closedBall.trans (hcb.trans (ball_subset_closedBall.trans hcb_sub)))).circleIntegrable hρ.1.le
    have hcP : CircleIntegrable P w ρ :=
      (hP_cont.mono (sphere_subset_closedBall.trans (hcb.trans ball_subset_closedBall))).circleIntegrable hρ.1.le
    have hP_ca : circleAverage P w ρ = P w := by
      have hcb_abs : closedBall w |ρ| ⊆ ball c R := by rwa [abs_of_pos hρ.1]
      exact (hP_harm.mono hcb_abs).circleAverage_eq
    have hu_ca : circleAverage u w ρ = u w := (h1 ρ ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_left _ _)⟩).2
    rw [circleAverage_const_mul', circleAverage_fun_sub hcu hcP, hu_ca, hP_ca]
  have hge0 := min_principle_closedBall_circleMVP (d := fun z => (1 : ℝ) * (u z - P z)) (m := 0) hR
    (continuousOn_const.mul ((hu_cont.mono hcb_sub).sub hP_cont))
    (fun w hw => hd_mvp 1 w hw)
    (fun z hz => by
      have hnb : z ∉ ball c R := by
        rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball]; linarith
      simp only [P, hnb, ↓reduceIte, sub_self, mul_zero, le_rfl])
  have hle0 := min_principle_closedBall_circleMVP (d := fun z => (-1 : ℝ) * (u z - P z)) (m := 0) hR
    (continuousOn_const.mul ((hu_cont.mono hcb_sub).sub hP_cont))
    (fun w hw => hd_mvp (-1) w hw)
    (fun z hz => by
      have hnb : z ∉ ball c R := by
        rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball]; linarith
      simp only [P, hnb, ↓reduceIte, sub_self, mul_zero, le_rfl])
  have heq : ∀ w ∈ ball c R, u w = P w := fun w hw => by
    have h1 := hge0 w (ball_subset_closedBall hw)
    have h2 := hle0 w (ball_subset_closedBall hw)
    linarith
  refine (harmonicAt_congr_nhds ?_).mpr (hP_harm c (mem_ball_self hR))
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with w hw
  exact heq w hw







theorem harnack_at_infinity_of_circleMVP {r L : ℝ} (hr : 0 < r)
    {u : ℂ → ℝ} (hu_cont : ContinuousOn u {w : ℂ | r < ‖w‖})
    (hu_nn : ∀ w : ℂ, r < ‖w‖ → 0 ≤ u w)
    (hu_mvp : ∀ w : ℂ, r < ‖w‖ → ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      (∀ z ∈ closedBall w ρ, r < ‖z‖) ∧ circleAverage u w ρ = u w)
    (hu_lim : ∀ ε > 0, ∃ M : ℝ, ∀ w : ℂ, M < ‖w‖ → |u w - L| < ε)
    {w : ℂ} (hw : r < ‖w‖) :
    u w ≤ ((‖w‖ + r) / (‖w‖ - r)) * L := by
  have hU_open : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hu_harm : HarmonicOnNhd u {z : ℂ | r < ‖z‖} :=
    harmonicOnNhd_of_continuousOn_circleMVP hU_open hu_cont hu_mvp

  let v : ℂ → ℝ := fun ζ => if ζ = 0 then L else u ((r : ℂ) / ζ)
  have hv_nn : ∀ ζ ∈ ball (0 : ℂ) 1, 0 ≤ v ζ := by
    intro ζ hζ
    dsimp [v]
    split_ifs with h0
    ·
      by_contra hneg
      push Not at hneg
      obtain ⟨M, hM⟩ := hu_lim (-L / 2) (by linarith)
      set w' : ℂ := ((max (max M r) 0 + 1 : ℝ) : ℂ)
      have hw'_pos : 0 < max (max M r) 0 + 1 := by linarith [le_max_right (max M r) 0]
      have hw'_norm : ‖w'‖ = max (max M r) 0 + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw'_pos]
      have hw'_r : r < ‖w'‖ := by
        rw [hw'_norm]
        have : r ≤ max (max M r) 0 := (le_max_right M r).trans (le_max_left _ _)
        linarith
      have hw'_M : M < ‖w'‖ := by
        rw [hw'_norm]
        have : M ≤ max (max M r) 0 := (le_max_left M r).trans (le_max_left _ _)
        linarith
      have h1 := (abs_lt.mp (hM w' hw'_M)).2
      have h2 := hu_nn w' hw'_r
      linarith
    · have hζ_lt : ‖ζ‖ < 1 := by simpa using hζ
      have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
      have hgt : r < ‖(r : ℂ) / ζ‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ_pos]
        nlinarith
      exact hu_nn _ hgt
  have hv_cont : ContinuousOn v (ball (0 : ℂ) 1) := by
    intro ζ₀ hζ₀
    by_cases h0 : ζ₀ = 0
    · subst h0
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := hu_lim ε hε
      set δ := min (1 : ℝ) (r / (max M r + 1))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hr (by linarith [le_max_right M r]))
      refine mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun ζ ⟨hζ_δ, _⟩ => ?_⟩
      change dist (v ζ) (v 0) < ε
      simp only [v, ↓reduceIte]
      split_ifs with hζ0
      · simp [hε]
      · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
        have hζ_norm_δ : ‖ζ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hζ_δ
        have hζ_lt : ‖ζ‖ < r / (max M r + 1) := lt_of_lt_of_le hζ_norm_δ (min_le_right _ _)
        have hM_lt : M < ‖(r : ℂ) / ζ‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ_pos]
          have h1 : ‖ζ‖ * (max M r + 1) < r := (lt_div_iff₀ (by linarith [le_max_right M r])).mp hζ_lt
          nlinarith [le_max_left M r]
        simpa [Real.dist_eq] using hM _ hM_lt
    · have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr h0
      have hζ₀_lt : ‖ζ₀‖ < 1 := by simpa using hζ₀
      have hgt : r < ‖(r : ℂ) / ζ₀‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ₀_pos]
        nlinarith
      have hcont_div : ContinuousAt (fun ζ : ℂ => (r : ℂ) / ζ) ζ₀ :=
        continuousAt_const.div continuousAt_id h0
      have hcomp : ContinuousAt (fun ζ : ℂ => u ((r : ℂ) / ζ)) ζ₀ :=
        (hu_cont.continuousAt (hU_open.mem_nhds hgt)).comp hcont_div
      have hev : v =ᶠ[𝓝 ζ₀] (fun ζ : ℂ => u ((r : ℂ) / ζ)) := by
        filter_upwards [isOpen_ne.mem_nhds h0] with ζ hζ
        simp [v, hζ]
      exact (hcomp.congr hev.symm).continuousWithinAt

  have hv_harm : HarmonicOnNhd v (ball (0 : ℂ) 1 \ {0}) := by
    intro ζ₀ ⟨hζ₀_ball, hζ₀_ne⟩
    have h0 : ζ₀ ≠ 0 := by simpa using hζ₀_ne
    have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr h0
    have hζ₀_lt : ‖ζ₀‖ < 1 := by simpa using hζ₀_ball
    set w₀ : ℂ := (r : ℂ) / ζ₀
    have hw₀_gt : r < ‖w₀‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ₀_pos]
      nlinarith
    rcases Metric.isOpen_iff.mp hU_open w₀ hw₀_gt with ⟨ρ, hρ, hball_w₀⟩
    obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hu_harm.mono hball_w₀)
    have hdiv_an : AnalyticAt ℂ (fun ζ : ℂ => (r : ℂ) / ζ) ζ₀ :=
      analyticAt_const.div analyticAt_id h0
    have hF_w₀ : AnalyticAt ℂ F ((r : ℂ) / ζ₀) := hF_an w₀ (mem_ball_self hρ)
    have hcomp_an : AnalyticAt ℂ (fun ζ : ℂ => F ((r : ℂ) / ζ)) ζ₀ :=
      hF_w₀.comp hdiv_an
    have hharm_re : HarmonicAt (fun ζ : ℂ => (F ((r : ℂ) / ζ)).re) ζ₀ := hcomp_an.harmonicAt_re
    refine (harmonicAt_congr_nhds ?_).mpr hharm_re
    have hpre : (fun ζ : ℂ => (r : ℂ) / ζ) ⁻¹' ball w₀ ρ ∈ 𝓝 ζ₀ :=
      hdiv_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ))
    filter_upwards [isOpen_ne.mem_nhds h0, hpre] with ζ hζ hζ_pre
    simp only [v, hζ, ↓reduceIte]
    exact (hF_re hζ_pre).symm

  set ζ_w : ℂ := (r : ℂ) / w
  have hw_pos : 0 < ‖w‖ := lt_trans hr hw
  have hζw_norm : ‖ζ_w‖ = r / ‖w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hζw_lt1 : ‖ζ_w‖ < 1 := by rw [hζw_norm, div_lt_one hw_pos]; exact hw
  have hbound_ρ₀ : ∀ ρ₀ : ℝ, ‖ζ_w‖ < ρ₀ → ρ₀ < 1 →
      v ζ_w ≤ ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * L := by
    intro ρ₀ hρ₀_gt hρ₀_lt
    have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_lt (norm_nonneg _) hρ₀_gt
    have hcb_sub : closedBall (0 : ℂ) ρ₀ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hρ₀_lt
    let P : ℂ → ℝ := fun ζ => if ζ ∈ ball 0 ρ₀ then circleAverage (poissonKernel 0 ζ • v) 0 ρ₀ else v ζ
    have hv_sph : ContinuousOn v (sphere 0 ρ₀) := hv_cont.mono (sphere_subset_closedBall.trans hcb_sub)
    have hP_harm : HarmonicOnNhd P (ball 0 ρ₀) := by
      have h1 := harmonicOnNhd_poissonIntegral hρ₀_pos hv_sph
      intro ζ hζ
      refine (harmonicAt_congr_nhds ?_).mpr (h1 ζ hζ)
      filter_upwards [isOpen_ball.mem_nhds hζ] with x hx
      simp only [P, hx, ↓reduceIte]
    have hP_cont : ContinuousOn P (closedBall 0 ρ₀) := by
      intro ζ hζ
      by_cases hζb : ζ ∈ ball 0 ρ₀
      · exact ((hP_harm ζ hζb).1.continuousAt).continuousWithinAt
      · have hζs : ζ ∈ sphere 0 ρ₀ := by
          rw [Metric.mem_closedBall] at hζ; rw [Metric.mem_ball, not_lt] at hζb
          exact Metric.mem_sphere.mpr (le_antisymm hζ hζb)
        have hPζ : P ζ = v ζ := by simp only [P, hζb, ↓reduceIte]
        rw [ContinuousWithinAt, hPζ, Metric.tendsto_nhds]
        intro ε hε
        have h1 := Metric.tendsto_nhds.mp (tendsto_poissonIntegral_boundary hρ₀_pos hv_sph hζs) ε hε
        have h2 := Metric.tendsto_nhds.mp ((hv_cont ζ (hcb_sub hζ)).tendsto) ε hε
        rcases mem_nhdsWithin_iff.mp h1 with ⟨δ₁, hδ₁, hsub₁⟩
        rcases mem_nhdsWithin_iff.mp h2 with ⟨δ₂, hδ₂, hsub₂⟩
        refine mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hx_b, hx_cb⟩ => ?_⟩
        change dist (P x) (v ζ) < ε
        by_cases hxb : x ∈ ball 0 ρ₀
        · have hPx : P x = circleAverage (poissonKernel 0 x • v) 0 ρ₀ := by simp only [P, hxb, ↓reduceIte]
          rw [hPx]; exact hsub₁ ⟨ball_subset_ball (min_le_left _ _) hx_b, hxb⟩
        · have hPx : P x = v x := by simp only [P, hxb, ↓reduceIte]
          rw [hPx]; exact hsub₂ ⟨ball_subset_ball (min_le_right _ _) hx_b, hcb_sub hx_cb⟩

    have hv_eq_P : ∀ ζ ∈ ball (0 : ℂ) ρ₀, v ζ = P ζ := by
      have hge_barrier : ∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ ζ ∈ ball (0 : ℂ) ρ₀ \ {0},
          0 ≤ s * (v ζ - P ζ) := by
        intro s _ ζ₀ ⟨hζ₀_ball, hζ₀_ne⟩
        have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr (by simpa using hζ₀_ne)
        have hζ₀_lt : ‖ζ₀‖ < ρ₀ := by simpa using hζ₀_ball
        refine le_of_forall_pos_le_add fun ε hε => ?_

        have hlog_pos : 0 < Real.log (ρ₀ / ‖ζ₀‖) := Real.log_pos ((one_lt_div hζ₀_pos).mpr hζ₀_lt)
        set c := ε / Real.log (ρ₀ / ‖ζ₀‖)
        have hc_pos : 0 < c := div_pos hε hlog_pos
        let g : ℂ → ℝ := fun ζ => s * (v ζ - P ζ) + c * Real.log (ρ₀ / ‖ζ‖)
        obtain ⟨B_d, hBd⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
          ((continuousOn_const (c := s)).mul ((hv_cont.mono hcb_sub).sub hP_cont))

        set δ := min (‖ζ₀‖ / 2) (ρ₀ * Real.exp (-(|B_d| + 1) / c))
        have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
        have hδ_lt : δ < ‖ζ₀‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hδ_lt_ρ₀ : δ < ρ₀ := lt_trans hδ_lt hζ₀_lt
        let Ann : Set ℂ := closedBall 0 ρ₀ \ ball 0 δ
        have hAnn_comp : IsCompact Ann := (isCompact_closedBall 0 ρ₀).diff isOpen_ball
        have hAnn_ne : Ann.Nonempty := ⟨ζ₀, ball_subset_closedBall hζ₀_ball, by
          simp [Metric.mem_ball]; linarith⟩
        have hg_cont : ContinuousOn g Ann := by
          have hlog_cont : ContinuousOn (fun ζ : ℂ => Real.log (ρ₀ / ‖ζ‖)) Ann := by
            intro ζ hζ
            have hζ_ge : δ ≤ ‖ζ‖ := by simpa [Ann, Metric.mem_ball] using hζ.2
            have hζ_ne : ζ ≠ 0 := by
              intro h0
              rw [h0, norm_zero] at hζ_ge
              linarith
            have hne : ρ₀ / ‖ζ‖ ≠ 0 :=
              div_ne_zero hρ₀_pos.ne' (norm_ne_zero_iff.mpr hζ_ne)
            have hdiv_cont : ContinuousAt (fun x : ℂ => ρ₀ / ‖x‖) ζ :=
              continuousAt_const.div continuous_norm.continuousAt
                (norm_ne_zero_iff.mpr hζ_ne)
            exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ρ₀ / ‖x‖)
              (Real.continuousAt_log hne) hdiv_cont).continuousWithinAt
          exact (continuousOn_const.mul ((hv_cont.mono (Set.sdiff_subset.trans hcb_sub)).sub
            (hP_cont.mono Set.sdiff_subset))).add (continuousOn_const.mul hlog_cont)
        obtain ⟨ζ_min, hζ_min_Ann, hmin⟩ := hAnn_comp.exists_isMinOn hAnn_ne hg_cont

        have hg_bdry : ∀ ζ ∈ Ann, (‖ζ‖ = ρ₀ ∨ ‖ζ‖ = δ) → 0 ≤ g ζ := by
          intro ζ hζ hbd
          rcases hbd with hρ | hδ_eq
          · have hnb : ζ ∉ ball 0 ρ₀ := by simp [Metric.mem_ball, hρ]
            have hPζ : P ζ = v ζ := by simp only [P, hnb, ↓reduceIte]
            simp [g, hPζ, hρ, div_self hρ₀_pos.ne']
          · have h1 : -|B_d| ≤ s * (v ζ - P ζ) := by
              have hb := hBd ζ hζ.1
              rw [Real.norm_eq_abs] at hb
              dsimp only [Pi.mul_apply, Pi.sub_apply] at hb
              linarith [neg_abs_le (s * (v ζ - P ζ)), le_abs_self B_d]
            have h2 : |B_d| + 1 ≤ c * Real.log (ρ₀ / ‖ζ‖) := by
              have hle : ‖ζ‖ ≤ ρ₀ * Real.exp (-(|B_d| + 1) / c) := hδ_eq ▸ min_le_right _ _
              have hdiv : Real.exp ((|B_d| + 1) / c) ≤ ρ₀ / ‖ζ‖ := by
                rw [le_div_iff₀ (by linarith : 0 < ‖ζ‖)]
                have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos ((|B_d| + 1) / c)).le
                have hexp : Real.exp ((|B_d| + 1) / c) * (ρ₀ * Real.exp (-(|B_d| + 1) / c)) = ρ₀ := by
                  rw [mul_left_comm, ← Real.exp_add, show (|B_d| + 1) / c + -(|B_d| + 1) / c = 0 by ring,
                    Real.exp_zero, mul_one]
                linarith
              have hlog := Real.log_le_log (Real.exp_pos _) hdiv
              rw [Real.log_exp] at hlog
              have hmul := mul_le_mul_of_nonneg_left hlog hc_pos.le
              rwa [mul_div_cancel₀ _ hc_pos.ne'] at hmul
            dsimp [g]; linarith

        have hg_min_nn : 0 ≤ g ζ_min := by
          by_contra hneg
          push Not at hneg
          have hnot_bd : ¬(‖ζ_min‖ = ρ₀ ∨ ‖ζ_min‖ = δ) := fun h => by linarith [hg_bdry ζ_min hζ_min_Ann h]
          have hnorm_lt : ‖ζ_min‖ < ρ₀ := lt_of_le_of_ne (by simpa using hζ_min_Ann.1) (fun h => hnot_bd (Or.inl h))
          have hnorm_gt : δ < ‖ζ_min‖ := lt_of_le_of_ne (by simpa [Metric.mem_ball] using hζ_min_Ann.2)
            (fun h => hnot_bd (Or.inr h.symm))

          let U_ann : Set ℂ := {ζ : ℂ | δ < ‖ζ‖ ∧ ‖ζ‖ < ρ₀}
          have hU_open : IsOpen U_ann :=
            (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
          have hg_harm : HarmonicOnNhd g U_ann := by
            intro ζ ⟨hζ_gt, hζ_lt⟩
            have hζ_ne0 : ζ ≠ 0 := norm_pos_iff.mp (lt_trans hδ_pos hζ_gt)
            have h1 : HarmonicAt v ζ := hv_harm ζ ⟨ball_subset_ball hρ₀_lt.le (by simpa using hζ_lt), by simpa using hζ_ne0⟩
            have h2 : HarmonicAt P ζ := hP_harm ζ (by simpa using hζ_lt)
            have h3 : HarmonicAt (fun x : ℂ => Real.log ‖x‖) ζ := analyticAt_id.harmonicAt_log_norm hζ_ne0
            have h4 : HarmonicAt (fun x : ℂ => c * Real.log ρ₀ - c * Real.log ‖x‖) ζ :=
              (harmonicAt_const (c * Real.log ρ₀)).sub (h3.const_smul (c := c))
            have h5 : HarmonicAt (fun x : ℂ => s * (v x - P x) + (c * Real.log ρ₀ - c * Real.log ‖x‖)) ζ :=
              ((h1.sub h2).const_smul (c := s)).add h4
            refine (harmonicAt_congr_nhds ?_).mpr h5
            filter_upwards [isOpen_ne.mem_nhds hζ_ne0] with x hx
            dsimp [g]
            rw [Real.log_div hρ₀_pos.ne' (norm_pos_iff.mpr hx).ne']; ring


          let W := connectedComponentIn U_ann ζ_min
          have hW_sub : W ⊆ U_ann := connectedComponentIn_subset U_ann ζ_min
          have hW_open : IsOpen W := hU_open.connectedComponentIn
          have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr ⟨hnorm_gt, hnorm_lt⟩
          have hW_mvp : ∀ x ∈ W, ∃ r₀ > 0, ∀ r₁ ∈ Set.Ioo 0 r₀,
              closedBall x r₁ ⊆ W ∧ circleAverage g x r₁ = g x := by
            intro x hx
            rcases Metric.isOpen_iff.mp hW_open x hx with ⟨r₀, hr₀, hbx⟩
            refine ⟨r₀, hr₀, fun r₁ hr₁ => ?_⟩
            have hcb : closedBall x r₁ ⊆ W := (closedBall_subset_ball hr₁.2).trans hbx
            have hcb_abs : closedBall x |r₁| ⊆ U_ann := by
              rw [abs_of_pos hr₁.1]; exact hcb.trans hW_sub
            exact ⟨hcb, (hg_harm.mono hcb_abs).circleAverage_eq⟩
          have hW_const := strong_min_principle_circleMVP hW_open hW_conn
            (hg_cont.mono (hW_sub.trans fun x hx => ⟨by simp [hx.2.le], by simp [Metric.mem_ball]; linarith [hx.1]⟩))
            hW_mvp (fun x hx => hmin ⟨by simp [(hW_sub hx).2.le], by simp [Metric.mem_ball]; linarith [(hW_sub hx).1]⟩)
            (mem_connectedComponentIn ⟨hnorm_gt, hnorm_lt⟩) rfl

          have hfr_ne : (frontier W).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have hclopen : IsClopen W := ⟨by rw [← frontier_subset_iff_isClosed, hemp]; exact empty_subset _, hW_open⟩
            have hW_univ : W = Set.univ :=
              isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨ζ_min, mem_connectedComponentIn ⟨hnorm_gt, hnorm_lt⟩⟩)
            have h0_mem : (0 : ℂ) ∈ W := by rw [hW_univ]; trivial
            have := (hW_sub h0_mem).1
            rw [norm_zero] at this; linarith
          rcases hfr_ne with ⟨a, ha_cl, ha_not_int⟩
          have ha_not_W : a ∉ W := by rwa [hW_open.interior_eq] at ha_not_int
          have ha_Ann : a ∈ Ann := by
            have hW_sub_Ann : W ⊆ Ann := hW_sub.trans fun x hx => ⟨by simp [hx.2.le], by simp [Metric.mem_ball]; linarith [hx.1]⟩
            exact hAnn_comp.isClosed.closure_subset_iff.mpr hW_sub_Ann ha_cl
          have ha_not_U : a ∉ U_ann := by
            intro haU
            rcases Metric.isOpen_iff.mp hU_open a haU with ⟨r₁, hr₁, hba⟩
            rcases Metric.mem_closure_iff.mp ha_cl r₁ hr₁ with ⟨x, hxW, hax⟩
            have hsub := ((convex_ball a r₁).isConnected ⟨a, mem_ball_self hr₁⟩).isPreconnected.subset_connectedComponentIn
              (by simpa [Metric.mem_ball, dist_comm] using hax) hba
            rw [← connectedComponentIn_eq hxW] at hsub
            exact ha_not_W (hsub (mem_ball_self hr₁))
          have ha_bd : ‖a‖ = ρ₀ ∨ ‖a‖ = δ := by
            have h1 : ‖a‖ ≤ ρ₀ := by simpa using ha_Ann.1
            have h2 : δ ≤ ‖a‖ := by simpa [Metric.mem_ball] using ha_Ann.2
            by_contra hneither
            push Not at hneither
            exact ha_not_U ⟨lt_of_le_of_ne h2 (Ne.symm hneither.2), lt_of_le_of_ne h1 hneither.1⟩

          have hga : g a = g ζ_min := by
            have hW_sub_Ann : W ⊆ Ann := hW_sub.trans fun x hx => ⟨by simp [hx.2.le], by simp [Metric.mem_ball]; linarith [hx.1]⟩
            have h1 : a ∈ closure {x ∈ Ann | g x = g ζ_min} :=
              closure_mono (s := W) (t := {x ∈ Ann | g x = g ζ_min})
                (fun x hx => ⟨hW_sub_Ann hx, hW_const x hx⟩) ha_cl
            have hclosed : IsClosed {x ∈ Ann | g x = g ζ_min} := by
              have hcont_sub := continuousOn_iff_continuous_domRestrict.mp hg_cont
              have hcl_pre : IsClosed ((Ann.domRestrict g) ⁻¹' {g ζ_min}) :=
                isClosed_singleton.preimage hcont_sub
              rw [isClosed_induced_iff] at hcl_pre
              rcases hcl_pre with ⟨C, hC_cl, hC_eq⟩
              have heq : {x ∈ Ann | g x = g ζ_min} = Ann ∩ C := by
                ext x
                constructor
                · rintro ⟨hxA, hxg⟩
                  have : (⟨x, hxA⟩ : Ann) ∈ (Ann.domRestrict g) ⁻¹' {g ζ_min} := hxg
                  rw [← hC_eq] at this
                  exact ⟨hxA, this⟩
                · rintro ⟨hxA, hxC⟩
                  have : (⟨x, hxA⟩ : Ann) ∈ ((↑) : Ann → ℂ) ⁻¹' C := hxC
                  rw [hC_eq] at this
                  exact ⟨hxA, this⟩
              rw [heq]
              exact hAnn_comp.isClosed.inter hC_cl
            exact (hclosed.closure_eq ▸ h1).2
          linarith [hg_bdry a ha_Ann ha_bd]
        have hle_ζ₀ : g ζ_min ≤ g ζ₀ := hmin ⟨ball_subset_closedBall hζ₀_ball, by simp [Metric.mem_ball]; linarith⟩
        have hc_eq : c * Real.log (ρ₀ / ‖ζ₀‖) = ε := div_mul_cancel₀ ε hlog_pos.ne'
        dsimp [g] at hle_ζ₀
        linarith
      intro ζ hζ
      by_cases h0 : ζ = 0
      · subst h0

        have hseq : Tendsto (fun n : ℕ => ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ρ₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          rw [← Complex.ofReal_zero]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
        have hmem_punc : ∀ n : ℕ, ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ₀ \ {0} := fun n => by
          have hpos : 0 < ρ₀ / ((n : ℝ) + 2) := by positivity
          have hlt : ρ₀ / ((n : ℝ) + 2) < ρ₀ := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          refine ⟨by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
            exact hlt, ?_⟩
          intro h0'
          have : ρ₀ / ((n : ℝ) + 2) = 0 := Complex.ofReal_eq_zero.mp h0'
          linarith
        have hv_lim := (hv_cont 0 (hcb_sub (mem_closedBall_self hρ₀_pos.le))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Filter.Eventually.of_forall fun n => hcb_sub (ball_subset_closedBall (hmem_punc n).1)))
        have hP_lim := (hP_cont 0 (mem_closedBall_self hρ₀_pos.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Filter.Eventually.of_forall fun n => ball_subset_closedBall (hmem_punc n).1))
        have heq_n : ∀ n : ℕ, v ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ) = P ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ) := fun n => by
          have h1 := hge_barrier 1 (Or.inl rfl) _ (hmem_punc n)
          have h2 := hge_barrier (-1) (Or.inr rfl) _ (hmem_punc n)
          linarith
        have hv_lim' : Tendsto (fun n : ℕ => P ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (v 0)) :=
          hv_lim.congr heq_n
        exact tendsto_nhds_unique hv_lim' hP_lim
      · have h1 := hge_barrier 1 (Or.inl rfl) ζ ⟨hζ, by simpa using h0⟩
        have h2 := hge_barrier (-1) (Or.inr rfl) ζ ⟨hζ, by simpa using h0⟩
        linarith

    have hζw_ball : ζ_w ∈ ball (0 : ℂ) ρ₀ := by simpa using hρ₀_gt
    have hv_ζw : v ζ_w = circleAverage (poissonKernel 0 ζ_w • v) 0 ρ₀ := by
      have := hv_eq_P ζ_w hζw_ball
      simpa only [P, hζw_ball, ↓reduceIte] using this
    have hv_0 : L = circleAverage v 0 ρ₀ := by
      have h0_eq := hv_eq_P 0 (mem_ball_self hρ₀_pos)
      have hP0 : P 0 = circleAverage (poissonKernel 0 0 • v) 0 ρ₀ := by
        simp only [P, mem_ball_self hρ₀_pos, ↓reduceIte]
      rw [hP0] at h0_eq
      have hv0 : v 0 = L := by simp [v]
      rw [hv0] at h0_eq
      rw [h0_eq]
      refine circleAverage_congr_sphere fun z hz => ?_
      have hz_ne : z ≠ 0 := by
        intro h0; rw [h0, Metric.mem_sphere, dist_zero_left, norm_zero, abs_of_pos hρ₀_pos] at hz; linarith
      simp [poissonKernel_def, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne))]
    rw [hv_ζw, hv_0]
    have hP_cont_w : ContinuousOn (poissonKernel 0 ζ_w) (sphere 0 ρ₀) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      have hcont := continuousOn_herglotzRieszKernel_sphere (by
        rw [Metric.mem_sphere, abs_of_pos hρ₀_pos]
        exact ne_of_lt (Metric.mem_ball.mp hζw_ball))
      rw [abs_of_pos hρ₀_pos] at hcont
      exact Complex.continuous_re.comp_continuousOn hcont
    have hci_lhs : CircleIntegrable (poissonKernel 0 ζ_w • v) 0 ρ₀ :=
      (hP_cont_w.smul hv_sph).circleIntegrable hρ₀_pos.le
    have hci_rhs : CircleIntegrable (fun z : ℂ => ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * v z) 0 ρ₀ :=
      (continuousOn_const.mul hv_sph).circleIntegrable hρ₀_pos.le
    have hmono : circleAverage (poissonKernel 0 ζ_w • v) 0 ρ₀ ≤
        circleAverage (fun z : ℂ => ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * v z) 0 ρ₀ := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine intervalIntegral.integral_mono_on (by positivity) hci_lhs hci_rhs fun θ _ => ?_
      have hz_sph : circleMap 0 ρ₀ θ ∈ sphere (0 : ℂ) ρ₀ := circleMap_mem_sphere 0 hρ₀_pos.le θ
      have hkernel := re_herglotzRieszKernel_le hz_sph hζw_ball
      have hkeq : poissonKernel 0 ζ_w (circleMap 0 ρ₀ θ) =
          ((circleMap 0 ρ₀ θ - 0 + (ζ_w - 0)) / ((circleMap 0 ρ₀ θ - 0) - (ζ_w - 0))).re := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]; rfl
      change poissonKernel 0 ζ_w (circleMap 0 ρ₀ θ) * v (circleMap 0 ρ₀ θ) ≤
        ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * v (circleMap 0 ρ₀ θ)
      rw [hkeq]
      have hv_ge : 0 ≤ v (circleMap 0 ρ₀ θ) := hv_nn _ (hcb_sub (sphere_subset_closedBall hz_sph))
      simpa using mul_le_mul_of_nonneg_right hkernel hv_ge
    rwa [circleAverage_const_mul'] at hmono

  have hv_ζw_eq : v ζ_w = u w := by
    have hζw_ne : ζ_w ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (norm_pos_iff.mp hw_pos)
    have hinv : (r : ℂ) / ζ_w = w := by dsimp [ζ_w]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne', norm_pos_iff.mp hw_pos]
    simp [v, hζw_ne, hinv]
  have hfinal : v ζ_w ≤ ((1 + ‖ζ_w‖) / (1 - ‖ζ_w‖)) * L := by
    have hlim : Tendsto (fun n : ℕ =>
        (((1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) + ‖ζ_w‖) /
          ((1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) - ‖ζ_w‖)) * L)
        atTop (𝓝 (((1 + ‖ζ_w‖) / (1 - ‖ζ_w‖)) * L)) := by
      have hρ : Tendsto (fun n : ℕ => 1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      exact ((hρ.add tendsto_const_nhds).div (hρ.sub tendsto_const_nhds) (by linarith)).mul_const L
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    have h1 : 0 < 1 - ‖ζ_w‖ := sub_pos.mpr hζw_lt1
    have h2 : (1 - ‖ζ_w‖) / ((n : ℝ) + 2) < 1 - ‖ζ_w‖ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h3 : 0 < (1 - ‖ζ_w‖) / ((n : ℝ) + 2) := by positivity
    exact hbound_ρ₀ (1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) (by linarith) (by linarith)
  rw [hv_ζw_eq, hζw_norm] at hfinal
  have hrew : (1 + r / ‖w‖) / (1 - r / ‖w‖) = (‖w‖ + r) / (‖w‖ - r) := by
    have hsub_ne : ‖w‖ - r ≠ 0 := by linarith
    field_simp [hw_pos.ne', hsub_ne]
  rwa [hrew] at hfinal

end Jsp0863



















open scoped ENNReal NNReal Topology CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863




noncomputable def invMap (w z : ℂ) : ℂ := (z - w)⁻¹


noncomputable def invMapSymm (w ζ : ℂ) : ℂ := w + ζ⁻¹

lemma invMap_continuousOn {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) : ContinuousOn (invMap w) H := by
  intro z hz
  have hne : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ hz))
  exact (continuousAt_id.sub continuousAt_const).inv₀ hne |>.continuousWithinAt

lemma isCompact_invImage {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ) :
    IsCompact (invMap w '' H) :=
  hH.image_of_continuousOn (invMap_continuousOn hw)


noncomputable def invHomeomorph {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) : H ≃ₜ (invMap w '' H) where
  toFun z := ⟨invMap w z.1, ⟨z.1, z.2, rfl⟩⟩
  invFun ζ := ⟨invMapSymm w ζ.1, by
    rcases ζ.2 with ⟨z, hz, hzeq⟩
    have hne : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ hz))
    have : invMapSymm w ζ.1 = z := by
      rw [← hzeq, invMapSymm, invMap, inv_inv, add_sub_cancel]
    rwa [this]⟩
  left_inv z := by
    apply Subtype.ext
    have hne : z.1 - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ z.2))
    simp [invMapSymm, invMap]
  right_inv ζ := by
    apply Subtype.ext
    rcases ζ.2 with ⟨z, hz, hzeq⟩
    have hne : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ hz))
    simp [invMapSymm, ← hzeq, invMap]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (invMap_continuousOn hw).comp_continuous continuous_subtype_val (fun z => z.2)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.add (Continuous.inv₀ continuous_subtype_val fun ζ => ?_)
    rcases ζ.2 with ⟨z, hz, hzeq⟩
    rw [← hzeq, invMap]
    exact inv_ne_zero (sub_ne_zero.mpr fun h => hw (h ▸ hz))


noncomputable def pushInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    ProbabilityMeasure (invMap w '' H) :=
  ⟨ρ.toMeasure.map (invHomeomorph hw),
    by infer_instance⟩


noncomputable def pullInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ' : ProbabilityMeasure (invMap w '' H)) : ProbabilityMeasure H :=
  ⟨ρ'.toMeasure.map (invHomeomorph hw).symm,
    by infer_instance⟩

lemma pushInv_pullInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ' : ProbabilityMeasure (invMap w '' H)) :
    pushInv hw (pullInv hw ρ') = ρ' := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ρ'.toMeasure.map (invHomeomorph hw).symm).map (invHomeomorph hw) = ρ'.toMeasure
  rw [Measure.map_map (invHomeomorph hw).continuous.measurable (invHomeomorph hw).symm.continuous.measurable]
  simp

lemma pullInv_pushInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    pullInv hw (pushInv hw ρ) = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ρ.toMeasure.map (invHomeomorph hw)).map (invHomeomorph hw).symm = ρ.toMeasure
  rw [Measure.map_map (invHomeomorph hw).symm.continuous.measurable (invHomeomorph hw).continuous.measurable]
  simp

lemma toComplexMeasure_pushInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    toComplexMeasure (pushInv hw ρ) = (toComplexMeasure ρ).map (invMap w) := by
  change (ρ.toMeasure.map (invHomeomorph hw)).map ((↑) : (invMap w '' H) → ℂ) =
    (ρ.toMeasure.map ((↑) : H → ℂ)).map (invMap w)
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  rw [Measure.map_map continuous_subtype_val.measurable (invHomeomorph hw).continuous.measurable,
    Measure.map_map hmeas_inv continuous_subtype_val.measurable]
  rfl

lemma norm_invMap_sub {w z₁ z₂ : ℂ} (h1 : z₁ ≠ w) (h2 : z₂ ≠ w) :
    ‖invMap w z₁ - invMap w z₂‖ = ‖z₁ - z₂‖ / (‖z₁ - w‖ * ‖z₂ - w‖) := by
  have h1' : z₁ - w ≠ 0 := sub_ne_zero.mpr h1
  have h2' : z₂ - w ≠ 0 := sub_ne_zero.mpr h2
  have hsub : invMap w z₁ - invMap w z₂ = (z₂ - z₁) / ((z₁ - w) * (z₂ - w)) := by
    unfold invMap
    field_simp [h1', h2']
    ring
  rw [hsub, norm_div, norm_mul, norm_sub_rev]

lemma integrable_log_norm_sub_of_compl {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ : ProbabilityMeasure H) :
    Integrable (fun z : ℂ => Real.log ‖z - w‖) (toComplexMeasure ρ) := by
  have hcont : ContinuousOn (fun z : ℂ => Real.log ‖z - w‖) H := fun z hz => by
    have hne : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hw (h ▸ hz))
    have hnorm : ContinuousAt (fun x : ℂ => ‖x - w‖) z := (continuousAt_id.sub continuousAt_const).norm
    exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ‖x - w‖) (Real.continuousAt_log hne) hnorm).continuousWithinAt
  obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn hcont
  have hmem : ∀ᵐ z ∂(toComplexMeasure ρ), z ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ρ
  refine Integrable.mono' (integrable_const M)
    (Real.measurable_log.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable ?_
  filter_upwards [hmem] with z hz
  exact hM z hz


theorem logEnergy_pushInv {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ : ProbabilityMeasure H) :
    logEnergy (toComplexMeasure (pushInv hw ρ)) =
      logEnergy (toComplexMeasure ρ) +
        ((2 * ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure ρ) : ℝ) : EReal) := by
  let H' := invMap w '' H
  have hH' : IsCompact H' := isCompact_invImage hH hw
  let ν := toComplexMeasure ρ
  let ν' := toComplexMeasure (pushInv hw ρ)
  have hν'_eq : ν' = ν.map (invMap w) := toComplexMeasure_pushInv hw ρ
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  rcases hH'.isBounded.subset_closedBall (0 : ℂ) with ⟨R', hH'R'⟩
  have hsupp_ν : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ρ)
  have hsupp_ν' : ν' (closedBall (0 : ℂ) R')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hH'R')
      (toComplexMeasure_compl_eq_zero hH'.isClosed (pushInv hw ρ))
  have hcont_log : ContinuousOn (fun z : ℂ => Real.log ‖z - w‖) H := fun z hz => by
    have hne : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hw (h ▸ hz))
    have hnorm : ContinuousAt (fun x : ℂ => ‖x - w‖) z := (continuousAt_id.sub continuousAt_const).norm
    exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ‖x - w‖) (Real.continuousAt_log hne) hnorm).continuousWithinAt
  obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn hcont_log
  have hM_nn : 0 ≤ M := by
    by_cases hne : H.Nonempty
    · rcases hne with ⟨z₀, hz₀⟩; exact le_trans (norm_nonneg _) (hM z₀ hz₀)
    · exfalso
      have h0 : H = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have h1 : ν Hᶜ = 0 := toComplexMeasure_compl_eq_zero hH.isClosed ρ
      rw [h0, Set.compl_empty, measure_univ] at h1
      exact one_ne_zero h1
  have hmem_prod : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν), p.1 ∈ H ∧ p.2 ∈ H := by
    have hmem : ∀ᵐ z ∂ν, z ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ρ
    have h1 : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν), p.1 ∈ H := Measure.quasiMeasurePreserving_fst.ae hmem
    have h2 : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν), p.2 ∈ H := Measure.quasiMeasurePreserving_snd.ae hmem
    exact h1.and h2
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hprod_map : ν'.prod ν' = (ν.prod ν).map (Prod.map (invMap w) (invMap w)) := by
    rw [hν'_eq]; exact Measure.map_prod_map ν ν hmeas_inv hmeas_inv

  have hinv_diff : ∀ p : ℂ × ℂ, p.1 ∈ H → p.2 ∈ H →
      logInvPosENN (invMap w p.1) (invMap w p.2) ≤ logInvPosENN p.1 p.2 + ENNReal.ofReal (2 * M) ∧
      logInvPosENN p.1 p.2 ≤ logInvPosENN (invMap w p.1) (invMap w p.2) + ENNReal.ofReal (2 * M) := by
    intro p h1 h2
    have hne1 : p.1 ≠ w := fun h => hw (h ▸ h1)
    have hne2 : p.2 ≠ w := fun h => hw (h ▸ h2)
    by_cases heq : p.1 = p.2
    · simp [logInvPosENN, heq]
    · have hne' : invMap w p.1 ≠ invMap w p.2 := by
        intro h
        have hinv := congr_arg (invMapSymm w) h
        simp [invMapSymm, invMap] at hinv
        exact heq hinv
      have hnorm := norm_invMap_sub hne1 hne2
      have hpos12 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hpos1 : 0 < ‖p.1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
      have hpos2 : 0 < ‖p.2 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
      have hlog_eq : Real.log ‖invMap w p.1 - invMap w p.2‖ =
          Real.log ‖p.1 - p.2‖ - Real.log ‖p.1 - w‖ - Real.log ‖p.2 - w‖ := by
        rw [hnorm, Real.log_div hpos12.ne' (mul_pos hpos1 hpos2).ne', Real.log_mul hpos1.ne' hpos2.ne']
        ring
      have hb1 : |Real.log ‖p.1 - w‖| ≤ M := by simpa [Real.norm_eq_abs] using hM p.1 h1
      have hb2 : |Real.log ‖p.2 - w‖| ≤ M := by simpa [Real.norm_eq_abs] using hM p.2 h2
      have habs : |Real.log ‖p.1 - w‖ + Real.log ‖p.2 - w‖| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith)
      simp only [logInvPosENN, heq, hne', ↓reduceIte]
      rw [← ENNReal.ofReal_add (le_max_left _ _) (by linarith),
        ← ENNReal.ofReal_add (le_max_left _ _) (by linarith)]
      constructor
      · refine ENNReal.ofReal_le_ofReal (max_le (by linarith [le_max_left (0 : ℝ) (-Real.log ‖p.1 - p.2‖)]) ?_)
        have := (abs_le.mp habs).2
        linarith [le_max_right (0 : ℝ) (-Real.log ‖p.1 - p.2‖)]
      · refine ENNReal.ofReal_le_ofReal (max_le (by linarith [le_max_left (0 : ℝ) (-Real.log ‖invMap w p.1 - invMap w p.2‖)]) ?_)
        have := (abs_le.mp habs).1
        linarith [le_max_right (0 : ℝ) (-Real.log ‖invMap w p.1 - invMap w p.2‖)]

  have hfin_iff : logEnergy ν' = ⊤ ↔ logEnergy ν = ⊤ := by
    have hinv_eq_top : ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] {R₀ : ℝ},
        μ (closedBall (0 : ℂ) R₀)ᶜ = 0 →
        (logEnergy μ = ⊤ ↔ ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ.prod μ) = ⊤) := by
      intro μ _ R₀ hsupp
      unfold logEnergy
      have hpos_nt : ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μ.prod μ) ≠ ⊤ :=
        (lintegral_logPosENN_lt_top μ μ hsupp hsupp).ne
      constructor
      · intro htop
        by_contra hnt
        rw [ereal_coe_ennreal_eq_toReal hnt, ereal_coe_ennreal_eq_toReal hpos_nt, ← EReal.coe_sub] at htop
        exact EReal.coe_ne_top _ htop
      · intro htop
        rw [htop, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, EReal.top_sub_coe]
    rw [hinv_eq_top ν' hsupp_ν', hinv_eq_top ν hsupp_ν, hprod_map,
      lintegral_map measurable_logInvPosENN (hmeas_inv.prodMap hmeas_inv)]
    constructor
    · intro htop
      have htop' : ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν) = ⊤ := htop
      by_contra hnt
      have hle : ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν) ≤
          (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
        calc ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν)
            ≤ ∫⁻ p : ℂ × ℂ, (logInvPosENN p.1 p.2 + ENNReal.ofReal (2 * M)) ∂(ν.prod ν) :=
              lintegral_mono_ae (hmem_prod.mono fun p hp => (hinv_diff p hp.1 hp.2).1)
          _ = (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [htop'] at hle
      exact ENNReal.add_ne_top.mpr ⟨hnt, ENNReal.ofReal_ne_top⟩ (top_unique hle)
    · intro htop
      change ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν) = ⊤
      by_contra hnt
      have hle : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν) ≤
          (∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
        calc ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν)
            ≤ ∫⁻ p : ℂ × ℂ, (logInvPosENN (invMap w p.1) (invMap w p.2) + ENNReal.ofReal (2 * M)) ∂(ν.prod ν) :=
              lintegral_mono_ae (hmem_prod.mono fun p hp => (hinv_diff p hp.1 hp.2).2)
          _ = (∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [htop] at hle
      exact ENNReal.add_ne_top.mpr ⟨hnt, ENNReal.ofReal_ne_top⟩ (top_unique hle)

  by_cases htop : logEnergy ν = ⊤
  · rw [hfin_iff.mpr htop, htop, EReal.top_add_coe]
  · have htop' : logEnergy ν' ≠ ⊤ := fun h => htop (hfin_iff.mp h)
    have hnb : logEnergy ν ≠ ⊥ := logEnergy_ne_bot ν hsupp_ν
    have hnb' : logEnergy ν' ≠ ⊥ := logEnergy_ne_bot ν' hsupp_ν'
    have hp := integrable_log_norm_of_mutualLogEnergy_ne_top ν ν hsupp_ν hsupp_ν
      (by rwa [mutualLogEnergy_self])
    have hp' := integrable_log_norm_of_mutualLogEnergy_ne_top ν' ν' hsupp_ν' hsupp_ν'
      (by rwa [mutualLogEnergy_self])
    rw [mutualLogEnergy_self] at hp hp'
    rw [← EReal.coe_toReal htop' hnb', ← EReal.coe_toReal htop hnb, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, hp'.2.2, hp.2.2]

    have hmap_int : ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂(ν'.prod ν') =
        ∫ p : ℂ × ℂ, Real.log ‖invMap w p.1 - invMap w p.2‖ ∂(ν.prod ν) := by
      rw [hprod_map]
      exact integral_map (hmeas_inv.prodMap hmeas_inv).aemeasurable
        (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).aestronglyMeasurable
    rw [hmap_int]
    have hint_w : Integrable (fun z : ℂ => Real.log ‖z - w‖) ν :=
      integrable_log_norm_sub_of_compl hH hw ρ
    have hint_fst : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - w‖) (ν.prod ν) :=
      hint_w.comp_fst ν
    have hint_snd : Integrable (fun p : ℂ × ℂ => Real.log ‖p.2 - w‖) (ν.prod ν) :=
      hint_w.comp_snd ν
    have hae_eq : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν),
        Real.log ‖invMap w p.1 - invMap w p.2‖ =
          Real.log ‖p.1 - p.2‖ - Real.log ‖p.1 - w‖ - Real.log ‖p.2 - w‖ := by
      filter_upwards [hmem_prod, hp.2.1] with p ⟨h1, h2⟩ hne
      have hne1 : p.1 ≠ w := fun h => hw (h ▸ h1)
      have hne2 : p.2 ≠ w := fun h => hw (h ▸ h2)
      have hpos12 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hpos1 : 0 < ‖p.1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
      have hpos2 : 0 < ‖p.2 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
      rw [norm_invMap_sub hne1 hne2, Real.log_div hpos12.ne' (mul_pos hpos1 hpos2).ne',
        Real.log_mul hpos1.ne' hpos2.ne']
      ring
    have hsub1 : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖ - Real.log ‖p.1 - w‖) (ν.prod ν) :=
      hp.1.sub hint_fst
    rw [integral_congr_ae hae_eq, integral_sub hsub1 hint_snd, integral_sub hp.1 hint_fst]
    have hf1 : ∫ p : ℂ × ℂ, Real.log ‖p.1 - w‖ ∂(ν.prod ν) = ∫ z : ℂ, Real.log ‖z - w‖ ∂ν := by
      rw [integral_prod _ hint_fst]; simp
    have hf2 : ∫ p : ℂ × ℂ, Real.log ‖p.2 - w‖ ∂(ν.prod ν) = ∫ z : ℂ, Real.log ‖z - w‖ ∂ν := by
      rw [integral_prod _ hint_snd]; simp
    rw [hf1, hf2]
    ring

lemma logCap_invImage_pos {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    0 < logCap (invMap w '' H) := by
  have hH' := isCompact_invImage hH hw
  obtain ⟨hne, hV_nt⟩ := (logCap_pos_iff hH).mp hcap
  rw [logCap_pos_iff hH']
  refine ⟨hne.image _, ?_⟩
  let μ := equilibMeasure hH hne
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ := by
    rw [logEnergy_equilibMeasure hH hne]; exact hV_nt
  have hpush_nt : logEnergy (toComplexMeasure (pushInv hw μ)) ≠ ⊤ := by
    rw [logEnergy_pushInv hH hw μ]
    exact EReal.add_ne_top hμ_nt (EReal.coe_ne_top _)
  intro htop
  have hle : robinConst (invMap w '' H) ≤ logEnergy (toComplexMeasure (pushInv hw μ)) :=
    iInf_le _ (pushInv hw μ)
  rw [htop] at hle
  exact hpush_nt (top_unique hle)





noncomputable def balayageMeasure {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) : ProbabilityMeasure H :=
  pullInv hw (equilibMeasure (isCompact_invImage hH hw)
    (((logCap_pos_iff hH).mp hcap).1.image _))


noncomputable def balayageEnergy {H : Set ℂ} (w : ℂ) (ρ : ProbabilityMeasure H) : EReal :=
  logEnergy (toComplexMeasure ρ) +
    ((2 * ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure ρ) : ℝ) : EReal)

lemma balayageEnergy_eq_logEnergy_pushInv {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ : ProbabilityMeasure H) :
    balayageEnergy w ρ = logEnergy (toComplexMeasure (pushInv hw ρ)) :=
  (logEnergy_pushInv hH hw ρ).symm

lemma pushInv_balayageMeasure {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    pushInv hw (balayageMeasure hH hcap hw) =
      equilibMeasure (isCompact_invImage hH hw) (((logCap_pos_iff hH).mp hcap).1.image _) :=
  pushInv_pullInv hw _

lemma logEnergy_balayageMeasure_ne_top {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    logEnergy (toComplexMeasure (balayageMeasure hH hcap hw)) ≠ ⊤ := by
  have hcap' := logCap_invImage_pos hH hcap hw
  have hH' := isCompact_invImage hH hw
  have hV'_nt := ((logCap_pos_iff hH').mp hcap').2
  have hpush : logEnergy (toComplexMeasure (pushInv hw (balayageMeasure hH hcap hw))) =
      robinConst (invMap w '' H) := by
    rw [pushInv_balayageMeasure]
    exact logEnergy_equilibMeasure hH' _
  intro htop
  rw [logEnergy_pushInv hH hw, htop, EReal.top_add_coe] at hpush
  exact hV'_nt hpush.symm

lemma balayageMeasure_isMin {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    balayageEnergy w (balayageMeasure hH hcap hw) ≤ balayageEnergy w ρ := by
  rw [balayageEnergy_eq_logEnergy_pushInv hH hw, balayageEnergy_eq_logEnergy_pushInv hH hw,
    pushInv_balayageMeasure, logEnergy_equilibMeasure (isCompact_invImage hH hw)]
  exact iInf_le _ (pushInv hw ρ)

lemma eq_balayageMeasure_of_isMin {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) {ρ : ProbabilityMeasure H}
    (hmin : balayageEnergy w ρ ≤ balayageEnergy w (balayageMeasure hH hcap hw)) :
    ρ = balayageMeasure hH hcap hw := by
  have hH' := isCompact_invImage hH hw
  have hcap' := logCap_invImage_pos hH hcap hw
  have hV'_nt := ((logCap_pos_iff hH').mp hcap').2
  rw [balayageEnergy_eq_logEnergy_pushInv hH hw, balayageEnergy_eq_logEnergy_pushInv hH hw,
    pushInv_balayageMeasure, logEnergy_equilibMeasure hH'] at hmin
  have h1 : logEnergy (toComplexMeasure (pushInv hw ρ)) = robinConst (invMap w '' H) :=
    le_antisymm hmin (iInf_le _ _)
  have h2 : logEnergy (toComplexMeasure (equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _))) =
      robinConst (invMap w '' H) := logEnergy_equilibMeasure hH' _
  have heq' : pushInv hw ρ = equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _) :=
    eq_of_isMin_logEnergy hH' hV'_nt h1 h2
  have := congr_arg (pullInv hw) heq'
  rwa [pullInv_pushInv] at this




noncomputable def greenFunc {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H) (w : ℂ) : ℝ :=
  logPotential (toComplexMeasure (equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1)) w -
    Real.log (logCap H)


lemma logPotential_balayage_eq_inv {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) {z : ℂ} (hzw : z ≠ w) :
    let hH' := isCompact_invImage hH hw
    let μ' := equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _)
    let ν := balayageMeasure hH hcap hw
    logPotentialEReal (toComplexMeasure ν) z ≠ ⊥ ∧
      Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure ν) ∧
      logPotential (toComplexMeasure ν) z =
        logPotential (toComplexMeasure μ') (invMap w z) + Real.log ‖z - w‖ +
          ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure ν) := by
  intro hH' μ' ν
  have hcap' := logCap_invImage_pos hH hcap hw
  have hμ'_eq : toComplexMeasure μ' = (toComplexMeasure ν).map (invMap w) := by
    have := toComplexMeasure_pushInv hw ν
    rwa [pushInv_balayageMeasure] at this
  have hfr' := frostman_ge_everywhere hH' hcap' (invMap w z)
  have hint_μ' : Integrable (fun τ : ℂ => Real.log ‖invMap w z - τ‖) (toComplexMeasure μ') := hfr'.2.1
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hint_comp : Integrable (fun t : ℂ => Real.log ‖invMap w z - invMap w t‖) (toComplexMeasure ν) := by
    rw [hμ'_eq] at hint_μ'
    exact hint_μ'.comp_measurable hmeas_inv
  have hint_w : Integrable (fun t : ℂ => Real.log ‖t - w‖) (toComplexMeasure ν) :=
    integrable_log_norm_sub_of_compl hH hw ν
  have hmem : ∀ᵐ t ∂(toComplexMeasure ν), t ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ν
  rcases hH'.isBounded.subset_closedBall (0 : ℂ) with ⟨R', hH'R'⟩
  have hsupp_μ' : toComplexMeasure μ' (closedBall (0 : ℂ) R')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hH'R') (toComplexMeasure_compl_eq_zero hH'.isClosed μ')
  have hsing_μ' : toComplexMeasure μ' {invMap w z} = 0 :=
    (integrable_and_eq_of_logPotentialEReal_ne_bot (toComplexMeasure μ') hsupp_μ' hfr'.1).2.1
  have hae_ne : ∀ᵐ t ∂(toComplexMeasure ν), z ≠ t := by
    rw [ae_iff]
    have hsub : {t : ℂ | ¬z ≠ t} ⊆ Hᶜ ∪ invMap w ⁻¹' {invMap w z} := by
      intro t ht
      have htz : z = t := not_not.mp ht
      right; simp [htz]
    have hpre0 : toComplexMeasure ν (invMap w ⁻¹' {invMap w z}) = 0 := by
      rw [← Measure.map_apply hmeas_inv (measurableSet_singleton _), ← hμ'_eq, hsing_μ']
    exact measure_mono_null hsub (measure_union_null (toComplexMeasure_compl_eq_zero hH.isClosed ν) hpre0)
  have hae_log : ∀ᵐ t ∂(toComplexMeasure ν),
      Real.log ‖z - t‖ = Real.log ‖invMap w z - invMap w t‖ + Real.log ‖z - w‖ + Real.log ‖t - w‖ := by
    filter_upwards [hmem, hae_ne] with t ht hne
    have htw : t ≠ w := fun h => hw (h ▸ ht)
    have hpos_zt : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_zw : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    have hpos_tw : 0 < ‖t - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htw)
    rw [norm_invMap_sub hzw htw, Real.log_div hpos_zt.ne' (mul_pos hpos_zw hpos_tw).ne',
      Real.log_mul hpos_zw.ne' hpos_tw.ne']
    ring
  have hint_z : Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure ν) :=
    ((hint_comp.add (integrable_const _)).add hint_w).congr (hae_log.mono fun _ h => h.symm)
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsupp_ν : toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hnb : logPotentialEReal (toComplexMeasure ν) z ≠ ⊥ := by
    rw [logPotentialEReal_ne_bot_iff _ hsupp_ν z]
    have hle : ∫⁻ t : ℂ, logInvPosENN z t ∂(toComplexMeasure ν) ≤
        ∫⁻ t : ℂ, ‖Real.log ‖z - t‖‖ₑ ∂(toComplexMeasure ν) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne] with t ht
      simp only [logInvPosENN, ht, ↓reduceIte]
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))
    exact ne_of_lt (lt_of_le_of_lt hle hint_z.2)
  refine ⟨hnb, hint_z, ?_⟩
  have hint_map : logPotential (toComplexMeasure μ') (invMap w z) =
      ∫ t : ℂ, Real.log ‖invMap w z - invMap w t‖ ∂(toComplexMeasure ν) := by
    unfold logPotential
    rw [hμ'_eq]
    exact integral_map hmeas_inv.aemeasurable
      (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable
  have hadd1 : Integrable (fun t : ℂ => Real.log ‖invMap w z - invMap w t‖ + Real.log ‖z - w‖)
      (toComplexMeasure ν) := hint_comp.add (integrable_const _)
  rw [hint_map]
  unfold logPotential
  rw [integral_congr_ae hae_log, integral_add hadd1 hint_w,
    integral_add hint_comp (integrable_const _), integral_const, probReal_univ, one_smul]


lemma balayage_const_eq_neg_greenFunc {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    Real.log (logCap (invMap w '' H)) +
      ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure (balayageMeasure hH hcap hw)) =
      -greenFunc hH hcap w := by
  let H' := invMap w '' H
  have hH' := isCompact_invImage hH hw
  have hcap' := logCap_invImage_pos hH hcap hw
  let hHne := ((logCap_pos_iff hH).mp hcap).1
  let μ := equilibMeasure hH hHne
  let ν := balayageMeasure hH hcap hw
  let μ' := equilibMeasure hH' (hHne.image _)
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed μ)
  have hsupp_ν : toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hμ_fin : logEnergy (toComplexMeasure μ) ≠ ⊤ := by
    rw [logEnergy_equilibMeasure hH hHne]; exact ((logCap_pos_iff hH).mp hcap).2
  have hν_fin : logEnergy (toComplexMeasure ν) ≠ ⊤ := logEnergy_balayageMeasure_ne_top hH hcap hw

  have hpush_μ_fin : logEnergy (toComplexMeasure (pushInv hw μ)) ≠ ⊤ := by
    rw [logEnergy_pushInv hH hw μ]
    exact EReal.add_ne_top hμ_fin (EReal.coe_ne_top _)
  have hae_μ' := frostman_ae_le_of_finite_energy hH' hcap' (pushInv hw μ) hpush_μ_fin
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hae_μ_inv : ∀ᵐ z ∂(toComplexMeasure μ),
      logPotential (toComplexMeasure μ') (invMap w z) ≤ Real.log (logCap H') := by
    have h1 : ∀ᵐ ζ ∂((toComplexMeasure μ).map (invMap w)),
        logPotential (toComplexMeasure μ') ζ ≤ Real.log (logCap H') := by
      rw [← toComplexMeasure_pushInv hw μ]; exact hae_μ'.mono fun _ h => h.2
    exact ae_of_ae_map hmeas_inv.aemeasurable h1
  have hmem_μ : ∀ᵐ z ∂(toComplexMeasure μ), z ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed μ
  have hae_ν_eq : ∀ᵐ z ∂(toComplexMeasure μ),
      logPotential (toComplexMeasure ν) z =
        Real.log (logCap H') + Real.log ‖z - w‖ +
          ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure ν) := by
    filter_upwards [hmem_μ, hae_μ_inv] with z hz hle
    have hzw : z ≠ w := fun h => hw (h ▸ hz)
    have hge := (frostman_ge_everywhere hH' hcap' (invMap w z)).2.2
    have heq := (logPotential_balayage_eq_inv hH hcap hw hzw).2.2
    have hval : logPotential (toComplexMeasure μ') (invMap w z) = Real.log (logCap H') :=
      le_antisymm hle hge
    linarith

  have hmut_fin := (mutualLogEnergy_ne_top_and_le (toComplexMeasure μ) (toComplexMeasure ν)
    hsupp_μ hsupp_ν hμ_fin hν_fin).1
  have hprod_int := (integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure μ) (toComplexMeasure ν)
    hsupp_μ hsupp_ν hmut_fin).1
  have hlhs : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure μ) = Real.log (logCap H) := by
    have hswap : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure μ) =
        ∫ t : ℂ, logPotential (toComplexMeasure μ) t ∂(toComplexMeasure ν) := by
      unfold logPotential
      rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_sub_rev]
    rw [hswap]
    have hae_ν := frostman_ae_le_of_finite_energy hH hcap ν hν_fin
    have hae_eq_cap : ∀ᵐ t ∂(toComplexMeasure ν),
        logPotential (toComplexMeasure μ) t = Real.log (logCap H) := by
      filter_upwards [hae_ν] with t ht
      exact le_antisymm ht.2 (frostman_ge_everywhere hH hcap t).2.2
    rw [integral_congr_ae hae_eq_cap, integral_const, probReal_univ, one_smul]
  have hint_w_μ : Integrable (fun z : ℂ => Real.log ‖z - w‖) (toComplexMeasure μ) :=
    integrable_log_norm_sub_of_compl hH hw μ
  have hrhs : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure μ) =
      Real.log (logCap H') + logPotential (toComplexMeasure μ) w +
        ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure ν) := by
    have hadd1 : Integrable (fun z : ℂ => Real.log (logCap H') + Real.log ‖z - w‖) (toComplexMeasure μ) :=
      (integrable_const _).add hint_w_μ
    rw [integral_congr_ae hae_ν_eq,
      integral_add hadd1 (integrable_const _),
      integral_add (integrable_const _) hint_w_μ,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
    have hlog_sym : ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure μ) =
        logPotential (toComplexMeasure μ) w := by
      unfold logPotential
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_sub_rev]
    rw [hlog_sym]
  unfold greenFunc
  linarith


theorem balayage_potential_ge {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) {z : ℂ} (hzw : z ≠ w) :
    logPotentialEReal (toComplexMeasure (balayageMeasure hH hcap hw)) z ≠ ⊥ ∧
      Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure (balayageMeasure hH hcap hw)) ∧
      Real.log ‖z - w‖ - greenFunc hH hcap w ≤
        logPotential (toComplexMeasure (balayageMeasure hH hcap hw)) z := by
  have h1 := logPotential_balayage_eq_inv hH hcap hw hzw
  have h2 := (frostman_ge_everywhere (isCompact_invImage hH hw) (logCap_invImage_pos hH hcap hw)
    (invMap w z)).2.2
  have h3 := balayage_const_eq_neg_greenFunc hH hcap hw
  refine ⟨h1.1, h1.2.1, ?_⟩
  linarith [h1.2.2]


theorem balayage_potential_ae_eq_of_finite_energy {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) (σ : ProbabilityMeasure H) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    ∀ᵐ z ∂(toComplexMeasure σ),
      logPotential (toComplexMeasure (balayageMeasure hH hcap hw)) z =
        Real.log ‖z - w‖ - greenFunc hH hcap w := by
  have hH' := isCompact_invImage hH hw
  have hcap' := logCap_invImage_pos hH hcap hw
  have hpush_fin : logEnergy (toComplexMeasure (pushInv hw σ)) ≠ ⊤ := by
    rw [logEnergy_pushInv hH hw σ]
    exact EReal.add_ne_top hσ (EReal.coe_ne_top _)
  have hae' := frostman_ae_le_of_finite_energy hH' hcap' (pushInv hw σ) hpush_fin
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hae_inv : ∀ᵐ z ∂(toComplexMeasure σ),
      logPotential (toComplexMeasure (equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _)))
        (invMap w z) ≤ Real.log (logCap (invMap w '' H)) := by
    have h1 : ∀ᵐ ζ ∂((toComplexMeasure σ).map (invMap w)),
        logPotential (toComplexMeasure (equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _))) ζ ≤
          Real.log (logCap (invMap w '' H)) := by
      rw [← toComplexMeasure_pushInv hw σ]; exact hae'.mono fun _ h => h.2
    exact ae_of_ae_map hmeas_inv.aemeasurable h1
  have hmem : ∀ᵐ z ∂(toComplexMeasure σ), z ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed σ
  have hc := balayage_const_eq_neg_greenFunc hH hcap hw
  filter_upwards [hmem, hae_inv] with z hz hle
  have hzw : z ≠ w := fun h => hw (h ▸ hz)
  have hge := (balayage_potential_ge hH hcap hw hzw).2.2
  have heq := (logPotential_balayage_eq_inv hH hcap hw hzw).2.2
  linarith


theorem balayage_potential_ae_eq_volume {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    ∀ᵐ z ∂(volume.restrict H),
      logPotential (toComplexMeasure (balayageMeasure hH hcap hw)) z =
        Real.log ‖z - w‖ - greenFunc hH hcap w := by
  by_cases hvol : volume H = 0
  · rw [ae_iff, Measure.restrict_apply']
    · exact measure_mono_null Set.inter_subset_right hvol
    · exact hH.measurableSet
  · have hpos : 0 < volume H := pos_iff_ne_zero.mpr hvol
    have hlt : volume H < ⊤ := hH.measure_lt_top
    let νC : Measure ℂ := (volume H)⁻¹ • volume.restrict H
    have hνC_fin : logEnergy νC ≠ ⊤ := volume_restrict_has_finite_energy hH.measurableSet hH.isBounded hpos
    have hinj : MeasurableEmbedding ((↑) : H → ℂ) :=
      hH.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
    let σ : ProbabilityMeasure H :=
      ⟨νC.comap ((↑) : H → ℂ), by
        constructor
        rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinj.measurableSet_image.mpr hs)
          _ MeasurableSet.univ]
        simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, νC,
          Measure.smul_apply, smul_eq_mul]
        rw [Measure.restrict_apply hH.measurableSet, Set.inter_self,
          ENNReal.inv_mul_cancel hvol hlt.ne]⟩
    have hσC : toComplexMeasure σ = νC := by
      refine Measure.ext fun s hs => ?_
      change Measure.map ((↑) : H → ℂ) (νC.comap ((↑) : H → ℂ)) s = νC s
      rw [Measure.map_apply continuous_subtype_val.measurable hs,
        Measure.comap_apply _ Subtype.val_injective (fun t ht => hinj.measurableSet_image.mpr ht)
          _ (continuous_subtype_val.measurable hs)]
      have himg : ((↑) : H → ℂ) '' (((↑) : H → ℂ) ⁻¹' s) = s ∩ H := by ext z; simp [and_comm]
      rw [himg]
      dsimp only [νC]
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.restrict_apply (hs.inter hH.measurableSet), Set.inter_assoc, Set.inter_self,
        Measure.restrict_apply hs]
    have hae := balayage_potential_ae_eq_of_finite_energy hH hcap hw σ (hσC.symm ▸ hνC_fin)
    rw [hσC, ae_iff] at hae
    rw [ae_iff]
    dsimp [νC] at hae
    exact (mul_eq_zero.mp hae).resolve_left (ENNReal.inv_ne_zero.mpr hlt.ne)



lemma mutualLogEnergy_balayage_toReal {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) (σ : ProbabilityMeasure H) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure (balayageMeasure hH hcap hw))).toReal =
      -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) := by
  let ν := balayageMeasure hH hcap hw
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsupp_σ : toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed σ)
  have hsupp_ν : toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hν_fin := logEnergy_balayageMeasure_ne_top hH hcap hw
  have hmut_fin := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ) (toComplexMeasure ν)
    hsupp_σ hsupp_ν hσ hν_fin).1
  have hp := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σ) (toComplexMeasure ν)
    hsupp_σ hsupp_ν hmut_fin
  rw [hp.2.2, integral_prod _ hp.1]
  have hae := balayage_potential_ae_eq_of_finite_energy hH hcap hw σ hσ
  have hint_w : Integrable (fun z : ℂ => Real.log ‖z - w‖) (toComplexMeasure σ) :=
    integrable_log_norm_sub_of_compl hH hw σ
  have heq : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure σ) =
      logPotential (toComplexMeasure σ) w - greenFunc hH hcap w := by
    rw [integral_congr_ae hae, integral_sub hint_w (integrable_const _),
      integral_const, probReal_univ, one_smul]
    congr 1
    unfold logPotential
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [norm_sub_rev]
  have : (∫ z : ℂ, ∫ t : ℂ, Real.log ‖z - t‖ ∂(toComplexMeasure ν) ∂(toComplexMeasure σ)) =
      ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure σ) := rfl
  rw [this, heq]




noncomputable def balayageIntegral {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    (f : C(H, ℝ)) (w : ℂ) : ℝ :=
  if hw : w ∈ Hᶜ then ∫ x : H, f x ∂(balayageMeasure hH hcap hw) else 0


private lemma tendsto_of_unique_clusterPt {α β : Type*} [TopologicalSpace β] [CompactSpace β]
    {l : Filter α} {f : α → β} {x₀ : β}
    (huniq : ∀ y : β, ClusterPt y (Filter.map f l) → y = x₀) :
    Tendsto f l (𝓝 x₀) := by
  have hnhds : Tendsto f l (𝓝 x₀) ↔
      ∀ U : Set β, IsOpen U → x₀ ∈ U → f ⁻¹' U ∈ l := by
    rw [Filter.tendsto_def]
    constructor
    · intro h U hU_open hx₀U
      exact h U (hU_open.mem_nhds hx₀U)
    · intro h U hU
      rcases (nhds_basis_opens x₀).mem_iff.mp hU with ⟨V, ⟨hx₀V, hV_open⟩, hVU⟩
      exact Filter.mem_of_superset (h V hV_open hx₀V) (fun y hy => hVU hy)
  by_contra hnot
  rw [hnhds] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hU_open, hx₀U, hnot_ev⟩
  have hne : (Filter.map f l ⊓ Filter.principal Uᶜ).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    by_contra hnot_inter
    apply hnot_ev
    have hsub : s ⊆ U := fun y hy => by
      by_contra hnotU; exact hnot_inter ⟨y, hy, hnotU⟩
    exact Filter.mem_of_superset (Filter.mem_map.mp hs) (fun a ha => hsub ha)
  have hcomp : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  obtain ⟨y, hyUc, hcl⟩ := hcomp.exists_clusterPt (f := Filter.map f l ⊓ Filter.principal Uᶜ)
    inf_le_right
  have hcl' : ClusterPt y (Filter.map f l) := hcl.mono inf_le_left
  have hy_eq : y = x₀ := huniq y hcl'
  exact hyUc (hy_eq ▸ hx₀U)

private lemma iSup_ofReal_natCast_eq_top : (⨆ n : ℕ, ENNReal.ofReal (n : ℝ)) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
  refine le_trans ?_ (le_iSup (fun n : ℕ => ENNReal.ofReal (n : ℝ)) N)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hN


private lemma logEnergy_le_liminf {H : Set ℂ} (hH : IsCompact H)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ProbabilityMeasure H} {ρ : ProbabilityMeasure H}
    (hlim : Tendsto u l (𝓝 ρ)) {c : EReal}
    (hle : ∀ᶠ i in l, logEnergy (toComplexMeasure (u i)) ≤ c) :
    logEnergy (toComplexMeasure ρ) ≤ c := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hsupp : ∀ ν : ProbabilityMeasure H, toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 := fun ν =>
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hrep : ∀ ν : ProbabilityMeasure H,
      logEnergy (toComplexMeasure ν) =
        ((∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure ν).prod (toComplexMeasure ν)) : ℝ≥0∞) : EReal) -
          (Real.log D : EReal) := fun ν => by
    have := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure ν) (toComplexMeasure ν)
      (hsupp ν) (hsupp ν)
    rwa [mutualLogEnergy_self] at this
  have hsup := lintegral_logKernelENN_eq_iSup_trunc hH hHR ρ
  have hint_eq : ∀ (n : ℕ) (ν : ProbabilityMeasure H),
      ∫ p : ℂ × ℂ, logKernelTrunc D (n : ℝ) p.1 p.2 ∂((toComplexMeasure ν).prod (toComplexMeasure ν)) =
        ∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂(ν.toMeasure.prod ν.toMeasure) := fun n ν => by
    rw [toComplexMeasure_prod_eq_map]
    exact integral_map (continuous_subtype_val.prodMap continuous_subtype_val).aemeasurable
      (continuous_logKernelTrunc D (n : ℝ) hD_pos).aestronglyMeasurable
  have hnn_trunc : ∀ (n : ℕ) (ν : ProbabilityMeasure H),
      0 ≤ ∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂(ν.toMeasure.prod ν.toMeasure) := fun n ν => by
    rw [← hint_eq n ν]
    refine integral_nonneg_of_ae ?_
    have hbd := ae_norm_sub_le_of_support_closedBall (toComplexMeasure ν) (toComplexMeasure ν)
      (hsupp ν) (hsupp ν)
    filter_upwards [hbd] with p hp
    dsimp only [Pi.zero_apply]
    unfold logKernelTrunc
    split_ifs with heq
    · exact Nat.cast_nonneg n
    · refine le_min ?_ (Nat.cast_nonneg n)
      have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hleD : ‖p.1 - p.2‖ ≤ D := hp.trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
      linarith [Real.log_le_log hpos hleD]
  have h_le_c : ∀ n : ℕ,
      ((ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
        ∂(ρ.toMeasure.prod ρ.toMeasure)) : ℝ≥0∞) : EReal) - (Real.log D : EReal) ≤ c := by
    intro n
    let g : C(H × H, ℝ) :=
      ⟨fun p => logKernelTrunc D (n : ℝ) p.1.1 p.2.1,
        (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
    have hcont : Continuous (fun ν : ProbabilityMeasure H =>
        ∫ p : H × H, g p ∂(ν.toMeasure.prod ν.toMeasure)) :=
      continuous_integral_prod_of_continuous hH g
    have htend : Tendsto (fun i =>
        ∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂((u i).toMeasure.prod (u i).toMeasure))
        l (𝓝 (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂(ρ.toMeasure.prod ρ.toMeasure))) :=
      (hcont.continuousAt.tendsto).comp hlim
    have hfn_le : ∀ᶠ i in l,
        (((∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure)) - Real.log D : ℝ) : EReal) ≤ c := by
      filter_upwards [hle] with i hi
      refine le_trans ?_ hi
      rw [hrep (u i)]
      have htr_le : ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure)) ≤
          ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure (u i)).prod (toComplexMeasure (u i))) := by
        rw [lintegral_logKernelENN_eq_iSup_trunc hH hHR (u i)]
        exact le_iSup (fun m : ℕ => ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (m : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure))) n
      have h1 : ((ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure)) : ℝ≥0∞) : EReal) =
          ((∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
            ∂((u i).toMeasure.prod (u i).toMeasure) : ℝ) : EReal) :=
        ereal_coe_ennreal_ofReal_eq (hnn_trunc n (u i))
      rw [EReal.coe_sub, ← h1]
      exact ereal_coe_ennreal_sub_le_sub_right htr_le
    have hgoal_eq : ((ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
        ∂(ρ.toMeasure.prod ρ.toMeasure)) : ℝ≥0∞) : EReal) - (Real.log D : EReal) =
        (((∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂(ρ.toMeasure.prod ρ.toMeasure)) - Real.log D : ℝ) : EReal) := by
      rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc n ρ), EReal.coe_sub]
    rw [hgoal_eq]
    cases c using EReal.rec with
    | bot =>
        rcases hfn_le.exists with ⟨i, hi⟩
        exact absurd hi (not_le.mpr (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe r =>
        rw [EReal.coe_le_coe_iff]
        have hfn_r : ∀ᶠ i in l,
            (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
              ∂((u i).toMeasure.prod (u i).toMeasure)) - Real.log D ≤ r :=
          hfn_le.mono fun _ hi => EReal.coe_le_coe_iff.mp hi
        exact le_of_tendsto (htend.sub tendsto_const_nhds) hfn_r

  rw [hrep ρ, hsup]
  cases c using EReal.rec with
  | bot =>
      have := h_le_c 0
      rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc 0 ρ), ← EReal.coe_sub] at this
      exact absurd this (not_le.mpr (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe r =>
      have hsup_le : (⨆ n : ℕ, ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂(ρ.toMeasure.prod ρ.toMeasure))) ≤ ENNReal.ofReal (r + Real.log D) := by
        refine iSup_le fun n => ?_
        have hn := h_le_c n
        rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc n ρ), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hn
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hle_ereal := ereal_coe_ennreal_sub_le_sub_right (c := Real.log D) hsup_le
      refine hle_ereal.trans ?_
      have hsign : 0 ≤ r + Real.log D := by
        have h0 := h_le_c 0
        rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc 0 ρ), ← EReal.coe_sub, EReal.coe_le_coe_iff] at h0
        linarith [hnn_trunc 0 ρ]
      rw [ereal_coe_ennreal_ofReal_eq hsign, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith


theorem continuousOn_balayageIntegral {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    (f : C(H, ℝ)) :
    ContinuousOn (balayageIntegral hH hcap f) Hᶜ := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  intro w₀ hw₀
  have hopen : IsOpen Hᶜ := hH.isClosed.isOpen_compl

  suffices hcont_at : ContinuousAt (balayageIntegral hH hcap f) w₀ from hcont_at.continuousWithinAt
  have hmem_nhds : Hᶜ ∈ 𝓝 w₀ := hopen.mem_nhds hw₀

  let ν₀ := balayageMeasure hH hcap hw₀
  let ν_map : ℂ → ProbabilityMeasure H := fun w =>
    if hw : w ∈ Hᶜ then balayageMeasure hH hcap hw else ν₀

  have hν_tend : Tendsto ν_map (𝓝 w₀) (𝓝 ν₀) := by
    refine tendsto_of_unique_clusterPt fun ρ hcl => ?_
    rw [ClusterPt] at hcl
    let l := 𝓝 ρ ⊓ Filter.map ν_map (𝓝 w₀)
    have : l.NeBot := hcl

    let lW : Filter ℂ := 𝓝 w₀ ⊓ Filter.comap ν_map (𝓝 ρ)
    have : lW.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      rcases Filter.inf_eq_bot_iff.mp hbot with ⟨U, hU, V, hV, hdisj⟩
      rcases Filter.mem_comap.mp hV with ⟨W, hW, hsub⟩
      have h1 : W ∩ ν_map '' U ∈ l := Filter.inter_mem (Filter.mem_inf_of_left hW)
        (Filter.mem_inf_of_right (Filter.image_mem_map hU))
      rcases hcl.nonempty_of_mem h1 with ⟨y, hyW, ⟨w, hwU, rfl⟩⟩
      have : w ∈ U ∩ V := ⟨hwU, hsub hyW⟩
      rw [hdisj] at this
      exact this
    have hW_tend : Tendsto (id : ℂ → ℂ) lW (𝓝 w₀) := tendsto_id.mono_left inf_le_left
    have hν_lW : Tendsto ν_map lW (𝓝 ρ) :=
      Filter.tendsto_comap.mono_left inf_le_right

    have hlog_unif : ∀ ε > 0, ∀ᶠ w in lW, ∀ x : H,
        |Real.log ‖(x : ℂ) - w‖ - Real.log ‖(x : ℂ) - w₀‖| < ε := by
      intro ε hε
      rcases Metric.isOpen_iff.mp hopen w₀ hw₀ with ⟨r, hr, hball⟩
      have hdist_H : ∀ x : H, r ≤ ‖(x : ℂ) - w₀‖ := fun x => by
        by_contra hlt; push Not at hlt
        exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) x.2

      set δ := min (r / 2) ((r / 2) * (1 - Real.exp (-ε)))
      have hδ_pos : 0 < δ := lt_min (by positivity)
        (mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
      have hmem_lW : ball w₀ δ ∈ lW :=
        Filter.mem_inf_of_left (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
      filter_upwards [hmem_lW] with w hw x
      have hww₀ : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hx0 : r ≤ ‖(x : ℂ) - w₀‖ := hdist_H x
      have hxw_pos : 0 < ‖(x : ℂ) - w‖ := by
        have h1 : ‖(x : ℂ) - w₀‖ ≤ ‖(x : ℂ) - w‖ + ‖w - w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [lt_of_lt_of_le hww₀ (min_le_left _ _)]
      have hratio_lo : Real.exp (-ε) < ‖(x : ℂ) - w‖ / ‖(x : ℂ) - w₀‖ := by
        rw [lt_div_iff₀ (by linarith)]
        have h1 : ‖(x : ℂ) - w₀‖ - ‖w - w₀‖ ≤ ‖(x : ℂ) - w‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) w w₀; linarith
        have h2 : ‖w - w₀‖ < ‖(x : ℂ) - w₀‖ * (1 - Real.exp (-ε)) := by
          have hlt := lt_of_lt_of_le hww₀ (min_le_right _ _)
          have hnn : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          nlinarith
        linarith
      have hratio_hi : ‖(x : ℂ) - w‖ / ‖(x : ℂ) - w₀‖ < Real.exp ε := by
        rw [div_lt_iff₀ (by linarith)]
        have h1 : ‖(x : ℂ) - w‖ ≤ ‖(x : ℂ) - w₀‖ + ‖w - w₀‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) w₀ w
          rwa [norm_sub_rev w₀ w] at this
        have hexp_ge : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
          have hpos := Real.exp_pos ε
          rw [Real.exp_neg]
          have : (Real.exp ε - 1) - (1 - (Real.exp ε)⁻¹) = (Real.exp ε - 1) ^ 2 / Real.exp ε := by
            field_simp [hpos.ne']
          linarith [div_nonneg (sq_nonneg (Real.exp ε - 1)) hpos.le]
        have h2 : ‖w - w₀‖ < ‖(x : ℂ) - w₀‖ * (1 - Real.exp (-ε)) := by
          have hlt := lt_of_lt_of_le hww₀ (min_le_right _ _)
          have hnn : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          nlinarith
        nlinarith
      rw [← Real.log_div hxw_pos.ne' (by linarith), abs_lt]
      constructor
      · have := Real.log_lt_log (Real.exp_pos _) hratio_lo; rwa [Real.log_exp] at this
      · have := Real.log_lt_log (div_pos hxw_pos (by linarith)) hratio_hi; rwa [Real.log_exp] at this
    have hcont_log_H : ∀ w' : ℂ, w' ∈ Hᶜ → Continuous (fun x : H => Real.log ‖(x : ℂ) - w'‖) :=
      fun w' hw' => continuous_iff_continuousAt.mpr fun x => by
        have hne : ‖(x : ℂ) - w'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hw' (h ▸ x.2))
        have hnorm : ContinuousAt (fun y : H => ‖(y : ℂ) - w'‖) x :=
          (continuous_subtype_val.continuousAt.sub continuousAt_const).norm
        exact ContinuousAt.comp (g := Real.log) (f := fun y : H => ‖(y : ℂ) - w'‖)
          (Real.continuousAt_log hne) hnorm
    let g₀ : BoundedContinuousFunction H ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x : H => Real.log ‖(x : ℂ) - w₀‖, hcont_log_H w₀ hw₀⟩
    have hint_toC : ∀ (w : ℂ) (σ : ProbabilityMeasure H), w ∈ Hᶜ →
        ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure σ) =
          ∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂σ := fun w σ _ => by
      unfold toComplexMeasure
      exact integral_map continuous_subtype_val.aemeasurable
        (Real.measurable_log.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable
    have hlog_tend_ν : Tendsto (fun w => ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure (ν_map w)))
        lW (𝓝 (∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ρ))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hweak := Metric.tendsto_nhds.mp
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lW) g₀) (ε / 2) (by positivity)
      have hunif := hlog_unif (ε / 2) (by positivity)
      have hHc : ∀ᶠ w in lW, w ∈ Hᶜ := Filter.mem_inf_of_left hmem_nhds
      filter_upwards [hweak, hunif, hHc] with w hwk hun hw_c
      rw [hint_toC w (ν_map w) hw_c, hint_toC w₀ ρ hw₀]
      have hint_w : Integrable (fun x : H => Real.log ‖(x : ℂ) - w‖) (ν_map w) :=
        (hcont_log_H w hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_0 : Integrable (fun x : H => Real.log ‖(x : ℂ) - w₀‖) (ν_map w) :=
        g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hdiff1 : |(∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂(ν_map w)) -
          (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w))| ≤ ε / 2 := by
        rw [← integral_sub hint_w hint_0, ← Real.norm_eq_abs]
        calc ‖∫ x : H, (Real.log ‖(x : ℂ) - w‖ - Real.log ‖(x : ℂ) - w₀‖) ∂(ν_map w)‖
            ≤ ∫ _x : H, (ε / 2) ∂(ν_map w) :=
              norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs]; exact (hun x).le)
          _ = ε / 2 := by simp
      have hdiff2 : |(∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w)) -
          (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂ρ)| < ε / 2 := by
        simpa [Real.dist_eq, g₀] using hwk
      rw [Real.dist_eq]
      calc |(∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂(ν_map w)) -
            (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂ρ)|
          ≤ |(∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂(ν_map w)) -
              (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w))| +
            |(∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w)) -
              (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂ρ)| := abs_sub_le _ _ _
        _ < ε := by linarith
    have hlog_tend_ν₀ : Tendsto (fun w => ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure ν₀))
        lW (𝓝 (∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ν₀))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hunif := hlog_unif (ε / 2) (by positivity)
      have hHc : ∀ᶠ w in lW, w ∈ Hᶜ := Filter.mem_inf_of_left hmem_nhds
      filter_upwards [hunif, hHc] with w hun hw_c
      rw [hint_toC w ν₀ hw_c, hint_toC w₀ ν₀ hw₀, Real.dist_eq]
      have hint_w : Integrable (fun x : H => Real.log ‖(x : ℂ) - w‖) ν₀ :=
        (hcont_log_H w hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_0 : Integrable (fun x : H => Real.log ‖(x : ℂ) - w₀‖) ν₀ :=
        g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hint_w hint_0, ← Real.norm_eq_abs]
      calc ‖∫ x : H, (Real.log ‖(x : ℂ) - w‖ - Real.log ‖(x : ℂ) - w₀‖) ∂ν₀‖
          ≤ ∫ _x : H, (ε / 2) ∂ν₀ :=
            norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs]; exact (hun x).le)
        _ = ε / 2 := by simp
        _ < ε := by linarith

    have hIν₀_nt : logEnergy (toComplexMeasure ν₀) ≠ ⊤ := logEnergy_balayageMeasure_ne_top hH hcap hw₀
    rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
    have hIν₀_nb : logEnergy (toComplexMeasure ν₀) ≠ ⊥ :=
      logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
        (toComplexMeasure_compl_eq_zero hH.isClosed ν₀))
    set E₀ : ℝ := (logEnergy (toComplexMeasure ν₀)).toReal
    have hE₀_eq : logEnergy (toComplexMeasure ν₀) = (E₀ : EReal) := (EReal.coe_toReal hIν₀_nt hIν₀_nb).symm
    set L_ρ : ℝ := ∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ρ)
    set L_0 : ℝ := ∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ν₀)
    have hIρ_le : ∀ ε > 0, logEnergy (toComplexMeasure ρ) ≤ ((E₀ + 2 * (L_0 - L_ρ) + ε : ℝ) : EReal) := by
      intro ε hε
      refine logEnergy_le_liminf hH hν_lW ?_
      have h1 := Metric.tendsto_nhds.mp hlog_tend_ν (ε / 4) (by positivity)
      have h2 := Metric.tendsto_nhds.mp hlog_tend_ν₀ (ε / 4) (by positivity)
      have hHc : ∀ᶠ w in lW, w ∈ Hᶜ := Filter.mem_inf_of_left hmem_nhds
      filter_upwards [h1, h2, hHc] with w hw1 hw2 hw_c
      have hmin_w := balayageMeasure_isMin hH hcap hw_c ν₀
      have hν_eq : ν_map w = balayageMeasure hH hcap hw_c := by simp only [ν_map, hw_c, ↓reduceDIte]
      rw [← hν_eq] at hmin_w
      unfold balayageEnergy at hmin_w
      rw [hE₀_eq, ← EReal.coe_add] at hmin_w
      have hnt_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊤ := by
        rw [hν_eq]; exact logEnergy_balayageMeasure_ne_top hH hcap hw_c
      have hnb_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed (ν_map w)))
      rw [← EReal.coe_toReal hnt_w hnb_w, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_w
      rw [← EReal.coe_toReal hnt_w hnb_w, EReal.coe_le_coe_iff]
      rw [Real.dist_eq, abs_lt] at hw1 hw2
      linarith
    have hIρ_le0 : logEnergy (toComplexMeasure ρ) ≤ ((E₀ + 2 * (L_0 - L_ρ) : ℝ) : EReal) := by
      have hIρ_nt : logEnergy (toComplexMeasure ρ) ≠ ⊤ := by
        intro htop
        have := hIρ_le 1 zero_lt_one
        rw [htop] at this
        exact EReal.coe_ne_top _ (top_unique this)
      have hIρ_nb : logEnergy (toComplexMeasure ρ) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed ρ))
      rw [← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hIρ_le ε hε
      rwa [← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff] at this
    have hmin_ρ : balayageEnergy w₀ ρ ≤ balayageEnergy w₀ ν₀ := by
      unfold balayageEnergy
      rw [hE₀_eq, ← EReal.coe_add]
      have hadd := add_le_add hIρ_le0 (le_refl ((2 * L_ρ : ℝ) : EReal))
      rw [← EReal.coe_add] at hadd
      have heq : E₀ + 2 * (L_0 - L_ρ) + 2 * L_ρ = E₀ + 2 * L_0 := by ring
      rwa [heq] at hadd
    exact eq_balayageMeasure_of_isMin hH hcap hw₀ hmin_ρ

  let bf : BoundedContinuousFunction H ℝ := BoundedContinuousFunction.mkOfCompact f
  have hf_tend : Tendsto (fun w => ∫ x : H, bf x ∂(ν_map w)) (𝓝 w₀) (𝓝 (∫ x : H, bf x ∂ν₀)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tend) bf
  rw [ContinuousAt, show balayageIntegral hH hcap f w₀ = ∫ x : H, bf x ∂ν₀ by
    simp only [balayageIntegral, hw₀, ↓reduceDIte, ν₀, bf, BoundedContinuousFunction.mkOfCompact_apply]]
  refine hf_tend.congr' ?_
  filter_upwards [hmem_nhds] with w hw
  simp only [balayageIntegral, ν_map, hw, ↓reduceDIte, bf, BoundedContinuousFunction.mkOfCompact_apply]


theorem tendsto_balayageIntegral_atInfinity {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    (f : C(H, ℝ)) :
    ∀ ε > 0, ∃ M : ℝ, ∀ w : ℂ, M < ‖w‖ →
      |balayageIntegral hH hcap f w -
        ∫ x : H, f x ∂(equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1)| < ε := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let hHne := ((logCap_pos_iff hH).mp hcap).1
  let μ := equilibMeasure hH hHne
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set R₀ := max R 0 + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [le_max_right R (0 : ℝ)]
  have hcompl_gt : ∀ w : ℂ, R₀ < ‖w‖ → w ∈ Hᶜ := fun w hw hwH => by
    have : ‖w‖ ≤ R := by simpa using hHR hwH
    dsimp [R₀] at hw; linarith [le_max_left R (0 : ℝ)]
  let ν_map : ℂ → ProbabilityMeasure H := fun w =>
    if hw : w ∈ Hᶜ then balayageMeasure hH hcap hw else μ

  let lInf : Filter ℂ := Filter.comap (fun w : ℂ => ‖w‖) atTop
  have : lInf.NeBot := Filter.comap_neBot fun t ht => by
    rcases Filter.mem_atTop_sets.mp ht with ⟨M, hM⟩
    refine ⟨((max M 0 : ℝ) : ℂ), hM _ ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right M 0)]
    exact le_max_left M 0

  have hν_tend : Tendsto ν_map lInf (𝓝 μ) := by
    refine tendsto_of_unique_clusterPt fun ρ hcl => ?_
    let lW : Filter ℂ := lInf ⊓ Filter.comap ν_map (𝓝 ρ)
    have : lW.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      rcases Filter.inf_eq_bot_iff.mp hbot with ⟨U, hU, V, hV, hdisj⟩
      rcases Filter.mem_comap.mp hV with ⟨W, hW, hsub⟩
      have h1 : W ∩ ν_map '' U ∈ 𝓝 ρ ⊓ Filter.map ν_map lInf :=
        Filter.inter_mem (Filter.mem_inf_of_left hW) (Filter.mem_inf_of_right (Filter.image_mem_map hU))
      rcases hcl.nonempty_of_mem h1 with ⟨y, hyW, ⟨w, hwU, rfl⟩⟩
      have : w ∈ U ∩ V := ⟨hwU, hsub hyW⟩
      rw [hdisj] at this; exact this
    have hν_lW : Tendsto ν_map lW (𝓝 ρ) := Filter.tendsto_comap.mono_left inf_le_right

    have hlog_unif : ∀ δ > 0, ∀ᶠ w in lW, w ∈ Hᶜ ∧ ∀ z ∈ H, |Real.log ‖z - w‖ - Real.log ‖w‖| < δ := by
      intro δ hδ
      set M_δ := max R₀ ((max R 0 + 1) / (1 - Real.exp (-δ))) + 1
      have hmem : {w : ℂ | M_δ < ‖w‖} ∈ lW := Filter.mem_inf_of_left (Filter.mem_comap.mpr
        ⟨Set.Ioi M_δ, Filter.Ioi_mem_atTop M_δ, fun w hw => hw⟩)
      filter_upwards [hmem] with w hw
      have hwR₀ : R₀ < ‖w‖ := lt_of_le_of_lt (by dsimp [M_δ]; linarith [le_max_left R₀ ((max R 0 + 1) / (1 - Real.exp (-δ)))]) hw
      refine ⟨hcompl_gt w hwR₀, fun z hz => ?_⟩
      have hzR : ‖z‖ ≤ max R 0 := (by simpa using hHR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
      have hw_pos : 0 < ‖w‖ := lt_trans hR₀_pos hwR₀
      have hzw_pos : 0 < ‖z - w‖ := by
        have h1 : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
          have := norm_sub_norm_le w z; rw [norm_sub_rev] at this; exact this
        dsimp [R₀] at hwR₀; linarith
      have h1me_pos : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hfrac : ‖z‖ / ‖w‖ < 1 - Real.exp (-δ) := by
        rw [div_lt_iff₀ hw_pos]
        have hM2 : (max R 0 + 1) / (1 - Real.exp (-δ)) < ‖w‖ :=
          lt_of_le_of_lt (by dsimp [M_δ]; linarith [le_max_right R₀ ((max R 0 + 1) / (1 - Real.exp (-δ)))]) hw
        have hmul := (div_lt_iff₀ h1me_pos).mp hM2
        linarith
      have hlo : Real.exp (-δ) < ‖z - w‖ / ‖w‖ := by
        rw [lt_div_iff₀ hw_pos]
        have h1 : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
          have := norm_sub_norm_le w z; rw [norm_sub_rev] at this; exact this
        have h2 : ‖z‖ < (1 - Real.exp (-δ)) * ‖w‖ := (div_lt_iff₀ hw_pos).mp hfrac
        nlinarith
      have hhi : ‖z - w‖ / ‖w‖ < Real.exp δ := by
        rw [div_lt_iff₀ hw_pos]
        have h1 : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
        have h2 : ‖z‖ < (1 - Real.exp (-δ)) * ‖w‖ := (div_lt_iff₀ hw_pos).mp hfrac
        have hexp_ge : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
          have hpos := Real.exp_pos δ
          rw [Real.exp_neg]
          have : (Real.exp δ - 1) - (1 - (Real.exp δ)⁻¹) = (Real.exp δ - 1) ^ 2 / Real.exp δ := by
            field_simp [hpos.ne']
          linarith [div_nonneg (sq_nonneg (Real.exp δ - 1)) hpos.le]
        nlinarith
      rw [← Real.log_div hzw_pos.ne' hw_pos.ne', abs_lt]
      constructor
      · have := Real.log_lt_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at this
      · have := Real.log_lt_log (div_pos hzw_pos hw_pos) hhi; rwa [Real.log_exp] at this

    have hV_nt := ((logCap_pos_iff hH).mp hcap).2
    have hV_nb : robinConst H ≠ ⊥ := robinConst_ne_bot hH.isBounded hH.isClosed
    set V := (robinConst H).toReal
    have hV_eq : robinConst H = (V : EReal) := (EReal.coe_toReal hV_nt hV_nb).symm
    have hIμ_eq : logEnergy (toComplexMeasure μ) = (V : EReal) := by
      rw [logEnergy_equilibMeasure hH hHne, hV_eq]
    have hIρ_le : ∀ δ > 0, logEnergy (toComplexMeasure ρ) ≤ ((V + 4 * δ : ℝ) : EReal) := by
      intro δ hδ
      refine logEnergy_le_liminf hH hν_lW ?_
      filter_upwards [hlog_unif δ hδ] with w ⟨hw_c, hbd⟩
      have hmin_w := balayageMeasure_isMin hH hcap hw_c μ
      have hν_eq : ν_map w = balayageMeasure hH hcap hw_c := by simp only [ν_map, hw_c, ↓reduceDIte]
      rw [← hν_eq] at hmin_w
      unfold balayageEnergy at hmin_w
      have hnt_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊤ := by
        rw [hν_eq]; exact logEnergy_balayageMeasure_ne_top hH hcap hw_c
      have hnb_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed (ν_map w)))
      rw [hIμ_eq, ← EReal.coe_toReal hnt_w hnb_w, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_w
      rw [← EReal.coe_toReal hnt_w hnb_w, EReal.coe_le_coe_iff]
      have hint_diff : ∀ σ : ProbabilityMeasure H,
          |(∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure σ)) - Real.log ‖w‖| ≤ δ := fun σ => by
        have hint_w := integrable_log_norm_sub_of_compl hH hw_c σ
        have hmem : ∀ᵐ z ∂(toComplexMeasure σ), z ∈ H := by
          rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed σ
        have hrew : (∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure σ)) - Real.log ‖w‖ =
            ∫ z : ℂ, (Real.log ‖z - w‖ - Real.log ‖w‖) ∂(toComplexMeasure σ) := by
          rw [integral_sub hint_w (integrable_const _), integral_const, probReal_univ, one_smul]
        rw [hrew, ← Real.norm_eq_abs]
        calc ‖∫ z : ℂ, (Real.log ‖z - w‖ - Real.log ‖w‖) ∂(toComplexMeasure σ)‖
            ≤ ∫ _z : ℂ, δ ∂(toComplexMeasure σ) :=
              norm_integral_le_of_norm_le (integrable_const _) (hmem.mono fun z hz => by
                rw [Real.norm_eq_abs]; exact (hbd z hz).le)
          _ = δ := by simp
      have d1 := abs_le.mp (hint_diff (ν_map w))
      have d2 := abs_le.mp (hint_diff μ)
      linarith
    have hIρ_leV : logEnergy (toComplexMeasure ρ) ≤ robinConst H := by
      have hIρ_nt : logEnergy (toComplexMeasure ρ) ≠ ⊤ := by
        intro htop
        have := hIρ_le 1 zero_lt_one
        rw [htop] at this; exact EReal.coe_ne_top _ (top_unique this)
      have hIρ_nb : logEnergy (toComplexMeasure ρ) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed ρ))
      rw [hV_eq, ← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hIρ_le (ε / 4) (by positivity)
      rw [← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff] at this
      linarith
    exact eq_of_isMin_logEnergy hH hV_nt (le_antisymm hIρ_leV (iInf_le _ ρ))
      (logEnergy_equilibMeasure hH hHne)

  intro ε hε
  let bf : BoundedContinuousFunction H ℝ := BoundedContinuousFunction.mkOfCompact f
  have hf_tend := Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tend) bf) ε hε
  rcases Filter.mem_comap.mp hf_tend with ⟨S, hS, hsub⟩
  rcases Filter.mem_atTop_sets.mp hS with ⟨M, hM⟩
  refine ⟨max M R₀, fun w hw => ?_⟩
  have hw_c : w ∈ Hᶜ := hcompl_gt w (lt_of_le_of_lt (le_max_right M R₀) hw)
  have hw_S : ‖w‖ ∈ S := hM ‖w‖ (le_of_lt (lt_of_le_of_lt (le_max_left M R₀) hw))
  have hdist : dist (∫ x : H, bf x ∂(ν_map w)) (∫ x : H, bf x ∂μ) < ε := hsub hw_S
  simpa only [balayageIntegral, ν_map, hw_c, ↓reduceDIte, bf,
    BoundedContinuousFunction.mkOfCompact_apply, Real.dist_eq] using hdist





theorem circleAverage_balayageIntegral {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hcb : closedBall w₀ ρ ⊆ Hᶜ) (f : C(H, ℝ)) :
    circleAverage (balayageIntegral hH hcap f) w₀ ρ = balayageIntegral hH hcap f w₀ := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hw₀ : w₀ ∈ Hᶜ := hcb (mem_closedBall_self hρ.le)

  let Λ : C_c(H, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => circleAverage (balayageIntegral hH hcap g.toContinuousMap) w₀ ρ
      map_add' := fun g₁ g₂ => by
        have hci : ∀ g : C(H, ℝ), CircleIntegrable (balayageIntegral hH hcap g) w₀ ρ := fun g =>
          ((continuousOn_balayageIntegral hH hcap g).mono (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        rw [← circleAverage_fun_add (hci g₁.toContinuousMap) (hci g₂.toContinuousMap)]
        refine circleAverage_congr_sphere fun w hw => ?_
        rw [abs_of_pos hρ] at hw
        have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw)
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        have hi1 : Integrable (fun x : H => g₁ x) (balayageMeasure hH hcap hwc) :=
          g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun x : H => g₂ x) (balayageMeasure hH hcap hwc) :=
          g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact integral_add hi1 hi2
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hrew : circleAverage (balayageIntegral hH hcap (c • g).toContinuousMap) w₀ ρ =
            circleAverage (fun w => c * balayageIntegral hH hcap g.toContinuousMap w) w₀ ρ := by
          refine circleAverage_congr_sphere fun w hw => ?_
          rw [abs_of_pos hρ] at hw
          have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw)
          simp only [balayageIntegral, hwc, ↓reduceDIte]
          change ∫ x : H, c * g x ∂(balayageMeasure hH hcap hwc) =
            c * ∫ x : H, g x ∂(balayageMeasure hH hcap hwc)
          exact integral_const_mul c _
        rw [hrew, circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
          intervalIntegral.integral_const_mul]
        ring
      monotone' := fun g₁ g₂ hle => by
        have hci1 : CircleIntegrable (balayageIntegral hH hcap g₁.toContinuousMap) w₀ ρ :=
          ((continuousOn_balayageIntegral hH hcap g₁.toContinuousMap).mono
            (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        have hci2 : CircleIntegrable (balayageIntegral hH hcap g₂.toContinuousMap) w₀ ρ :=
          ((continuousOn_balayageIntegral hH hcap g₂.toContinuousMap).mono
            (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        dsimp only
        rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on (by positivity) hci1 hci2 fun θ _ => ?_) (by positivity)
        have hwc : circleMap w₀ ρ θ ∈ Hᶜ :=
          hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        have hi1 : Integrable (fun x : H => g₁ x) (balayageMeasure hH hcap hwc) :=
          g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun x : H => g₂ x) (balayageMeasure hH hcap hwc) :=
          g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact integral_mono hi1 hi2 (fun x => hle x) }
  let m_avg : Measure H := RealRMK.rieszMeasure Λ
  have hfin_m : IsFiniteMeasure m_avg := by
    constructor
    let oneC : C_c(H, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
    have hle := RealRMK.rieszMeasure_le_of_eq_one Λ (f := oneC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hm_int : ∀ g : C(H, ℝ), ∫ x : H, g x ∂m_avg = circleAverage (balayageIntegral hH hcap g) w₀ ρ := by
    intro g
    let gc : C_c(H, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
    exact RealRMK.integral_rieszMeasure Λ gc
  have hm_prob : IsProbabilityMeasure m_avg := by
    constructor
    have h1 := hm_int ⟨fun _ => 1, continuous_const⟩
    have hrhs : circleAverage (balayageIntegral hH hcap ⟨fun _ => 1, continuous_const⟩) w₀ ρ = 1 := by
      have heq : circleAverage (balayageIntegral hH hcap ⟨fun _ => 1, continuous_const⟩) w₀ ρ =
          circleAverage (fun _ => (1 : ℝ)) w₀ ρ := by
        refine circleAverage_congr_sphere fun w hw => ?_
        rw [abs_of_pos hρ] at hw
        have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw)
        simp [balayageIntegral, hwc]
      rw [heq, circleAverage_const]
    dsimp only [ContinuousMap.coe_mk] at h1
    rw [hrhs, integral_const, Measure.real, smul_eq_mul, mul_one] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1
  let ν_avg : ProbabilityMeasure H := ⟨m_avg, hm_prob⟩


  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hsupp : ∀ σ : ProbabilityMeasure H, toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 := fun σ =>
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed σ)

  have hgreen_cont : ContinuousOn (greenFunc hH hcap) Hᶜ := by
    unfold greenFunc
    exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
  obtain ⟨B_g, hBg⟩ := (isCompact_sphere w₀ ρ).exists_bound_of_continuousOn
    (hgreen_cont.mono (sphere_subset_closedBall.trans hcb))
  have hdist_pos : ∃ δ > 0, ∀ z ∈ H, ∀ w ∈ sphere w₀ ρ, δ ≤ ‖z - w‖ := by
    by_cases hHne : H.Nonempty
    · have hcont_d : ContinuousOn (fun p : ℂ × ℂ => ‖p.1 - p.2‖) (H ×ˢ sphere w₀ ρ) :=
        (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨⟨z₁, w₁⟩, ⟨hz₁, hw₁⟩, hmin⟩ :=
        (hH.prod (isCompact_sphere w₀ ρ)).exists_isMinOn
          (hHne.prod ⟨circleMap w₀ ρ 0, circleMap_mem_sphere w₀ hρ.le 0⟩) hcont_d
      have hpos : 0 < ‖z₁ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
        hcb (sphere_subset_closedBall hw₁) (h ▸ hz₁))
      exact ⟨‖z₁ - w₁‖, hpos, fun z hz w hw => hmin (Set.mk_mem_prod hz hw)⟩
    · exact ⟨1, zero_lt_one, fun z hz => absurd ⟨z, hz⟩ hHne⟩
  rcases hdist_pos with ⟨δ, hδ_pos, hδ⟩
  set M₀ := Real.log D - Real.log δ + |B_g| + 1
  have hkern_pt : ∀ z ∈ H,
      ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume := by
    intro z hz
    have hsup_eq : ∀ (σ : ProbabilityMeasure H),
        ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure σ) =
          ⨆ n : ℕ, ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure σ)) := by
      intro σ
      have hmem : ∀ᵐ t ∂(toComplexMeasure σ), t ∈ closedBall (0 : ℂ) R := by
        rw [ae_iff]; exact hsupp σ
      have htrunc_nn : ∀ (n : ℕ), ∀ᵐ t ∂(toComplexMeasure σ), 0 ≤ logKernelTrunc D (n : ℝ) z t := fun n => by
        filter_upwards [hmem] with t ht
        unfold logKernelTrunc
        split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          have hpos : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
          have hzR : ‖z‖ ≤ R := by simpa using hHR hz
          have htR : ‖t‖ ≤ R := by simpa using ht
          have hleD : ‖z - t‖ ≤ D := (norm_sub_le z t).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
          linarith [Real.log_le_log hpos hleD]
      have hpt_sup : ∀ᵐ t ∂(toComplexMeasure σ),
          logKernelENN D z t = ⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) := by
        filter_upwards [hmem] with t _
        unfold logKernelENN logKernelTrunc
        split_ifs with heq
        · exact iSup_ofReal_natCast_eq_top.symm
        · refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
          obtain ⟨N, hN⟩ := exists_nat_ge (Real.log D - Real.log ‖z - t‖)
          exact le_iSup_of_le N (by rw [min_eq_left hN])
      have hmono : Monotone (fun (n : ℕ) (t : ℂ) => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t)) := by
        intro m n hmn t
        refine ENNReal.ofReal_le_ofReal ?_
        unfold logKernelTrunc
        split_ifs
        · exact Nat.cast_le.mpr hmn
        · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
      have hmeas : ∀ n : ℕ, Measurable (fun t : ℂ => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t)) :=
        fun n => ENNReal.measurable_ofReal.comp
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).measurable
      rw [lintegral_congr_ae hpt_sup, lintegral_iSup hmeas hmono]
      congr 1; ext n
      have hint_n : Integrable (fun t : ℂ => logKernelTrunc D (n : ℝ) z t) (toComplexMeasure σ) := by
        have hcont_n : Continuous (fun t : ℂ => logKernelTrunc D (n : ℝ) z t) :=
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_n.continuousOn
        exact Integrable.mono' (integrable_const B) hcont_n.aestronglyMeasurable
          (hmem.mono fun t ht => hB t ht)
      exact (ofReal_integral_eq_lintegral_ofReal hint_n (htrunc_nn n)).symm

    rw [hsup_eq ν_avg]
    have hstep_n : ∀ n : ℕ,
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure ν_avg)) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
                (balayageMeasure hH hcap
                  (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_subtype_val)⟩
      have hint_eq_σ : ∀ σ : ProbabilityMeasure H,
          ∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure σ) = ∫ x : H, g_n x ∂σ := fun σ => by
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      rw [hint_eq_σ ν_avg]
      have havg_eq : ∫ x : H, g_n x ∂ν_avg = circleAverage (balayageIntegral hH hcap g_n) w₀ ρ :=
        hm_int g_n
      rw [havg_eq, circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcont_θ : Continuous (fun θ : ℝ => balayageIntegral hH hcap g_n (circleMap w₀ ρ θ)) :=
        (continuousOn_balayageIntegral hH hcap g_n).comp_continuous (continuous_circleMap w₀ ρ)
          (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))
      have hnn_θ : ∀ θ : ℝ, 0 ≤ balayageIntegral hH hcap g_n (circleMap w₀ ρ θ) := fun θ => by
        have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        rw [← hint_eq_σ]
        refine integral_nonneg_of_ae ?_
        have hmem : ∀ᵐ t ∂(toComplexMeasure (balayageMeasure hH hcap hwc)), t ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]; exact hsupp _
        filter_upwards [hmem] with t ht
        dsimp only [Pi.zero_apply]
        unfold logKernelTrunc
        split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          have hpos : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
          have hzR : ‖z‖ ≤ R := by simpa using hHR hz
          have htR : ‖t‖ ≤ R := by simpa using ht
          have hleD : ‖z - t‖ ≤ D := (norm_sub_le z t).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
          linarith [Real.log_le_log hpos hleD]
      rw [ofReal_integral_eq_lintegral_ofReal hcont_θ.integrableOn_Ioc (Filter.Eventually.of_forall hnn_θ)]
      congr 1; ext θ
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      simp only [balayageIntegral, hwc, ↓reduceDIte]
      rw [← hint_eq_σ]
    simp_rw [hstep_n]
    rw [← ENNReal.mul_iSup]
    congr 1
    have hmeas_θ : ∀ n : ℕ, Measurable (fun θ : ℝ =>
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
          (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_subtype_val)⟩
      have hrew : (fun θ : ℝ =>
          ∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
            (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) =
          fun θ : ℝ => balayageIntegral hH hcap g_n (circleMap w₀ ρ θ) := by
        ext θ
        have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hrew' : (fun θ : ℝ => ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
            (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) =
          fun θ : ℝ => ENNReal.ofReal (balayageIntegral hH hcap g_n (circleMap w₀ ρ θ)) := by
        ext θ; congr 1; exact congr_fun hrew θ
      rw [hrew']
      exact ENNReal.measurable_ofReal.comp
        ((continuousOn_balayageIntegral hH hcap g_n).comp_continuous (continuous_circleMap w₀ ρ)
          (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))).measurable
    have hmono_θ : Monotone (fun (n : ℕ) (θ : ℝ) =>
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
          (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) := by
      intro m n hmn θ
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      refine ENNReal.ofReal_le_ofReal ?_
      have hint_k : ∀ k : ℕ, Integrable (fun t : ℂ => logKernelTrunc D (k : ℝ) z t)
          (toComplexMeasure (balayageMeasure hH hcap hwc)) := fun k => by
        have hcont_k : Continuous (fun t : ℂ => logKernelTrunc D (k : ℝ) z t) :=
          (continuous_logKernelTrunc D (k : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_k.continuousOn
        have hmem : ∀ᵐ t ∂(toComplexMeasure (balayageMeasure hH hcap hwc)), t ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]; exact hsupp _
        exact Integrable.mono' (integrable_const B) hcont_k.aestronglyMeasurable (hmem.mono fun t ht => hB t ht)
      refine integral_mono (hint_k m) (hint_k n) fun t => ?_
      unfold logKernelTrunc
      split_ifs
      · exact Nat.cast_le.mpr hmn
      · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    rw [← lintegral_iSup hmeas_θ hmono_θ]
    congr 1; ext θ
    exact (hsup_eq _).symm

  have hkern_le_M₀ : ∀ z ∈ H, ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) ≤ ENNReal.ofReal M₀ := by
    intro z hz
    rw [hkern_pt z hz]
    have hpt : ∀ θ : ℝ,
        ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
          (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))) ≤ ENNReal.ofReal M₀ := by
      intro θ
      set w := circleMap w₀ ρ θ
      have hw_sph : w ∈ sphere w₀ ρ := circleMap_mem_sphere w₀ hρ.le θ
      have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw_sph)
      have hzw : z ≠ w := fun h => hwc (h ▸ hz)
      have hge := balayage_potential_ge hH hcap hwc hzw
      have hzR : ‖z‖ ≤ R := by simpa using hHR hz
      have hrep := logPotentialEReal_eq_sub_lintegral_logKernelENN
        (toComplexMeasure (balayageMeasure hH hcap hwc)) (hsupp _) (M := R) hzR
      simp only [max_self, measure_univ, ENNReal.toReal_one, one_mul] at hrep
      have heq_z := (integrable_and_eq_of_logPotentialEReal_ne_bot _ (hsupp _) hge.1).2.2
      rw [heq_z] at hrep
      set Kval := ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap hwc))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_ennreal_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hrep
        exact EReal.coe_ne_bot _ hrep
      rw [ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep
      have hg_bd : greenFunc hH hcap w ≤ |B_g| := by
        have hb := hBg w hw_sph
        rw [Real.norm_eq_abs] at hb
        exact (le_abs_self _).trans (hb.trans (le_abs_self _))
      have hlog_δ : Real.log δ ≤ Real.log ‖z - w‖ := Real.log_le_log hδ_pos (hδ z hz w hw_sph)
      have hK_real : Kval.toReal ≤ M₀ := by dsimp [M₀]; linarith [hge.2.2]
      calc Kval = ENNReal.ofReal Kval.toReal := (ENNReal.ofReal_toReal hK_nt).symm
        _ ≤ ENNReal.ofReal M₀ := ENNReal.ofReal_le_ofReal hK_real
    calc ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume
        ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ _θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal M₀ ∂volume := by
            gcongr
            exact hpt _
      _ = ENNReal.ofReal M₀ := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              mul_comm (ENNReal.ofReal M₀), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
              ENNReal.ofReal_one, one_mul]
  have hν_avg_fin : logEnergy (toComplexMeasure ν_avg) ≠ ⊤ := by
    have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure ν_avg)
      (toComplexMeasure ν_avg) (hsupp ν_avg) (hsupp ν_avg)
    rw [mutualLogEnergy_self] at hrep
    rw [hrep]
    have hK_lt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2
        ∂((toComplexMeasure ν_avg).prod (toComplexMeasure ν_avg)) < ⊤ := by
      rw [lintegral_prod _ (measurable_logKernelENN D).aemeasurable]
      have hmem : ∀ᵐ z ∂(toComplexMeasure ν_avg), z ∈ H := by
        rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ν_avg
      calc ∫⁻ z : ℂ, ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) ∂(toComplexMeasure ν_avg)
          ≤ ∫⁻ _z : ℂ, ENNReal.ofReal M₀ ∂(toComplexMeasure ν_avg) :=
            lintegral_mono_ae (hmem.mono fun z hz => hkern_le_M₀ z hz)
        _ = ENNReal.ofReal M₀ := by rw [lintegral_const, measure_univ, mul_one]
        _ < ⊤ := ENNReal.ofReal_lt_top
    rw [ereal_coe_ennreal_eq_toReal hK_lt.ne, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

  have hmut_eq : ∀ σ : ProbabilityMeasure H, logEnergy (toComplexMeasure σ) ≠ ⊤ →
      (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure ν_avg)).toReal =
        (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure (balayageMeasure hH hcap hw₀))).toReal := by
    intro σ hσ_fin

    have hmem_σ : ∀ᵐ z ∂(toComplexMeasure σ), z ∈ H := by
      rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed σ
    have hK_eq_σ : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2
          ∂((toComplexMeasure σ).prod (toComplexMeasure ν_avg)) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
              (toComplexMeasure (balayageMeasure hH hcap
                (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) ∂volume := by
      rw [lintegral_prod _ (measurable_logKernelENN D).aemeasurable]
      have hcongr : ∫⁻ z : ℂ, ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) ∂(toComplexMeasure σ) =
          ∫⁻ z : ℂ, (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              (∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
                (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume)
            ∂(toComplexMeasure σ) := lintegral_congr_ae (hmem_σ.mono fun z hz => hkern_pt z hz)
      rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1

      have hmeas_zθ : Measurable (fun p : ℂ × ℝ =>
          ∫⁻ t : ℂ, logKernelENN D p.1 t ∂(toComplexMeasure (balayageMeasure hH hcap
            (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le p.2)))))) := by


        have hrew_fn : (fun p : ℂ × ℝ =>
            ∫⁻ t : ℂ, logKernelENN D p.1 t ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le p.2)))))) =
            fun p : ℂ × ℝ => ⨆ n : ℕ, ENNReal.ofReal (∫ t : ℂ, max 0 (logKernelTrunc D (n : ℝ) p.1 t)
              ∂(toComplexMeasure (balayageMeasure hH hcap
                (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le p.2)))))) := by
          ext ⟨z, θ⟩
          set νθ := toComplexMeasure (balayageMeasure hH hcap
            (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))
          have hpt : ∀ t : ℂ, logKernelENN D z t =
              ⨆ n : ℕ, ENNReal.ofReal (max 0 (logKernelTrunc D (n : ℝ) z t)) := fun t => by
            unfold logKernelENN logKernelTrunc
            split_ifs with heq
            · have : (fun n : ℕ => ENNReal.ofReal (max (0 : ℝ) (n : ℝ))) =
                  fun n : ℕ => ENNReal.ofReal (n : ℝ) := by
                ext n; rw [max_eq_right (Nat.cast_nonneg n)]
              rw [this, iSup_ofReal_natCast_eq_top]
            · refine le_antisymm ?_ (iSup_le fun n => by
                rcases le_total 0 (min (Real.log D - Real.log ‖z - t‖) (n : ℝ)) with h | h
                · rw [max_eq_right h]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
                · rw [max_eq_left h, ENNReal.ofReal_zero]; exact bot_le)
              obtain ⟨N, hN⟩ := exists_nat_ge (Real.log D - Real.log ‖z - t‖)
              refine le_iSup_of_le N ?_
              rw [min_eq_left hN]
              exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
          have hmeas_t : ∀ n : ℕ, Measurable (fun t : ℂ => ENNReal.ofReal (max 0 (logKernelTrunc D (n : ℝ) z t))) :=
            fun n => ENNReal.measurable_ofReal.comp (measurable_const.max
              ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).measurable)
          have hmono_t : Monotone (fun (n : ℕ) (t : ℂ) => ENNReal.ofReal (max 0 (logKernelTrunc D (n : ℝ) z t))) := by
            intro m n hmn t
            refine ENNReal.ofReal_le_ofReal (max_le_max_left 0 ?_)
            unfold logKernelTrunc; split_ifs
            · exact Nat.cast_le.mpr hmn
            · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
          simp_rw [hpt]
          rw [lintegral_iSup hmeas_t hmono_t]
          congr 1; ext n
          have hcont_t : Continuous (fun t : ℂ => max 0 (logKernelTrunc D (n : ℝ) z t)) :=
            continuous_const.max ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
              (continuous_const.prodMk continuous_id))
          have hmem_t : ∀ᵐ t ∂νθ, t ∈ closedBall (0 : ℂ) R := by rw [ae_iff]; exact hsupp _
          obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_t.continuousOn
          have hint_t : Integrable (fun t : ℂ => max 0 (logKernelTrunc D (n : ℝ) z t)) νθ :=
            Integrable.mono' (integrable_const B) hcont_t.aestronglyMeasurable (hmem_t.mono fun t ht => hB t ht)
          exact (ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun _ => le_max_left _ _)).symm
        rw [hrew_fn]
        refine Measurable.iSup fun n => ENNReal.measurable_ofReal.comp ?_

        refine Continuous.measurable ?_
        rw [continuous_iff_continuousAt]
        rintro ⟨z₁, θ₁⟩
        rw [Metric.continuousAt_iff]
        intro ε hε
        let h_fn : ℂ × H → ℝ := fun p => max 0 (logKernelTrunc D (n : ℝ) p.1 p.2.1)
        have hh_cont : Continuous h_fn :=
          continuous_const.max ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

        have hunif : ∃ δ₁ > 0, ∀ z : ℂ, dist z z₁ < δ₁ → ∀ x : H,
            |h_fn (z, x) - h_fn (z₁, x)| < ε / 2 := by
          have hcomp : IsCompact (closedBall z₁ 1 ×ˢ (Set.univ : Set H)) :=
            (isCompact_closedBall z₁ 1).prod isCompact_univ
          have huc := hcomp.uniformContinuousOn_of_continuous hh_cont.continuousOn
          rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity) with ⟨δ₁, hδ₁, hδ₁_u⟩
          refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun z hz x => ?_⟩
          have hz_cb : z ∈ closedBall z₁ 1 := by
            rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hz (min_le_right _ _)).le
          have hdist_p : dist (z, x) (z₁, x) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact lt_of_lt_of_le hz (min_le_left _ _)
          simpa [Real.dist_eq] using hδ₁_u (z, x) ⟨hz_cb, trivial⟩ (z₁, x) ⟨mem_closedBall_self zero_le_one, trivial⟩ hdist_p
        rcases hunif with ⟨δ₁, hδ₁, hδ₁_bd⟩
        let g₁ : C(H, ℝ) := ⟨fun x => h_fn (z₁, x), hh_cont.comp (continuous_const.prodMk continuous_id)⟩
        have hθ_cont : Continuous (fun θ : ℝ => balayageIntegral hH hcap g₁ (circleMap w₀ ρ θ)) :=
          (continuousOn_balayageIntegral hH hcap g₁).comp_continuous (continuous_circleMap w₀ ρ)
            (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))
        rcases Metric.continuousAt_iff.mp (hθ_cont.continuousAt (x := θ₁)) (ε / 2) (by positivity) with ⟨δ₂, hδ₂, hδ₂_bd⟩
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨z, θ⟩ hp => ?_⟩
        have hz_d : dist z z₁ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
        have hθ_d : dist θ θ₁ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
        have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        have hwc₁ := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ₁))
        have hmap_eq : ∀ (z' : ℂ) (θ' : ℝ),
            ∫ t : ℂ, max 0 (logKernelTrunc D (n : ℝ) z' t) ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ'))))) =
            ∫ x : H, h_fn (z', x) ∂(balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ')))) := fun z' θ' => by
          unfold toComplexMeasure
          exact integral_map continuous_subtype_val.aemeasurable
            (continuous_const.max ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
              (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        rw [Real.dist_eq, hmap_eq z θ, hmap_eq z₁ θ₁]
        have hi_z : Integrable (fun x : H => h_fn (z, x)) (balayageMeasure hH hcap hwc) :=
          (hh_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi_z₁ : Integrable (fun x : H => h_fn (z₁, x)) (balayageMeasure hH hcap hwc) :=
          g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hpart1 : |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcap hwc)) -
            (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc))| ≤ ε / 2 := by
          rw [← integral_sub hi_z hi_z₁, ← Real.norm_eq_abs]
          calc ‖∫ x : H, (h_fn (z, x) - h_fn (z₁, x)) ∂(balayageMeasure hH hcap hwc)‖
              ≤ ∫ _x : H, (ε / 2) ∂(balayageMeasure hH hcap hwc) :=
                norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
                  rw [Real.norm_eq_abs]; exact (hδ₁_bd z hz_d x).le)
            _ = ε / 2 := by simp
        have hpart2 : |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc)) -
            (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc₁))| < ε / 2 := by
          have := hδ₂_bd hθ_d
          simp only [balayageIntegral, hwc, hwc₁, ↓reduceDIte, Real.dist_eq] at this
          exact this
        calc |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcap hwc)) -
              (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc₁))|
            ≤ |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcap hwc)) -
                (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc))| +
              |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc)) -
                (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc₁))| := abs_sub_le _ _ _
          _ < ε := by linarith
      rw [lintegral_lintegral_swap hmeas_zθ.aemeasurable]
      congr 1; ext θ
      exact (lintegral_prod _ (measurable_logKernelENN D).aemeasurable).symm

    have hK_eval : ∀ (τ : ProbabilityMeasure H), logEnergy (toComplexMeasure τ) ≠ ⊤ →
        ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure τ)) =
          ENNReal.ofReal ((mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure τ)).toReal + Real.log D) := by
      intro τ hτ_fin
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ) (toComplexMeasure τ)
        (hsupp σ) (hsupp τ) hσ_fin hτ_fin).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ) (toComplexMeasure τ) (hsupp σ) (hsupp τ)
      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ) (toComplexMeasure τ)
        (hsupp σ) (hsupp τ)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure τ))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep
        exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff] at hrep
      have hK_toReal : Kval.toReal = (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure τ)).toReal + Real.log D := by
        linarith
      rw [← hK_toReal, ENNReal.ofReal_toReal hK_nt]
    rw [hK_eval ν_avg hν_avg_fin] at hK_eq_σ
    have hK_θ : ∀ θ : ℝ,
        ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
          (toComplexMeasure (balayageMeasure hH hcap
            (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) =
        ENNReal.ofReal (-(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
          greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) := fun θ => by
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      rw [hK_eval (balayageMeasure hH hcap hwc) (logEnergy_balayageMeasure_ne_top hH hcap hwc),
        mutualLogEnergy_balayage_toReal hH hcap hwc σ hσ_fin]
    simp_rw [hK_θ] at hK_eq_σ

    have hcont_rhs : Continuous (fun θ : ℝ =>
        -(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
          greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) := by
      have h1 : ContinuousOn (fun w : ℂ =>
          -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) + Real.log D) Hᶜ :=
        (((continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed σ)).sub
          hgreen_cont).neg).add continuousOn_const
      exact h1.comp_continuous (continuous_circleMap w₀ ρ)
        (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))
    have hnn_rhs : ∀ θ : ℝ, 0 ≤ -(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
        greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D := fun θ => by
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hwc)) (hsupp σ) (hsupp _)
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hwc))
        (hsupp σ) (hsupp _) hσ_fin (logEnergy_balayageMeasure_ne_top hH hcap hwc)).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hwc)) (hsupp σ) (hsupp _)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
        (toComplexMeasure (balayageMeasure hH hcap hwc)))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep; exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff, mutualLogEnergy_balayage_toReal hH hcap hwc σ hσ_fin] at hrep
      linarith [ENNReal.toReal_nonneg (a := Kval)]
    rw [← ofReal_integral_eq_lintegral_ofReal hcont_rhs.integrableOn_Ioc (Filter.Eventually.of_forall hnn_rhs),
      ← ENNReal.ofReal_mul (by positivity)] at hK_eq_σ
    have hrhs_ca : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi),
        (-(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
          greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) ∂volume =
        -(logPotential (toComplexMeasure σ) w₀ - greenFunc hH hcap w₀) + Real.log D := by
      have hca : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi),
          (-(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
            greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) ∂volume =
          circleAverage (fun w => -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) + Real.log D) w₀ ρ := by
        rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
      rw [hca]
      have hci_σ : CircleIntegrable (logPotential (toComplexMeasure σ)) w₀ ρ :=
        ((continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed σ)).mono
          (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
      have hci_g : CircleIntegrable (greenFunc hH hcap) w₀ ρ :=
        (hgreen_cont.mono (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
      have hci_sub : CircleIntegrable (fun w : ℂ => -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w)) w₀ ρ :=
        (hci_σ.sub hci_g).neg
      have hneg_ca : circleAverage (fun w : ℂ => -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w)) w₀ ρ =
          -circleAverage (fun w : ℂ => logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) w₀ ρ := by
        simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_neg]; ring
      rw [circleAverage_fun_add hci_sub (continuousOn_const.circleIntegrable hρ.le),
        circleAverage_const, hneg_ca, circleAverage_fun_sub hci_σ hci_g]
      have hmvp_σ := circleAverage_logPotential_off_support (toComplexMeasure σ) hHR
        (toComplexMeasure_compl_eq_zero hH.isClosed σ) hρ hcb
      have hmvp_g : circleAverage (greenFunc hH hcap) w₀ ρ = greenFunc hH hcap w₀ := by
        unfold greenFunc
        have hci_μ : CircleIntegrable (logPotential (toComplexMeasure (equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1))) w₀ ρ :=
          ((continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).mono
            (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        rw [circleAverage_fun_sub hci_μ (continuousOn_const.circleIntegrable hρ.le),
          circleAverage_const, circleAverage_logPotential_off_support _ hHR
            (toComplexMeasure_compl_eq_zero hH.isClosed _) hρ hcb]
      rw [hmvp_σ, hmvp_g]
    rw [hrhs_ca] at hK_eq_σ
    have hnn_lhs : 0 ≤ (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure ν_avg)).toReal + Real.log D := by
      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ)
        (toComplexMeasure ν_avg) (hsupp σ) (hsupp ν_avg)
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ) (toComplexMeasure ν_avg)
        (hsupp σ) (hsupp ν_avg) hσ_fin hν_avg_fin).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ) (toComplexMeasure ν_avg) (hsupp σ) (hsupp ν_avg)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure ν_avg))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep; exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff] at hrep
      linarith [ENNReal.toReal_nonneg (a := Kval)]
    have hnn_rhs0 : 0 ≤ -(logPotential (toComplexMeasure σ) w₀ - greenFunc hH hcap w₀) + Real.log D := by
      have h1 := congr_arg ENNReal.toReal hK_eq_σ
      rw [ENNReal.toReal_ofReal hnn_lhs] at h1
      by_contra hneg
      push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero] at h1

      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hw₀)) (hsupp σ) (hsupp _)
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hw₀))
        (hsupp σ) (hsupp _) hσ_fin (logEnergy_balayageMeasure_ne_top hH hcap hw₀)).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hw₀)) (hsupp σ) (hsupp _)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
        (toComplexMeasure (balayageMeasure hH hcap hw₀)))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep; exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff, mutualLogEnergy_balayage_toReal hH hcap hw₀ σ hσ_fin] at hrep
      linarith [ENNReal.toReal_nonneg (a := Kval)]
    have htoReal := congr_arg ENNReal.toReal hK_eq_σ
    rw [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs0] at htoReal
    rw [mutualLogEnergy_balayage_toReal hH hcap hw₀ σ hσ_fin]
    linarith

  let ν₀ := balayageMeasure hH hcap hw₀
  have hν₀_fin := logEnergy_balayageMeasure_ne_top hH hcap hw₀
  have h1 := hmut_eq ν_avg hν_avg_fin
  have h2 := hmut_eq ν₀ hν₀_fin
  have hsym : (mutualLogEnergy (toComplexMeasure ν₀) (toComplexMeasure ν_avg)).toReal =
      (mutualLogEnergy (toComplexMeasure ν_avg) (toComplexMeasure ν₀)).toReal := by
    have hsym_er : mutualLogEnergy (toComplexMeasure ν₀) (toComplexMeasure ν_avg) =
        mutualLogEnergy (toComplexMeasure ν_avg) (toComplexMeasure ν₀) := by
      unfold mutualLogEnergy
      have hswap : ∀ f : ℂ → ℂ → ℝ≥0∞, Measurable (fun p : ℂ × ℂ => f p.1 p.2) →
          (∀ x y, f x y = f y x) →
          ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure ν₀).prod (toComplexMeasure ν_avg)) =
          ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure ν_avg).prod (toComplexMeasure ν₀)) := by
        intro f hf hfs
        rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.aemeasurable,
          lintegral_lintegral_swap hf.aemeasurable]
        congr 1; ext x; congr 1; ext y; exact hfs y x
      rw [hswap logInvPosENN measurable_logInvPosENN (fun x y => by
            by_cases h : x = y <;> simp [logInvPosENN, h, eq_comm, norm_sub_rev]),
        hswap logPosENN measurable_logPosENN (fun x y => by unfold logPosENN; rw [norm_sub_rev])]
    rw [hsym_er]
  have hdiff0 : (logEnergy (toComplexMeasure ν_avg)).toReal + (logEnergy (toComplexMeasure ν₀)).toReal -
      2 * (mutualLogEnergy (toComplexMeasure ν_avg) (toComplexMeasure ν₀)).toReal = 0 := by
    rw [← mutualLogEnergy_self (toComplexMeasure ν_avg), ← mutualLogEnergy_self (toComplexMeasure ν₀)]
    linarith
  have hC_eq : toComplexMeasure ν_avg = toComplexMeasure ν₀ :=
    eq_of_energy_diff_eq_zero (toComplexMeasure ν_avg) (toComplexMeasure ν₀)
      (hsupp ν_avg) (hsupp ν₀) hν_avg_fin hν₀_fin hdiff0
  have hν_eq : ν_avg = ν₀ := toComplexMeasure_injective hH.isClosed hC_eq
  have hfinal := hm_int f
  rw [show ∫ x : H, f x ∂m_avg = ∫ x : H, f x ∂ν_avg from rfl, hν_eq] at hfinal
  rw [← hfinal]
  simp only [balayageIntegral, hw₀, ↓reduceDIte, ν₀]




theorem harnack_balayage {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {r : ℝ} (hr : 0 < r) (hHr : H ⊆ ball (0 : ℂ) r)
    {w : ℂ} (hw : r < ‖w‖) {f : C(H, ℝ)} (hf : ∀ x : H, 0 ≤ f x) :
    have hw_c : w ∈ Hᶜ := fun hwH => by
      have : ‖w‖ < r := by simpa using hHr hwH
      linarith
    ∫ x : H, f x ∂(balayageMeasure hH hcap hw_c) ≤
      ((‖w‖ + r) / (‖w‖ - r)) * ∫ x : H, f x ∂(equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1) := by
  intro hw_c
  have hsub_compl : {z : ℂ | r < ‖z‖} ⊆ Hᶜ := fun z hz hzH => by
    have hz' : r < ‖z‖ := hz
    have : ‖z‖ < r := by simpa using hHr hzH
    linarith
  have hbound := harnack_at_infinity_of_circleMVP hr
    ((continuousOn_balayageIntegral hH hcap f).mono hsub_compl)
    (fun z hz => by
      have hzc : z ∈ Hᶜ := hsub_compl hz
      simp only [balayageIntegral, hzc, ↓reduceDIte]
      exact integral_nonneg hf)
    (fun z hz => by
      have hopen : IsOpen {x : ℂ | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
      rcases Metric.isOpen_iff.mp hopen z hz with ⟨ρ₀, hρ₀, hbz⟩
      refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
      have hcb_out : closedBall z ρ ⊆ {x : ℂ | r < ‖x‖} := (closedBall_subset_ball hρ.2).trans hbz
      exact ⟨fun x hx => hcb_out hx,
        circleAverage_balayageIntegral hH hcap hρ.1 (hcb_out.trans hsub_compl) f⟩)
    (tendsto_balayageIntegral_atInfinity hH hcap f)
    hw
  simpa only [balayageIntegral, hw_c, ↓reduceDIte] using hbound

end Jsp0863























open scoped ENNReal NNReal Topology CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863





lemma measure_le_of_integral_le_continuous {E : Type*} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ν μ : Measure E) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hle : ∀ f : C(E, ℝ), (∀ x : E, 0 ≤ f x) → ∫ x : E, f x ∂ν ≤ ∫ x : E, f x ∂μ) :
    ν ≤ μ := by

  have hclosed : ∀ F : Set E, IsClosed F → ν F ≤ μ F := by
    intro F hF
    by_cases hFne : F.Nonempty
    · let f : ℕ → C(E, ℝ) := fun n =>
        ⟨fun x => max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F),
          continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))⟩
      have hf_nn : ∀ n x, 0 ≤ f n x := fun n x => le_max_left _ _
      have hf_le1 : ∀ n x, f n x ≤ 1 := fun n x => max_le zero_le_one (by
        have hprod : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x F :=
          mul_nonneg (by positivity) Metric.infDist_nonneg
        calc
          1 - ((n : ℝ) + 1) * Metric.infDist x F ≤ 1 - 0 :=
            sub_le_sub_left hprod 1
          _ = 1 := sub_zero 1)
      have hf_lim : ∀ x : E, Tendsto (fun n : ℕ => f n x) atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) x)) := by
        intro x
        by_cases hx : x ∈ F
        · rw [Set.indicator_of_mem hx]
          have h0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hx
          have heq : (fun n : ℕ => f n x) = fun _ => (1 : ℝ) := by
            ext n; simp [f, h0]
          rw [heq]; exact tendsto_const_nhds
        · rw [Set.indicator_of_notMem hx]
          have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hx
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x F)⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          dsimp [f]
          refine max_eq_left ?_
          have h1 : (Metric.infDist x F)⁻¹ < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have h2 : 1 < ((n : ℝ) + 1) * Metric.infDist x F := by
            rw [inv_lt_iff_one_lt_mul₀' hpos] at h1
            linarith [mul_comm (Metric.infDist x F) ((n : ℝ) + 1)]
          linarith
      have hint_lim : ∀ (m : Measure E) [IsFiniteMeasure m],
          Tendsto (fun n : ℕ => ∫ x : E, f n x ∂m) atTop (𝓝 (m F).toReal) := by
        intro m _
        have h1 : Tendsto (fun n : ℕ => ∫ x : E, f n x ∂m) atTop
            (𝓝 (∫ x : E, F.indicator (fun _ => (1 : ℝ)) x ∂m)) :=
          tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const 1)
            (fun n => Filter.Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (hf_nn n x)]; exact hf_le1 n x)
            (Filter.Eventually.of_forall hf_lim)
        have h2 : ∫ x : E, F.indicator (fun _ => (1 : ℝ)) x ∂m = (m F).toReal := by
          rw [integral_indicator hF.measurableSet, setIntegral_const, Measure.real, smul_eq_mul, mul_one]
        rwa [h2] at h1
      have hle_toReal : (ν F).toReal ≤ (μ F).toReal :=
        le_of_tendsto_of_tendsto (hint_lim ν) (hint_lim μ)
          (Filter.Eventually.of_forall fun n => hle (f n) (hf_nn n))
      exact (ENNReal.toReal_le_toReal (measure_ne_top ν F) (measure_ne_top μ F)).mp hle_toReal
    · rw [Set.not_nonempty_iff_eq_empty.mp hFne]; simp

  refine Measure.le_iff.mpr fun s hs => ?_
  rw [hs.measure_eq_iSup_isCompact (μ := ν)]
  refine iSup₂_le fun K hKs => iSup_le fun hKc => ?_
  exact (hclosed K hKc.isClosed).trans (measure_mono hKs)





private lemma hasSum_log_norm_one_sub {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun n : ℕ => -((ζ ^ (n + 1) / ((n : ℂ) + 1)).re)) (Real.log ‖1 - ζ‖) := by
  have h1 : Summable (fun n : ℕ => ζ ^ (n + 1) / ((n : ℂ) + 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖ζ‖ ^ (n + 1)) ?_ fun n => ?_
    · exact (summable_geometric_of_lt_one (norm_nonneg ζ) hζ).comp_injective Nat.succ_injective
    · rw [norm_div, norm_pow]
      have hden : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
        have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      exact div_le_self (pow_nonneg (norm_nonneg ζ) _) hden
  set S : ℂ := ∑' n : ℕ, ζ ^ (n + 1) / ((n : ℂ) + 1)

  let S_N : ℕ → ℝ → ℂ := fun N t => ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1)
  have hderiv : ∀ (N : ℕ) (t : ℝ),
      HasDerivAt (fun s : ℝ => (1 - (s : ℂ) * ζ) * Complex.exp (S_N N s))
        (-ζ * ((t : ℂ) * ζ) ^ N * Complex.exp (S_N N t)) t := by
    intro N t
    have hS_deriv : HasDerivAt (S_N N) (ζ * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n) t := by
      have hterm : ∀ n ∈ Finset.range N,
          HasDerivAt (fun s : ℝ => ((s : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1))
            (ζ * ((t : ℂ) * ζ) ^ n) t := fun n _ => by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
        have hpow := hlin.pow (n + 1)
        have hdiv : HasDerivAt (fun s : ℝ => ((s : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1))
            ((((n + 1 : ℕ) : ℂ) * ((t : ℂ) * ζ) ^ (n + 1 - 1) * ζ) / ((n : ℂ) + 1)) t :=
          hpow.div_const ((n : ℂ) + 1)
        have hne : ((n : ℂ) + 1) ≠ 0 := by
          have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
        have heq_d : (((n + 1 : ℕ) : ℂ) * ((t : ℂ) * ζ) ^ (n + 1 - 1) * ζ) / ((n : ℂ) + 1) =
            ζ * ((t : ℂ) * ζ) ^ n := by
          rw [Nat.add_sub_cancel]; push_cast
          field_simp [hne]
        exact hdiv.congr_deriv heq_d
      have hsum := HasDerivAt.fun_sum hterm
      simpa [S_N, Finset.mul_sum] using hsum
    have h1_deriv : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * ζ) (-ζ) t := by
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
      have hsub := (hasDerivAt_const t (1 : ℂ)).fun_sub hlin
      simpa using hsub
    have hexp_deriv : HasDerivAt (fun s : ℝ => Complex.exp (S_N N s))
        (Complex.exp (S_N N t) * (ζ * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n)) t :=
      hS_deriv.cexp
    have hprod := h1_deriv.fun_mul hexp_deriv
    have hgeom : (1 - (t : ℂ) * ζ) * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n = 1 - ((t : ℂ) * ζ) ^ N := by
      have := geom_sum_mul ((t : ℂ) * ζ) N
      linear_combination -this
    have heq_p : (-ζ) * Complex.exp (S_N N t) +
        (1 - (t : ℂ) * ζ) * (Complex.exp (S_N N t) * (ζ * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n)) =
        -ζ * ((t : ℂ) * ζ) ^ N * Complex.exp (S_N N t) := by
      linear_combination Complex.exp (S_N N t) * ζ * hgeom
    exact hprod.congr_deriv heq_p
  have hS_bd : ∀ (N : ℕ) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 → ‖S_N N t‖ ≤ (1 - ‖ζ‖)⁻¹ := by
    intro N t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    calc ‖S_N N t‖
        ≤ ∑ n ∈ Finset.range N, ‖((t : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖ζ‖ ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_div, norm_pow, norm_mul]
          have hden : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
            have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
            linarith
          have hmul : ‖(t : ℂ)‖ * ‖ζ‖ ≤ ‖ζ‖ := mul_le_of_le_one_left (norm_nonneg ζ) ht_norm
          have hpow1 : (‖(t : ℂ)‖ * ‖ζ‖) ^ (n + 1) ≤ ‖ζ‖ ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) hmul _
          have hpow2 : ‖ζ‖ ^ (n + 1) ≤ ‖ζ‖ ^ n := by
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg ζ) _) hζ.le
          exact (div_le_self (by positivity) hden).trans (hpow1.trans hpow2)
      _ ≤ ∑' n : ℕ, ‖ζ‖ ^ n :=
          (summable_geometric_of_lt_one (norm_nonneg ζ) hζ).sum_le_tsum _ (fun _ _ => pow_nonneg (norm_nonneg ζ) _)
      _ = (1 - ‖ζ‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg ζ) hζ
  have hdiff_bd : ∀ N : ℕ, ‖(1 - ζ) * Complex.exp (S_N N 1) - 1‖ ≤
      ‖ζ‖ ^ (N + 1) * Real.exp (1 - ‖ζ‖)⁻¹ := by
    intro N
    have hcont : Continuous (fun s : ℝ => -ζ * ((s : ℂ) * ζ) ^ N * Complex.exp (S_N N s)) := by
      have hS_cont : Continuous (S_N N) :=
        continuous_finsetSum _ fun n _ =>
          ((Complex.continuous_ofReal.mul continuous_const).pow _).div_const _
      exact ((continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow N)).mul
        (Complex.continuous_exp.comp hS_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv N t) (hcont.intervalIntegrable 0 1)
    have h0 : (1 - ((0 : ℝ) : ℂ) * ζ) * Complex.exp (S_N N 0) = 1 := by
      have hS0 : S_N N 0 = 0 := by simp [S_N]
      simp [hS0]
    have h1_val : (1 - ((1 : ℝ) : ℂ) * ζ) * Complex.exp (S_N N 1) = (1 - ζ) * Complex.exp (S_N N 1) := by simp
    rw [h0, h1_val] at hftc
    rw [← hftc]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => -ζ * ((s : ℂ) * ζ) ^ N * Complex.exp (S_N N s))
      (C := ‖ζ‖ ^ (N + 1) * Real.exp (1 - ‖ζ‖)⁻¹) fun t ht => by
        have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le zero_le_one]
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact ⟨ht.1.le, ht.2⟩
        have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Set.uIcc_of_le zero_le_one] at ht'
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; exact ht'.2
        rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_mul, Complex.norm_exp]
        have h1' : ‖ζ‖ * (‖(t : ℂ)‖ * ‖ζ‖) ^ N ≤ ‖ζ‖ ^ (N + 1) := by
          rw [pow_succ']
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ζ)
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg ζ) ht_norm) _
        have h2' : Real.exp (S_N N t).re ≤ Real.exp (1 - ‖ζ‖)⁻¹ :=
          Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hS_bd N t ht'))
        exact mul_le_mul h1' h2' (Real.exp_pos _).le (pow_nonneg (norm_nonneg ζ) _)
    simpa using hbd_int
  have hlim_prod : Tendsto (fun N : ℕ => (1 - ζ) * Complex.exp (S_N N 1)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow0 : Tendsto (fun N : ℕ => ‖ζ‖ ^ (N + 1) * Real.exp (1 - ‖ζ‖)⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ζ) hζ).comp
        (tendsto_add_atTop_nat 1)).mul_const (Real.exp (1 - ‖ζ‖)⁻¹)
    filter_upwards [Metric.tendsto_nhds.mp hpow0 ε hε] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hdiff_bd N) hN
  have hlim_exp : Tendsto (fun N : ℕ => (1 - ζ) * Complex.exp (S_N N 1)) atTop
      (𝓝 ((1 - ζ) * Complex.exp S)) := by
    have hS1 : ∀ N : ℕ, S_N N 1 = ∑ n ∈ Finset.range N, ζ ^ (n + 1) / ((n : ℂ) + 1) := fun N => by
      simp [S_N]
    simp_rw [hS1]
    exact tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp h1.hasSum.tendsto_sum_nat)
  have heq1 : (1 - ζ) * Complex.exp S = 1 := tendsto_nhds_unique hlim_exp hlim_prod
  have hnorm_eq : ‖1 - ζ‖ * Real.exp S.re = 1 := by
    have := congr_arg norm heq1
    rwa [norm_mul, Complex.norm_exp, norm_one] at this
  have h1mζ_pos : 0 < ‖1 - ζ‖ := by
    have : ‖1 - ζ‖ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hnorm_eq; exact zero_ne_one hnorm_eq
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm this)
  have hlog_eq : Real.log ‖1 - ζ‖ = -S.re := by
    have := congr_arg Real.log hnorm_eq
    rw [Real.log_mul h1mζ_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at this
    linarith
  rw [hlog_eq]
  exact (Complex.reCLM.hasSum h1.hasSum).neg


private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hmI : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ : ℝ, HasDerivAt
        (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
        (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ => by
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        simpa using (h0.const_mul (m : ℂ)).mul_const Complex.I
      have h2 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      have heq_d : Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * ((m : ℂ) * Complex.I) / ((m : ℂ) * Complex.I) =
          Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := mul_div_cancel_right₀ _ hmI
      simpa only [heq_d] using h2
    have hcont : Continuous (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
    have hexp : Complex.exp ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hexp]; simp



private lemma integral_re_mul_re_exp {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (c d : ℂ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re *
          (d * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      if k = m then (c * d).re / 2 else 0 := by
  have hpt : ∀ θ : ℝ,
      (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re *
        (d * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      (1 / 2 : ℝ) *
        ((c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
         (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    intro θ
    set A := c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
    set B := d * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))
    have hre_id : A.re * B.re = (1 / 2 : ℝ) * (A * B + A * starRingEnd ℂ B).re := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre_id]
    congr 1; congr 1
    have hAB : A * B = (c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp [A, B]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hconjB : starRingEnd ℂ B = starRingEnd ℂ d * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp [B]
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hAB' : A * starRingEnd ℂ B =
        (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [hconjB]; dsimp [A]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hAB, hAB']
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hci1 : IntervalIntegrable (fun θ : ℝ =>
      (c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  have hci2 : IntervalIntegrable (fun θ : ℝ =>
      (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
       (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
         (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hci1.add hci2))
  rw [hre_int, intervalIntegral.integral_add hci1 hci2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I ((k : ℤ) - (m : ℤ)), integral_exp_int_mul_I ((k : ℤ) + (m : ℤ))]
  have hkp : ((k : ℤ) + (m : ℤ)) ≠ 0 := by omega
  rw [if_neg hkp, mul_zero, add_zero]
  by_cases hkm : k = m
  · have h0 : ((k : ℤ) - (m : ℤ)) = 0 := by omega
    rw [if_pos hkm, if_pos h0]
    have hre2 : ((c * d) * (2 * (Real.pi : ℂ))).re = (c * d).re * (2 * Real.pi) := by
      have : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre2]
    field_simp [Real.pi_pos.ne']
  · have hne : ((k : ℤ) - (m : ℤ)) ≠ 0 := by omega
    rw [if_neg hkm, if_neg hne, mul_zero, Complex.zero_re, mul_zero, mul_zero]




private lemma integral_mode_log_norm_sub {R_c : ℝ} (hR : 0 < R_c) {z : ℂ} (hz : ‖z‖ < R_c)
    {k : ℕ} (hk : 1 ≤ k) (c : ℂ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-2 * (k : ℝ) * R_c ^ k * (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
          Real.log ‖z - circleMap 0 R_c θ‖ =
      (c * z ^ k).re := by
  have hsplit : ∀ θ : ℝ, Real.log ‖z - circleMap 0 R_c θ‖ =
      Real.log R_c + Real.log ‖1 - z / circleMap 0 R_c θ‖ := fun θ => by
    have hcm_ne : circleMap 0 R_c θ ≠ 0 := by
      rw [circleMap_zero]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hcm_norm : ‖circleMap 0 R_c θ‖ = R_c := by
      rw [norm_circleMap_zero, abs_of_pos hR]
    have hfact : z - circleMap 0 R_c θ = -(circleMap 0 R_c θ) * (1 - z / circleMap 0 R_c θ) := by
      field_simp [hcm_ne]; ring
    have h1m_ne : 1 - z / circleMap 0 R_c θ ≠ 0 := by
      intro h0
      have hdiv : z / circleMap 0 R_c θ = 1 := sub_eq_zero.mp h0 |>.symm
      have : ‖z‖ / R_c = 1 := by
        have := congr_arg norm hdiv
        rwa [norm_div, hcm_norm, norm_one] at this
      have : ‖z‖ = R_c := by rwa [div_eq_one_iff_eq hR.ne'] at this
      linarith
    rw [hfact, norm_mul, norm_neg, hcm_norm, Real.log_mul hR.ne' (norm_ne_zero_iff.mpr h1m_ne)]

  have hseries : ∀ θ : ℝ,
      HasSum (fun n : ℕ =>
        -(((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
          (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re))
        (Real.log ‖1 - z / circleMap 0 R_c θ‖) := fun θ => by
    have hcm_norm : ‖circleMap 0 R_c θ‖ = R_c := by
      rw [norm_circleMap_zero, abs_of_pos hR]
    have hlt1 : ‖z / circleMap 0 R_c θ‖ < 1 := by
      rw [norm_div, hcm_norm, div_lt_one hR]; exact hz
    have hs := hasSum_log_norm_one_sub hlt1
    refine hs.congr_fun fun n => ?_
    congr 1
    have hpow : (z / circleMap 0 R_c θ) ^ (n + 1) / ((n : ℂ) + 1) =
        (((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ : ℝ) •
          (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))) := by
      rw [Complex.real_smul, circleMap_zero, div_pow, mul_pow, ← Complex.exp_nat_mul]
      have hexp_inv : (Complex.exp (((n + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)))⁻¹ =
          Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_neg]; congr 1; ring
      have hcast1 : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = ((n : ℂ) + 1)⁻¹ := by
        rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
      have hcast2 : (((R_c ^ (n + 1))⁻¹ : ℝ) : ℂ) = ((R_c : ℂ) ^ (n + 1))⁻¹ := by
        rw [Complex.ofReal_inv, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hcast1, hcast2, div_eq_mul_inv, div_eq_mul_inv, mul_inv, hexp_inv]
      ring
    rw [hpow, Complex.smul_re, smul_eq_mul]

  let mode : ℝ → ℝ := fun θ => -2 * (k : ℝ) * R_c ^ k * (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re
  have hmode_cont : Continuous mode :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))
  have hmode_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ = 0 := by
    dsimp [mode]
    rw [intervalIntegral.integral_const_mul]
    have hci : IntervalIntegrable (fun θ : ℝ => c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
    have hre_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), (c * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re =
        (∫ x in (0 : ℝ)..(2 * Real.pi), c * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hci
    rw [hre_eq, intervalIntegral.integral_const_mul]
    have hcast : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ => Complex.exp ((((k : ℤ) : ℂ)) * (θ : ℂ) * Complex.I) := by
      ext θ; simp
    rw [hcast, integral_exp_int_mul_I (k : ℤ), if_neg (by omega : (k : ℤ) ≠ 0), mul_zero,
      Complex.zero_re, mul_zero]
  have hconst_part : ∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ * Real.log R_c = 0 := by
    rw [intervalIntegral.integral_mul_const, hmode_int0, zero_mul]

  let term : ℕ → ℝ → ℝ := fun n θ =>
    mode θ * (-(((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
      (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re))
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n =>
    hmode_cont.mul ((continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))))).neg)
  have hterm_bd : ∀ (n : ℕ) (θ : ℝ), |term n θ| ≤
      (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1) := fun n θ => by
    dsimp [term, mode]
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos (pow_pos hR k), abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹),
      abs_of_pos (inv_pos.mpr (pow_pos hR (n + 1)))]
    have hre1 : |(c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re| ≤ ‖c‖ := by
      calc |(c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re|
          ≤ ‖c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
        _ = ‖c‖ := by
            rw [norm_mul, show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre2 : |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re| ≤ ‖z‖ ^ (n + 1) := by
      calc |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re|
          ≤ ‖z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ ^ (n + 1) := by
            rw [norm_mul, norm_pow,
              show -(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) = ((-(((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpow_eq : (R_c ^ (n + 1))⁻¹ * ‖z‖ ^ (n + 1) = (‖z‖ / R_c) ^ (n + 1) := by
      rw [div_pow, div_eq_inv_mul]
    have h1 : 2 * (k : ℝ) * R_c ^ k * |(c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re| ≤
        2 * (k : ℝ) * R_c ^ k * ‖c‖ := mul_le_mul_of_nonneg_left hre1 (by positivity)
    have h2 : ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
        |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re| ≤
        (‖z‖ / R_c) ^ (n + 1) := by
      calc ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
            |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re|
          ≤ 1 * (R_c ^ (n + 1))⁻¹ * ‖z‖ ^ (n + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr (pow_nonneg hR.le _))) hre2 (abs_nonneg _) (by positivity)
        _ = (‖z‖ / R_c) ^ (n + 1) := by rw [one_mul, hpow_eq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hratio_lt1 : ‖z‖ / R_c < 1 := (div_lt_one hR).mpr hz
  have hsum_bd : Summable (fun n : ℕ => (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) hratio_lt1).comp_injective Nat.succ_injective).mul_left _
  set B_tot := ∑' n : ℕ, (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1)
  have hlim_int : Tendsto (fun N : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ Finset.range N, term n θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖)) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine tendsto_integral_of_dominated_convergence (fun _ => B_tot)
      (fun N => (continuous_finsetSum _ fun n _ => hterm_cont n).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun N => Filter.Eventually.of_forall fun θ => ?_)
      (Filter.Eventually.of_forall fun θ => ?_)
    · rw [Real.norm_eq_abs]
      calc |∑ n ∈ Finset.range N, term n θ|
          ≤ ∑ n ∈ Finset.range N, |term n θ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1) :=
            Finset.sum_le_sum fun n _ => hterm_bd n θ
        _ ≤ B_tot := hsum_bd.sum_le_tsum _ (fun _ _ => by positivity)
    · exact ((hseries θ).mul_left (mode θ)).tendsto_sum_nat

  have hterm_int : ∀ n : ℕ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), term n θ =
        if k = n + 1 then (c * z ^ k).re else 0 := fun n => by
    have hfact : ∀ θ : ℝ, term n θ =
        (2 * (k : ℝ) * R_c ^ k * ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹) *
          ((c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re *
            (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re) := fun θ => by
      dsimp [term, mode]; ring
    simp_rw [hfact]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
      integral_re_mul_re_exp hk (Nat.succ_le_succ (Nat.zero_le n)) c (z ^ (n + 1))]
    split_ifs with hkn
    · subst hkn
      have hpow_cancel : R_c ^ (n + 1) * (R_c ^ (n + 1))⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero _ hR.ne')
      have hcast_n : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast_n]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      calc 2 * ((n : ℝ) + 1) * R_c ^ (n + 1) * ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ * ((c * z ^ (n + 1)).re / 2)
          = (R_c ^ (n + 1) * (R_c ^ (n + 1))⁻¹) * (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * (c * z ^ (n + 1)).re := by ring
        _ = (c * z ^ (n + 1)).re := by rw [hpow_cancel, mul_inv_cancel₀ hne, one_mul, one_mul]
    · simp
  have hsum_eval : ∀ N : ℕ, k ≤ N →
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ Finset.range N, term n θ =
        (c * z ^ k).re := fun N hN => by
    rw [intervalIntegral.integral_finsetSum (fun n _ => (hterm_cont n).intervalIntegrable _ _),
      Finset.mul_sum]
    simp_rw [hterm_int]
    have hmem : k - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k - 1)]
    · rw [if_pos (by omega)]
    · intro b _ hne; rw [if_neg (by omega)]
    · intro hnot; exact absurd hmem hnot
  have hlim_const : Tendsto (fun N : ℕ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ n ∈ Finset.range N, term n θ) atTop (𝓝 ((c * z ^ k).re)) :=
    tendsto_atTop_of_eventually_const (i₀ := k) hsum_eval
  have hval_1m : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖ = (c * z ^ k).re :=
    tendsto_nhds_unique (hlim_int.const_mul (2 * Real.pi)⁻¹) hlim_const

  have hrew : (fun θ : ℝ => mode θ * Real.log ‖z - circleMap 0 R_c θ‖) =
      fun θ : ℝ => mode θ * Real.log R_c + mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖ := by
    ext θ; rw [hsplit θ, mul_add]
  have hci_1 : IntervalIntegrable (fun θ : ℝ => mode θ * Real.log R_c) volume 0 (2 * Real.pi) :=
    (hmode_cont.mul continuous_const).intervalIntegrable _ _
  have hci_2 : IntervalIntegrable (fun θ : ℝ => mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖) volume 0 (2 * Real.pi) := by
    refine (hmode_cont.mul ?_).intervalIntegrable _ _
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    have hcm_ne : circleMap 0 R_c θ ≠ 0 := by
      rw [circleMap_zero]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hcm_norm : ‖circleMap 0 R_c θ‖ = R_c := by rw [norm_circleMap_zero, abs_of_pos hR]
    have h1m_ne : ‖1 - z / circleMap 0 R_c θ‖ ≠ 0 := by
      intro h0
      have hdiv : z / circleMap 0 R_c θ = 1 := sub_eq_zero.mp (norm_eq_zero.mp h0) |>.symm
      have : ‖z‖ / R_c = 1 := by
        have := congr_arg norm hdiv; rwa [norm_div, hcm_norm, norm_one] at this
      have : ‖z‖ = R_c := by rwa [div_eq_one_iff_eq hR.ne'] at this
      linarith
    have hnorm_c : ContinuousAt (fun x : ℝ => ‖1 - z / circleMap 0 R_c x‖) θ :=
      (continuousAt_const.sub (continuousAt_const.div (continuous_circleMap 0 R_c).continuousAt hcm_ne)).norm
    exact ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => ‖1 - z / circleMap 0 R_c x‖)
      (Real.continuousAt_log h1m_ne) hnorm_c
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ * Real.log ‖z - circleMap 0 R_c θ‖ = _
  rw [hrew, intervalIntegral.integral_add hci_1 hci_2, hconst_part, zero_add]
  exact hval_1m












set_option maxHeartbeats 3000000 in
theorem exists_realizing_perturbation {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    (P : Polynomial ℂ)
    (hP_int : ∫ z : ℂ, P.eval z ∂(toComplexMeasure
      (equilibMeasure (isCompact_polyHull hK)
        (((logCap_pos_iff hK).mp hcap).1.mono (subset_polyHull K)))) = 1) :
    let H := polyHull K
    let hH := isCompact_polyHull hK
    let hHne := ((logCap_pos_iff hK).mp hcap).1.mono (subset_polyHull K)
    let μC := toComplexMeasure (equilibMeasure hH hHne)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t * (C + 1) < 1 →
      ∃ ρ : ProbabilityMeasure K,
        (∀ᵐ z ∂(volume.restrict H),
          logPotential (toComplexMeasure ρ) z = logPotential μC z + t * (1 - P.eval z).re) ∧
        (∀ w ∈ Hᶜ,
          |logPotential (toComplexMeasure ρ) w - logPotential μC w| ≤
            t * (2 * C) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC) := by
  intro H hH hHne μC
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hpoly := equilibMeasure_polyHull_eq hK hcap
  have hcapH : 0 < logCap H := by rw [hpoly.2.2.2.1]; exact hcap
  let μ := equilibMeasure hH hHne

  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set r := max R 0 + 1
  have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_right R (0 : ℝ)]
  have hHr : H ⊆ ball (0 : ℂ) r := fun z hz => by
    have hzR : ‖z‖ ≤ R := by simpa using hHR hz
    rw [mem_ball_zero_iff]; dsimp [r]; linarith [le_max_left R (0 : ℝ)]
  set R_c := r + 1
  have hRc_pos : 0 < R_c := by dsimp [R_c]; linarith
  have hRc_gt : r < R_c := by dsimp [R_c]; linarith
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 R_c θ‖ = R_c := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hRc_pos]
  have hcm_compl : ∀ θ : ℝ, circleMap 0 R_c θ ∈ Hᶜ := fun θ hzH => by
    have : ‖circleMap 0 R_c θ‖ < r := by simpa using hHr hzH
    rw [hcm_norm] at this; linarith

  let Q : Polynomial ℂ := 1 - P
  let b : ℝ → ℝ := fun θ =>
    ∑ k ∈ Finset.Icc 1 Q.natDegree,
      (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re)
  have hb_cont : Continuous b :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))

  have hb_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ = 0 := by
    dsimp [b]
    have hci_k : ∀ k ∈ Finset.Icc 1 Q.natDegree, IntervalIntegrable
        (fun θ : ℝ => -2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re)
        volume 0 (2 * Real.pi) := fun k _ =>
      (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hci_k]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [intervalIntegral.integral_const_mul]
    have hci : IntervalIntegrable (fun θ : ℝ => Q.coeff k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
    have hre_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), (Q.coeff k * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re =
        (∫ x in (0 : ℝ)..(2 * Real.pi), Q.coeff k * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hci
    rw [hre_eq, intervalIntegral.integral_const_mul]
    have hcast : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ => Complex.exp ((((k : ℤ) : ℂ)) * (θ : ℂ) * Complex.I) := by ext θ; simp
    rw [hcast, integral_exp_int_mul_I (k : ℤ), if_neg (by omega : (k : ℤ) ≠ 0), mul_zero,
      Complex.zero_re, mul_zero]

  have hcont_log_z : ∀ z ∈ H, Continuous (fun θ : ℝ => Real.log ‖z - circleMap 0 R_c θ‖) := fun z hz =>
    continuous_iff_continuousAt.mpr fun θ => by
      have hne : ‖z - circleMap 0 R_c θ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
        hcm_compl θ (h ▸ hz))
      have hnorm : ContinuousAt (fun x : ℝ => ‖z - circleMap 0 R_c x‖) θ :=
        (continuousAt_const.sub (continuous_circleMap 0 R_c).continuousAt).norm
      exact ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => ‖z - circleMap 0 R_c x‖)
        (Real.continuousAt_log hne) hnorm
  have hlog_eval : ∀ z ∈ H,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ * Real.log ‖z - circleMap 0 R_c θ‖ =
        (Q.eval z - Q.coeff 0).re := by
    intro z hz
    have hz_lt : ‖z‖ < R_c := lt_trans (by simpa using hHr hz) hRc_gt
    have hrew : (fun θ : ℝ => b θ * Real.log ‖z - circleMap 0 R_c θ‖) =
        fun θ : ℝ => ∑ k ∈ Finset.Icc 1 Q.natDegree,
          (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
            Real.log ‖z - circleMap 0 R_c θ‖ := by
      ext θ; dsimp [b]; rw [Finset.sum_mul]
    have hcont_log := hcont_log_z z hz
    have hci_k : ∀ k ∈ Finset.Icc 1 Q.natDegree, IntervalIntegrable
        (fun θ : ℝ => (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
          Real.log ‖z - circleMap 0 R_c θ‖) volume 0 (2 * Real.pi) := fun k _ =>
      ((continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))).mul
        hcont_log).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_finsetSum hci_k, Finset.mul_sum]
    have hsum_k : ∑ k ∈ Finset.Icc 1 Q.natDegree,
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
            Real.log ‖z - circleMap 0 R_c θ‖ =
        ∑ k ∈ Finset.Icc 1 Q.natDegree, (Q.coeff k * z ^ k).re := by
      refine Finset.sum_congr rfl fun k hk =>
        integral_mode_log_norm_sub hRc_pos hz_lt (Finset.mem_Icc.mp hk).1 (Q.coeff k)
    rw [hsum_k]
    have hpoly_eq : Q.eval z - Q.coeff 0 = ∑ k ∈ Finset.Icc 1 Q.natDegree, Q.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, add_sub_cancel_right]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; refine ⟨j - 1, Finset.mem_range.mpr ?_, by have := (Finset.mem_Icc.mp hj).1; omega⟩
        have := Finset.mem_Icc.mp hj; omega
      · intro i _; rfl
    rw [hpoly_eq, Complex.re_sum]
  have hgreen_eval : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      b θ * greenFunc hH hcapH (circleMap 0 R_c θ) = -(Q.coeff 0).re := by
    have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
        unfold greenFunc
        exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
      exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
    have hrew : (fun θ : ℝ => b θ * greenFunc hH hcapH (circleMap 0 R_c θ)) =
        fun θ : ℝ => b θ * logPotential μC (circleMap 0 R_c θ) - b θ * Real.log (logCap H) := by
      ext θ; unfold greenFunc; ring
    have hcont_U : Continuous (fun θ : ℝ => logPotential μC (circleMap 0 R_c θ)) :=
      (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).comp_continuous
        (continuous_circleMap 0 R_c) hcm_compl
    have hci_U : IntervalIntegrable (fun θ : ℝ => b θ * logPotential μC (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) :=
      (hb_cont.mul hcont_U).intervalIntegrable _ _
    have hci_c : IntervalIntegrable (fun θ : ℝ => b θ * Real.log (logCap H)) volume 0 (2 * Real.pi) :=
      (hb_cont.mul continuous_const).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hci_U hci_c,
      intervalIntegral.integral_mul_const, hb_int0, zero_mul, sub_zero]

    have hprod_int : Integrable (fun p : ℝ × ℂ => b p.1 * Real.log ‖p.2 - circleMap 0 R_c p.1‖)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μC) := by
      have hcont_log2 : ContinuousOn (fun p : ℝ × ℂ => b p.1 * Real.log ‖p.2 - circleMap 0 R_c p.1‖)
          (Set.Icc 0 (2 * Real.pi) ×ˢ H) := by
        intro ⟨θ, t⟩ ⟨_, ht⟩
        have hne : ‖t - circleMap 0 R_c θ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
          hcm_compl θ (h ▸ ht))
        have hnorm_p : ContinuousAt (fun p : ℝ × ℂ => ‖p.2 - circleMap 0 R_c p.1‖) (θ, t) :=
          (continuousAt_snd.sub ((continuous_circleMap 0 R_c).continuousAt.comp continuousAt_fst)).norm
        have hlog_p : ContinuousAt (fun p : ℝ × ℂ => Real.log ‖p.2 - circleMap 0 R_c p.1‖) (θ, t) :=
          ContinuousAt.comp (g := Real.log) (f := fun p : ℝ × ℂ => ‖p.2 - circleMap 0 R_c p.1‖)
            (Real.continuousAt_log hne) hnorm_p
        exact ((hb_cont.continuousAt.comp continuousAt_fst).mul hlog_p).continuousWithinAt
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod hH).exists_bound_of_continuousOn hcont_log2
      have hmem_p : ∀ᵐ p : ℝ × ℂ ∂((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μC),
          p ∈ Set.Icc 0 (2 * Real.pi) ×ˢ H := by
        have h1 : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), θ ∈ Set.Icc 0 (2 * Real.pi) :=
          (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le, h.2⟩
        have h2 : ∀ᵐ t ∂μC, t ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed μ
        exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)
      refine Integrable.mono' (integrable_const M)
        ((hb_cont.measurable.comp measurable_fst).mul
          (Real.measurable_log.comp (measurable_snd.sub ((continuous_circleMap 0 R_c).measurable.comp measurable_fst)).norm)).aestronglyMeasurable
        (hmem_p.mono fun p hp => hM p hp)
    have hswap : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ * logPotential μC (circleMap 0 R_c θ) =
        ∫ t : ℂ, ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ * Real.log ‖t - circleMap 0 R_c θ‖) ∂μC := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      have h1 : ∫ θ in Set.Ioc 0 (2 * Real.pi), b θ * logPotential μC (circleMap 0 R_c θ) ∂volume =
          ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ t : ℂ, b θ * Real.log ‖t - circleMap 0 R_c θ‖ ∂μC ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        unfold logPotential
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_sub_rev]
      rw [h1, integral_integral_swap hprod_int, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le (by positivity)]
    rw [hswap]
    have hmem_μ : ∀ᵐ t ∂μC, t ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed μ
    rw [integral_congr_ae (hmem_μ.mono fun t ht => hlog_eval t ht)]
    have hQ_int : Integrable (fun t : ℂ => Q.eval t) μC := by
      obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn Q.continuous.continuousOn
      exact Integrable.mono' (integrable_const M) Q.continuous.aestronglyMeasurable (hmem_μ.mono fun t ht => hM t ht)
    have hQ_zero : ∫ t : ℂ, Q.eval t ∂μC = 0 := by
      have hP_i : Integrable (fun t : ℂ => P.eval t) μC := by
        obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn P.continuous.continuousOn
        exact Integrable.mono' (integrable_const M) P.continuous.aestronglyMeasurable (hmem_μ.mono fun t ht => hM t ht)
      have heq : (fun t : ℂ => Q.eval t) = fun t : ℂ => (1 : ℂ) - P.eval t := by ext t; simp [Q]
      rw [heq, integral_sub (integrable_const 1) hP_i, integral_const, probReal_univ, one_smul, hP_int, sub_self]
    have hsub_eq : (fun t : ℂ => (Q.eval t - Q.coeff 0).re) =
        fun t : ℂ => (Q.eval t).re - (Q.coeff 0).re := by ext t; simp
    have hQ_re_int : Integrable (fun t : ℂ => (Q.eval t).re) μC := Complex.reCLM.integrable_comp hQ_int
    have hre_comm : ∫ t : ℂ, (Q.eval t).re ∂μC = (∫ t : ℂ, Q.eval t ∂μC).re :=
      Complex.reCLM.integral_comp_comm hQ_int
    rw [hsub_eq, integral_sub hQ_re_int (integrable_const _),
      integral_const, probReal_univ, one_smul, hre_comm, hQ_zero, Complex.zero_re, zero_sub]
  have hfull_eval : ∀ z ∈ H,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        b θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) =
      (1 - P.eval z).re := by
    intro z hz
    have hcont_log := hcont_log_z z hz
    have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
        unfold greenFunc
        exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
      exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
    have hrew : (fun θ : ℝ => b θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) =
        fun θ : ℝ => b θ * Real.log ‖z - circleMap 0 R_c θ‖ - b θ * greenFunc hH hcapH (circleMap 0 R_c θ) := by
      ext θ; ring
    have hci_l : IntervalIntegrable (fun θ : ℝ => b θ * Real.log ‖z - circleMap 0 R_c θ‖) volume 0 (2 * Real.pi) :=
      (hb_cont.mul hcont_log).intervalIntegrable _ _
    have hci_g : IntervalIntegrable (fun θ : ℝ => b θ * greenFunc hH hcapH (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) :=
      (hb_cont.mul hcont_g).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hci_l hci_g, mul_sub, hlog_eval z hz, hgreen_eval]
    simp [Q]

  let b_pos : ℝ → ℝ := fun θ => max (b θ) 0
  let b_neg : ℝ → ℝ := fun θ => max (-b θ) 0
  have hb_pos_cont : Continuous b_pos := hb_cont.max continuous_const
  have hb_neg_cont : Continuous b_neg := hb_cont.neg.max continuous_const
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb_cont.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (b 0)) (hB 0 ⟨le_rfl, by positivity⟩)
  have hb_pos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), b_pos θ ≤ B := fun θ hθ =>
    max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB θ hθ)) hB_nn
  have hb_neg_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), b_neg θ ≤ B := fun θ hθ =>
    max_le ((neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hB θ hθ)) hB_nn
  have hb_split : ∀ θ : ℝ, b θ = b_pos θ - b_neg θ := fun θ => by
    dsimp [b_pos, b_neg]
    rcases le_total 0 (b θ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

  let mkFunc : (w_fn : ℝ → ℝ) → Continuous w_fn → (∀ θ, 0 ≤ w_fn θ) → (C_c(H, ℝ) →ₚ[ℝ] ℝ) :=
    fun w_fn hw_cont hw_nn =>
      { toFun := fun f => (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f.toContinuousMap (circleMap 0 R_c θ)
        map_add' := fun f₁ f₂ => by
          have hci : ∀ g : C(H, ℝ), IntervalIntegrable
              (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH g (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) := fun g =>
            (hw_cont.mul ((continuousOn_balayageIntegral hH hcapH g).comp_continuous
              (continuous_circleMap 0 R_c) hcm_compl)).intervalIntegrable _ _
          rw [← mul_add, ← intervalIntegral.integral_add (hci f₁.toContinuousMap) (hci f₂.toContinuousMap)]
          congr 1
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
          dsimp only [balayageIntegral]
          rw [dif_pos hwc, dif_pos hwc, dif_pos hwc]
          have hi1 : Integrable (fun x : H => f₁ x) (balayageMeasure hH hcapH hwc) :=
            f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun x : H => f₂ x) (balayageMeasure hH hcapH hwc) :=
            f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hadd : ∫ x : H, (f₁ + f₂).toContinuousMap x ∂(balayageMeasure hH hcapH hwc) =
              (∫ x : H, f₁.toContinuousMap x ∂(balayageMeasure hH hcapH hwc)) +
              (∫ x : H, f₂.toContinuousMap x ∂(balayageMeasure hH hcapH hwc)) := integral_add hi1 hi2
          rw [hadd, mul_add]
        map_smul' := fun a f => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hrew : (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH (a • f).toContinuousMap (circleMap 0 R_c θ)) =
              fun θ : ℝ => a * (w_fn θ * balayageIntegral hH hcapH f.toContinuousMap (circleMap 0 R_c θ)) := by
            ext θ
            have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
            dsimp only [balayageIntegral]
            rw [dif_pos hwc, dif_pos hwc]
            have : ∫ x : H, (a • f).toContinuousMap x ∂(balayageMeasure hH hcapH hwc) =
                a * ∫ x : H, f.toContinuousMap x ∂(balayageMeasure hH hcapH hwc) := by
              change ∫ x : H, a * f x ∂(balayageMeasure hH hcapH hwc) = _
              exact integral_const_mul a _
            rw [this]; ring
          rw [hrew, intervalIntegral.integral_const_mul]; ring
        monotone' := fun f₁ f₂ hle => by
          have hci : ∀ g : C(H, ℝ), IntervalIntegrable
              (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH g (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) := fun g =>
            (hw_cont.mul ((continuousOn_balayageIntegral hH hcapH g).comp_continuous
              (continuous_circleMap 0 R_c) hcm_compl)).intervalIntegrable _ _
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on (by positivity) (hci f₁.toContinuousMap)
              (hci f₂.toContinuousMap) fun θ _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (hw_nn θ)
          have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
          dsimp only [balayageIntegral]
          rw [dif_pos hwc, dif_pos hwc]
          have hi1 : Integrable (fun x : H => f₁ x) (balayageMeasure hH hcapH hwc) :=
            f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun x : H => f₂ x) (balayageMeasure hH hcapH hwc) :=
            f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          exact integral_mono hi1 hi2 (fun x => hle x) }
  let Λp := mkFunc b_pos hb_pos_cont (fun θ => le_max_right _ _)
  let Λm := mkFunc b_neg hb_neg_cont (fun θ => le_max_right _ _)
  let σp : Measure H := RealRMK.rieszMeasure Λp
  let σm : Measure H := RealRMK.rieszMeasure Λm
  have hfin_σp : IsFiniteMeasure σp := by
    constructor
    let oneC : C_c(H, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
    exact lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one Λp (f := oneC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top
  have hfin_σm : IsFiniteMeasure σm := by
    constructor
    let oneC : C_c(H, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
    exact lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one Λm (f := oneC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top
  have hσp_int : ∀ f : C(H, ℝ), ∫ x : H, f x ∂σp =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        b_pos θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ) := fun f =>
    RealRMK.integral_rieszMeasure Λp ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hσm_int : ∀ f : C(H, ℝ), ∫ x : H, f x ∂σm =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        b_neg θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ) := fun f =>
    RealRMK.integral_rieszMeasure Λm ⟨f, HasCompactSupport.of_compactSpace f⟩

  set C_H := ((R_c + r) / (R_c - r)) * B
  have hCH_nn : 0 ≤ C_H := mul_nonneg (div_nonneg (by positivity) (by linarith)) hB_nn
  have hdom : ∀ (σ : Measure H) [IsFiniteMeasure σ] (w_fn : ℝ → ℝ), Continuous w_fn →
      (∀ θ, 0 ≤ w_fn θ) → (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), w_fn θ ≤ B) →
      (∀ f : C(H, ℝ), ∫ x : H, f x ∂σ = (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)) →
      σ ≤ ENNReal.ofReal C_H • μ.toMeasure := by
    intro σ _ w_fn hw_cont hw_nn hw_le hσ_int
    have : IsFiniteMeasure (ENNReal.ofReal C_H • μ.toMeasure) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    refine measure_le_of_integral_le_continuous σ (ENNReal.ofReal C_H • μ.toMeasure) fun f hf => ?_
    rw [hσ_int f, integral_smul_measure, ENNReal.toReal_ofReal hCH_nn, smul_eq_mul]
    have hci : IntervalIntegrable (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ))
        volume 0 (2 * Real.pi) :=
      (hw_cont.mul ((continuousOn_balayageIntegral hH hcapH f).comp_continuous
        (continuous_circleMap 0 R_c) hcm_compl)).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hci
      intervalIntegrable_const (g := fun _ => C_H * ∫ x : H, f x ∂μ) fun θ hθ => ?_
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)
          ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (C_H * ∫ x : H, f x ∂μ)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = C_H * ∫ x : H, f x ∂μ := by field_simp [Real.pi_pos.ne']
    · have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
      have hgt : r < ‖circleMap 0 R_c θ‖ := by rw [hcm_norm]; exact hRc_gt
      have hhar : ∫ x : H, f x ∂(balayageMeasure hH hcapH hwc) ≤
          ((R_c + r) / (R_c - r)) * ∫ x : H, f x ∂μ :=
        (harnack_balayage hH hcapH hr_pos hHr hgt hf).trans_eq (by rw [hcm_norm])
      dsimp only [balayageIntegral]
      rw [dif_pos hwc]
      have h1 : 0 ≤ ∫ x : H, f x ∂(balayageMeasure hH hcapH hwc) := integral_nonneg hf
      calc w_fn θ * ∫ x : H, f x ∂(balayageMeasure hH hcapH hwc)
          ≤ B * (((R_c + r) / (R_c - r)) * ∫ x : H, f x ∂μ) :=
            mul_le_mul (hw_le θ hθ) hhar h1 hB_nn
        _ = C_H * ∫ x : H, f x ∂μ := by dsimp [C_H]; ring
  have hσp_le : σp ≤ ENNReal.ofReal C_H • μ.toMeasure :=
    hdom σp b_pos hb_pos_cont (fun _ => le_max_right _ _) hb_pos_le hσp_int
  have hσm_le : σm ≤ ENNReal.ofReal C_H • μ.toMeasure :=
    hdom σm b_neg hb_neg_cont (fun _ => le_max_right _ _) hb_neg_le hσm_int

  let σpC : Measure ℂ := σp.map ((↑) : H → ℂ)
  let σmC : Measure ℂ := σm.map ((↑) : H → ℂ)
  have hfin_σpC : IsFiniteMeasure σpC := Measure.isFiniteMeasure_map _ _
  have hfin_σmC : IsFiniteMeasure σmC := Measure.isFiniteMeasure_map _ _
  have hσpC_le : σpC ≤ ENNReal.ofReal C_H • μC := by
    refine Measure.le_iff.mpr fun s hs => ?_
    change σp.map ((↑) : H → ℂ) s ≤ ENNReal.ofReal C_H * μ.toMeasure.map ((↑) : H → ℂ) s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.map_apply continuous_subtype_val.measurable hs]
    exact hσp_le _
  have hσmC_le : σmC ≤ ENNReal.ofReal C_H • μC := by
    refine Measure.le_iff.mpr fun s hs => ?_
    change σm.map ((↑) : H → ℂ) s ≤ ENNReal.ofReal C_H * μ.toMeasure.map ((↑) : H → ℂ) s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.map_apply continuous_subtype_val.measurable hs]
    exact hσm_le _
  have hσpC_ac : σpC ≪ μC := Measure.AbsolutelyContinuous.mk fun s _ hs0 =>
    le_antisymm ((hσpC_le s).trans (by simp [hs0])) bot_le
  have hσmC_ac : σmC ≪ μC := Measure.AbsolutelyContinuous.mk fun s _ hs0 =>
    le_antisymm ((hσmC_le s).trans (by simp [hs0])) bot_le

  have hrn_le : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ ≤ ENNReal.ofReal C_H • μC → τ ≪ μC →
      ∀ᵐ z ∂μC, τ.rnDeriv μC z ≤ ENNReal.ofReal C_H := by
    intro τ _ hle hac
    rw [ae_iff]
    set A := {z : ℂ | ¬τ.rnDeriv μC z ≤ ENNReal.ofReal C_H}
    let A_k : ℕ → Set ℂ := fun k => {z : ℂ | ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) ≤ τ.rnDeriv μC z}
    have hsub : A ⊆ ⋃ k : ℕ, A_k k := by
      intro z hz
      have hlt : ENNReal.ofReal C_H < τ.rnDeriv μC z := not_le.mp hz
      rw [Set.mem_iUnion]
      by_cases htop : τ.rnDeriv μC z = ⊤
      · exact ⟨0, by simp [A_k, htop]⟩
      · have hlt_r : C_H < (τ.rnDeriv μC z).toReal := by
          have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hlt
          rwa [ENNReal.toReal_ofReal hCH_nn] at this
        obtain ⟨k, hk⟩ := exists_nat_gt ((τ.rnDeriv μC z).toReal - C_H)⁻¹
        refine ⟨k, ?_⟩
        show ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) ≤ τ.rnDeriv μC z
        have hpos : 0 < (τ.rnDeriv μC z).toReal - C_H := sub_pos.mpr hlt_r
        have hinv : ((k : ℝ) + 1)⁻¹ < (τ.rnDeriv μC z).toReal - C_H := by
          have hk1 : ((τ.rnDeriv μC z).toReal - C_H)⁻¹ < (k : ℝ) + 1 := by linarith
          exact (inv_lt_comm₀ hpos (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hk1
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have hAk_meas : MeasurableSet (A_k k) := measurableSet_le measurable_const (Measure.measurable_rnDeriv τ μC)
    by_contra hne0
    have hlt_c : ENNReal.ofReal C_H < ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
    have hstrict : ENNReal.ofReal C_H * μC (A_k k) < ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) * μC (A_k k) := by
      rw [mul_comm _ (μC (A_k k)), mul_comm _ (μC (A_k k))]
      exact ENNReal.mul_lt_mul_right hne0 (measure_ne_top μC _) hlt_c
    have hge : ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) * μC (A_k k) ≤ τ (A_k k) := by
      have hwd := congr_arg (fun m : Measure ℂ => m (A_k k)) (Measure.withDensity_rnDeriv_eq τ μC hac)
      rw [withDensity_apply _ hAk_meas] at hwd
      rw [← hwd]
      calc ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) * μC (A_k k)
          = ∫⁻ _z in A_k k, ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) ∂μC := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ z in A_k k, τ.rnDeriv μC z ∂μC :=
            setLIntegral_mono' hAk_meas fun z hz => hz
    have hle_k : τ (A_k k) ≤ ENNReal.ofReal C_H * μC (A_k k) := hle (A_k k)
    exact not_lt_of_ge (hge.trans hle_k) hstrict
  have hgp_ae := hrn_le σpC hσpC_le hσpC_ac
  have hgm_ae := hrn_le σmC hσmC_le hσmC_ac

  have hmass_eq : σpC Set.univ = σmC Set.univ := by
    have h1 : (σpC Set.univ).toReal = (σp Set.univ).toReal := by
      dsimp [σpC]; rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
    have h2 : (σmC Set.univ).toReal = (σm Set.univ).toReal := by
      dsimp [σmC]; rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
    have h3 : (σp Set.univ).toReal - (σm Set.univ).toReal = 0 := by
      let oneF : C(H, ℝ) := ⟨fun _ => 1, continuous_const⟩
      have hp := hσp_int oneF
      have hm := hσm_int oneF
      have hp_l : ∫ x : H, oneF x ∂σp = (σp Set.univ).toReal := by
        dsimp only [oneF, ContinuousMap.coe_mk]; rw [integral_const, Measure.real, smul_eq_mul, mul_one]
      have hm_l : ∫ x : H, oneF x ∂σm = (σm Set.univ).toReal := by
        dsimp only [oneF, ContinuousMap.coe_mk]; rw [integral_const, Measure.real, smul_eq_mul, mul_one]
      rw [hp_l] at hp
      rw [hm_l] at hm
      have hbal1 : ∀ θ : ℝ, balayageIntegral hH hcapH oneF (circleMap 0 R_c θ) = 1 := fun θ => by
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        dsimp only [balayageIntegral]; rw [dif_pos hwc]
        dsimp only [oneF, ContinuousMap.coe_mk]
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
      simp_rw [hbal1, mul_one] at hp hm
      rw [hp, hm, ← mul_sub, ← intervalIntegral.integral_sub (hb_pos_cont.intervalIntegrable _ _)
        (hb_neg_cont.intervalIntegrable _ _)]
      have : (fun θ : ℝ => b_pos θ - b_neg θ) = b := by ext θ; exact (hb_split θ).symm
      rw [this, hb_int0, mul_zero]
    have h4 : (σpC Set.univ).toReal = (σmC Set.univ).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h4

  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hsupp_μR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed μ)
  have hsupp_σpR : σpC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    le_antisymm ((hσpC_le _).trans (by simp [hsupp_μR])) bot_le
  have hsupp_σmR : σmC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    le_antisymm ((hσmC_le _).trans (by simp [hsupp_μR])) bot_le

  have hint_σ : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ ≤ ENNReal.ofReal C_H • μC →
      ∀ z : ℂ, Integrable (fun s : ℂ => Real.log ‖z - s‖) τ := by
    intro τ _ hle z
    have hμ_int := (frostman_ge_everywhere hH hcapH z).2.1
    refine ⟨(Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂τ
        ≤ ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(ENNReal.ofReal C_H • μC) := lintegral_mono' hle le_rfl
      _ = ENNReal.ofReal C_H * ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂μC := by
            rw [lintegral_smul_measure, smul_eq_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_int.2

  have hkern_σ : ∀ (σ : Measure H) [IsFiniteMeasure σ] (w_fn : ℝ → ℝ), Continuous w_fn →
      (∀ θ, 0 ≤ w_fn θ) →
      (∀ f : C(H, ℝ), ∫ x : H, f x ∂σ = (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)) →
      ∀ z ∈ H,
        ∫⁻ s : ℂ, logKernelENN D z s ∂(σ.map ((↑) : H → ℂ)) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (w_fn θ) *
                (∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) ∂volume := by
    intro σ _ w_fn hw_cont hw_nn hσ_int z hz
    have hfin_map : IsFiniteMeasure (σ.map ((↑) : H → ℂ)) := Measure.isFiniteMeasure_map _ _
    have hsupp_map : (σ.map ((↑) : H → ℂ)) (closedBall (0 : ℂ) R)ᶜ = 0 := by
      rw [Measure.map_apply continuous_subtype_val.measurable isClosed_closedBall.isOpen_compl.measurableSet]
      have : ((↑) : H → ℂ) ⁻¹' (closedBall (0 : ℂ) R)ᶜ = ∅ := by
        ext ⟨x, hx⟩; simp [hHR hx]
      rw [this, measure_empty]
    have hsup_gen : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ (closedBall (0 : ℂ) R)ᶜ = 0 →
        ∫⁻ s : ℂ, logKernelENN D z s ∂τ =
          ⨆ n : ℕ, ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂τ) := by
      intro τ _ hsupp_τ
      have hmem : ∀ᵐ s ∂τ, s ∈ closedBall (0 : ℂ) R := by rw [ae_iff]; exact hsupp_τ
      have htrunc_nn : ∀ n : ℕ, ∀ᵐ s ∂τ, 0 ≤ logKernelTrunc D (n : ℝ) z s := fun n =>
        hmem.mono fun s hs => by
          unfold logKernelTrunc; split_ifs with heq
          · exact Nat.cast_nonneg n
          · refine le_min ?_ (Nat.cast_nonneg n)
            have hpos : 0 < ‖z - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
            have hzR : ‖z‖ ≤ R := by simpa using hHR hz
            have hsR : ‖s‖ ≤ R := by simpa using hs
            have hleD : ‖z - s‖ ≤ D := (norm_sub_le z s).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
            linarith [Real.log_le_log hpos hleD]
      have hpt : ∀ᵐ s ∂τ, logKernelENN D z s = ⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z s) :=
        hmem.mono fun s _ => by
          unfold logKernelENN logKernelTrunc; split_ifs with heq
          · refine (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).symm
            obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
            refine le_trans ?_ (le_iSup (fun n : ℕ => ENNReal.ofReal (n : ℝ)) N)
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal hN
          · refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
            obtain ⟨N, hN⟩ := exists_nat_ge (Real.log D - Real.log ‖z - s‖)
            exact le_iSup_of_le N (by rw [min_eq_left hN])
      have hmono : Monotone (fun (n : ℕ) (s : ℂ) => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z s)) := by
        intro m n hmn s
        refine ENNReal.ofReal_le_ofReal ?_
        unfold logKernelTrunc; split_ifs
        · exact Nat.cast_le.mpr hmn
        · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
      have hmeas : ∀ n : ℕ, Measurable (fun s : ℂ => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z s)) :=
        fun n => ENNReal.measurable_ofReal.comp
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).measurable
      rw [lintegral_congr_ae hpt, lintegral_iSup hmeas hmono]
      congr 1; ext n
      have hcont_n : Continuous (fun s : ℂ => logKernelTrunc D (n : ℝ) z s) :=
        (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_n.continuousOn
      have hint_n : Integrable (fun s : ℂ => logKernelTrunc D (n : ℝ) z s) τ :=
        Integrable.mono' (integrable_const M) hcont_n.aestronglyMeasurable (hmem.mono fun s hs => hM s hs)
      exact (ofReal_integral_eq_lintegral_ofReal hint_n (htrunc_nn n)).symm
    rw [hsup_gen (σ.map ((↑) : H → ℂ)) hsupp_map]
    have hstep_n : ∀ n : ℕ,
        ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂(σ.map ((↑) : H → ℂ))) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (w_fn θ) *
                ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
                  ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) ∂volume := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_subtype_val)⟩
      have hmap_σ : ∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂(σ.map ((↑) : H → ℂ)) = ∫ x : H, g_n x ∂σ :=
        integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hmap_ν : ∀ θ : ℝ,
          ∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) =
            balayageIntegral hH hcapH g_n (circleMap 0 R_c θ) := fun θ => by
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        dsimp only [balayageIntegral]
        rw [dif_pos hwc]
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      rw [hmap_σ, hσ_int g_n, intervalIntegral.integral_of_le (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcont_θ : Continuous (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH g_n (circleMap 0 R_c θ)) :=
        hw_cont.mul ((continuousOn_balayageIntegral hH hcapH g_n).comp_continuous
          (continuous_circleMap 0 R_c) hcm_compl)
      have hnn_θ : ∀ θ : ℝ, 0 ≤ w_fn θ * balayageIntegral hH hcapH g_n (circleMap 0 R_c θ) := fun θ => by
        refine mul_nonneg (hw_nn θ) ?_
        rw [← hmap_ν θ]
        refine integral_nonneg_of_ae ?_
        have hmem : ∀ᵐ s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))), s ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]
          exact measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        filter_upwards [hmem] with s hs
        dsimp only [Pi.zero_apply]
        unfold logKernelTrunc; split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          have hpos : 0 < ‖z - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
          have hzR : ‖z‖ ≤ R := by simpa using hHR hz
          have hsR : ‖s‖ ≤ R := by simpa using hs
          have hleD : ‖z - s‖ ≤ D := (norm_sub_le z s).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
          linarith [Real.log_le_log hpos hleD]
      rw [ofReal_integral_eq_lintegral_ofReal hcont_θ.integrableOn_Ioc (Filter.Eventually.of_forall hnn_θ)]
      congr 1; ext θ
      rw [ENNReal.ofReal_mul (hw_nn θ), hmap_ν θ]
    simp_rw [hstep_n]
    rw [← ENNReal.mul_iSup]
    congr 1
    have hmeas_θ : ∀ n : ℕ, Measurable (fun θ : ℝ => ENNReal.ofReal (w_fn θ) *
        ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
          ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))))) := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_subtype_val)⟩
      have hrew : (fun θ : ℝ => ∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
            ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) =
          fun θ : ℝ => balayageIntegral hH hcapH g_n (circleMap 0 R_c θ) := by
        ext θ
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        dsimp only [balayageIntegral]
        rw [dif_pos hwc]
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hrew' : (fun θ : ℝ => ENNReal.ofReal (w_fn θ) *
            ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
              ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))))) =
          fun θ : ℝ => ENNReal.ofReal (w_fn θ) *
            ENNReal.ofReal (balayageIntegral hH hcapH g_n (circleMap 0 R_c θ)) := by
        ext θ; congr 2; exact congr_fun hrew θ
      rw [hrew']
      exact (ENNReal.measurable_ofReal.comp hw_cont.measurable).mul
        (ENNReal.measurable_ofReal.comp
          ((continuousOn_balayageIntegral hH hcapH g_n).comp_continuous
            (continuous_circleMap 0 R_c) hcm_compl).measurable)
    have hmono_θ : Monotone (fun (n : ℕ) (θ : ℝ) => ENNReal.ofReal (w_fn θ) *
        ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
          ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))))) := by
      intro m n hmn θ
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
      have hint_k : ∀ k : ℕ, Integrable (fun s : ℂ => logKernelTrunc D (k : ℝ) z s)
          (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) := fun k => by
        have hcont_k : Continuous (fun s : ℂ => logKernelTrunc D (k : ℝ) z s) :=
          (continuous_logKernelTrunc D (k : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_k.continuousOn
        have hmem : ∀ᵐ s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))), s ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]
          exact measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        exact Integrable.mono' (integrable_const M) hcont_k.aestronglyMeasurable (hmem.mono fun s hs => hM s hs)
      refine integral_mono (hint_k m) (hint_k n) fun s => ?_
      unfold logKernelTrunc; split_ifs
      · exact Nat.cast_le.mpr hmn
      · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    rw [← lintegral_iSup hmeas_θ hmono_θ]
    congr 1; ext θ
    rw [← ENNReal.mul_iSup]
    congr 1
    exact (hsup_gen _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
      (toComplexMeasure_compl_eq_zero hH.isClosed _))).symm


  have hae_z_θ : ∀ᵐ z ∂(volume.restrict H),
      ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
        logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) z =
          Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ) := by
    have hmeas_U_pair : Measurable (fun p : ℝ × ℂ =>
        logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))) p.2) := by

      have hlim_tr : ∀ p : ℝ × ℂ,
          Tendsto (fun n : ℕ => ∫ s : ℂ, (if p.2 = s then -(n : ℝ) else max (-(n : ℝ)) (Real.log ‖p.2 - s‖))
            ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))))
            atTop (𝓝 (logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))) p.2)) := by
        intro ⟨θ, z⟩
        set νθ := toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))
        have hsupp_ν : νθ (closedBall (0 : ℂ) R)ᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        have hInt : Integrable (fun s : ℂ => Real.log ‖z - s‖) νθ := by
          by_cases hzw : z = circleMap 0 R_c θ
          · subst hzw
            have hcont : ContinuousOn (fun s : ℂ => Real.log ‖circleMap 0 R_c θ - s‖) H := fun s hs => by
              have hne : ‖circleMap 0 R_c θ - s‖ ≠ 0 :=
                norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hcm_compl θ (h ▸ hs))
              have hnorm_s : ContinuousAt (fun x : ℂ => ‖circleMap 0 R_c θ - x‖) s :=
                (continuousAt_const.sub continuousAt_id).norm
              exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ‖circleMap 0 R_c θ - x‖)
                (Real.continuousAt_log hne) hnorm_s).continuousWithinAt
            obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn hcont
            have hmem : ∀ᵐ s ∂νθ, s ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed _
            exact Integrable.mono' (integrable_const M)
              (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable
              (hmem.mono fun s hs => hM s hs)
          · exact (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).2.1
        have hsing : νθ {z} = 0 := by
          by_cases hzw : z = circleMap 0 R_c θ
          · subst hzw
            exact measure_mono_null (Set.singleton_subset_iff.mpr (hcm_compl θ))
              (toComplexMeasure_compl_eq_zero hH.isClosed _)
          · exact (integrable_and_eq_of_logPotentialEReal_ne_bot νθ hsupp_ν
              (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).1).2.1
        have hae_ne : ∀ᵐ s ∂νθ, z ≠ s := by
          rw [ae_iff]; have : {s : ℂ | ¬z ≠ s} = {z} := by ext s; simp [eq_comm]
          rwa [this]
        refine tendsto_integral_of_dominated_convergence (fun s => |Real.log ‖z - s‖| + 1)
          (fun n => (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id)
            measurable_const (measurable_const.max (Real.measurable_log.comp
              (measurable_const.sub measurable_id).norm))).aestronglyMeasurable)
          (hInt.abs.add (integrable_const 1))
          (fun n => hae_ne.mono fun s hs => ?_)
          (hae_ne.mono fun s hs => ?_)
        · rw [if_neg hs, Real.norm_eq_abs, abs_le]
          rcases le_total (-(n : ℝ)) (Real.log ‖z - s‖) with h | h
          · rw [max_eq_right h]; constructor <;> linarith [neg_abs_le (Real.log ‖z - s‖), le_abs_self (Real.log ‖z - s‖)]
          · rw [max_eq_left h]
            have hnn : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
            constructor <;> linarith [neg_abs_le (Real.log ‖z - s‖), le_abs_self (Real.log ‖z - s‖)]
        · obtain ⟨N, hN⟩ := exists_nat_ge (-Real.log ‖z - s‖)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          rw [if_neg hs]
          exact max_eq_right (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)
      refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr hlim_tr)

      refine Continuous.measurable ?_
      rw [continuous_iff_continuousAt]
      rintro ⟨θ₁, z₁⟩
      rw [Metric.continuousAt_iff]
      intro ε hε
      let h_fn : ℂ × H → ℝ := fun q => if q.1 = q.2.1 then -(n : ℝ) else max (-(n : ℝ)) (Real.log ‖q.1 - q.2.1‖)
      have hh_cont : Continuous h_fn := by
        rw [continuous_iff_continuousAt]
        rintro ⟨z₀, x₀⟩
        by_cases hzx : z₀ = x₀.1
        · subst hzx
          have hball : ∀ q : ℂ × H, ‖q.1 - q.2.1‖ < Real.exp (-(n : ℝ)) → h_fn q = -(n : ℝ) := fun q hq => by
            dsimp [h_fn]
            split_ifs with h0
            · rfl
            · have hpos : 0 < ‖q.1 - q.2.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
              have hlog := Real.log_lt_log hpos hq
              rw [Real.log_exp] at hlog
              exact max_eq_left hlog.le
          have hev : h_fn =ᶠ[𝓝 (x₀.1, x₀)] fun _ => -(n : ℝ) := by
            have hopen : IsOpen {q : ℂ × H | ‖q.1 - q.2.1‖ < Real.exp (-(n : ℝ))} :=
              isOpen_lt (continuous_fst.sub (continuous_subtype_val.comp continuous_snd)).norm continuous_const
            have hmem : (x₀.1, x₀) ∈ {q : ℂ × H | ‖q.1 - q.2.1‖ < Real.exp (-(n : ℝ))} := by
              simp [Real.exp_pos]
            filter_upwards [hopen.mem_nhds hmem] with q hq
            exact hball q hq
          exact continuousAt_const.congr hev.symm
        · have hne : ‖z₀ - x₀.1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx)
          have hopen : IsOpen {q : ℂ × H | q.1 ≠ q.2.1} :=
            isOpen_ne_fun continuous_fst (continuous_subtype_val.comp continuous_snd)
          have hev : h_fn =ᶠ[𝓝 (z₀, x₀)] fun q : ℂ × H => max (-(n : ℝ)) (Real.log ‖q.1 - q.2.1‖) := by
            filter_upwards [hopen.mem_nhds hzx] with q hq
            dsimp [h_fn]; rw [if_neg hq]
          have hnorm_q : ContinuousAt (fun q : ℂ × H => ‖q.1 - q.2.1‖) (z₀, x₀) :=
            (continuousAt_fst.sub (continuous_subtype_val.continuousAt.comp continuousAt_snd)).norm
          have hlog_q : ContinuousAt (fun q : ℂ × H => Real.log ‖q.1 - q.2.1‖) (z₀, x₀) :=
            ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × H => ‖q.1 - q.2.1‖)
              (Real.continuousAt_log hne) hnorm_q
          exact ContinuousAt.congr (continuousAt_const.max hlog_q) hev.symm
      have hunif : ∃ δ₁ > 0, ∀ z : ℂ, dist z z₁ < δ₁ → ∀ x : H, |h_fn (z, x) - h_fn (z₁, x)| < ε / 2 := by
        have huc := ((isCompact_closedBall z₁ 1).prod isCompact_univ).uniformContinuousOn_of_continuous hh_cont.continuousOn
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity) with ⟨δ₁, hδ₁, hδ₁_u⟩
        refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun z hz x => ?_⟩
        have hz_cb : z ∈ closedBall z₁ 1 := by
          rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hz (min_le_right _ _)).le
        have hdp : dist (z, x) (z₁, x) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact lt_of_lt_of_le hz (min_le_left _ _)
        simpa [Real.dist_eq] using hδ₁_u (z, x) ⟨hz_cb, trivial⟩ (z₁, x) ⟨mem_closedBall_self zero_le_one, trivial⟩ hdp
      rcases hunif with ⟨δ₁, hδ₁, hδ₁_bd⟩
      let g₁ : C(H, ℝ) := ⟨fun x => h_fn (z₁, x), hh_cont.comp (continuous_const.prodMk continuous_id)⟩
      have hθ_cont : Continuous (fun θ : ℝ => balayageIntegral hH hcapH g₁ (circleMap 0 R_c θ)) :=
        (continuousOn_balayageIntegral hH hcapH g₁).comp_continuous (continuous_circleMap 0 R_c) hcm_compl
      rcases Metric.continuousAt_iff.mp (hθ_cont.continuousAt (x := θ₁)) (ε / 2) (by positivity) with ⟨δ₂, hδ₂, hδ₂_bd⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨θ, z⟩ hp => ?_⟩
      have hθ_d : dist θ θ₁ < δ₂ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_right _ _))
      have hz_d : dist z z₁ < δ₁ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_left _ _))
      have hmap_eq : ∀ (θ' : ℝ) (z' : ℂ),
          ∫ s : ℂ, (if z' = s then -(n : ℝ) else max (-(n : ℝ)) (Real.log ‖z' - s‖))
            ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ'))) =
          ∫ x : H, h_fn (z', x) ∂(balayageMeasure hH hcapH (hcm_compl θ')) := fun θ' z' => by
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
            (measurable_const.max (Real.measurable_log.comp (measurable_const.sub measurable_id).norm))).aestronglyMeasurable
      rw [Real.dist_eq, hmap_eq θ z, hmap_eq θ₁ z₁]
      have hi_z : Integrable (fun x : H => h_fn (z, x)) (balayageMeasure hH hcapH (hcm_compl θ)) :=
        (hh_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_z₁ : Integrable (fun x : H => h_fn (z₁, x)) (balayageMeasure hH hcapH (hcm_compl θ)) :=
        g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpart1 : |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
          (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ)))| ≤ ε / 2 := by
        rw [← integral_sub hi_z hi_z₁, ← Real.norm_eq_abs]
        calc ‖∫ x : H, (h_fn (z, x) - h_fn (z₁, x)) ∂(balayageMeasure hH hcapH (hcm_compl θ))‖
            ≤ ∫ _x : H, (ε / 2) ∂(balayageMeasure hH hcapH (hcm_compl θ)) :=
              norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs]; exact (hδ₁_bd z hz_d x).le)
          _ = ε / 2 := by simp
      have hpart2 : |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
          (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ₁)))| < ε / 2 := by
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        have hwc₁ : circleMap 0 R_c θ₁ ∈ (polyHull K)ᶜ := hcm_compl θ₁
        have h2 := hδ₂_bd hθ_d
        dsimp only [balayageIntegral] at h2
        rw [dif_pos hwc, dif_pos hwc₁, Real.dist_eq] at h2
        exact h2
      calc |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
            (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ₁)))|
          ≤ |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
              (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ)))| +
            |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
              (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ₁)))| := abs_sub_le _ _ _
        _ < ε := by linarith
    have hmeas_rhs : Measurable (fun p : ℝ × ℂ =>
        Real.log ‖p.2 - circleMap 0 R_c p.1‖ - greenFunc hH hcapH (circleMap 0 R_c p.1)) := by
      have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
        have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
          unfold greenFunc
          exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
        exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
      exact (Real.measurable_log.comp (measurable_snd.sub ((continuous_circleMap 0 R_c).measurable.comp measurable_fst)).norm).sub
        (hcont_g.measurable.comp measurable_fst)
    let Bad : Set (ℝ × ℂ) := {p | logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))) p.2 ≠
        Real.log ‖p.2 - circleMap 0 R_c p.1‖ - greenFunc hH hcapH (circleMap 0 R_c p.1)}
    have hBad_meas : MeasurableSet Bad := (measurableSet_eq_fun hmeas_U_pair hmeas_rhs).compl
    have hBad_zero : ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict H)) Bad = 0 := by
      rw [Measure.prod_apply hBad_meas]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad_meas) |>.mpr ?_
      refine Filter.Eventually.of_forall fun θ => ?_
      exact ae_iff.mp (balayage_potential_ae_eq_volume hH hcapH (hcm_compl θ))
    have hBad_swap : ((volume.restrict H).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) (Prod.swap ⁻¹' Bad) = 0 := by
      rw [← Measure.map_apply measurable_swap hBad_meas, Measure.prod_swap, hBad_zero]
    have hBad_swap_ae : ∀ᵐ q : ℂ × ℝ ∂((volume.restrict H).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))),
        q ∉ Prod.swap ⁻¹' Bad := by
      rw [ae_iff]
      have hset : {q : ℂ × ℝ | ¬q ∉ Prod.swap ⁻¹' Bad} = Prod.swap ⁻¹' Bad := by ext q; simp
      rw [hset]
      exact hBad_swap
    have hswap := Measure.ae_ae_of_ae_prod hBad_swap_ae
    filter_upwards [hswap] with z hz
    filter_upwards [hz] with θ hθ
    exact not_not.mp hθ

  have hpot_diff_ae : ∀ᵐ z ∂(volume.restrict H),
      logPotential σpC z - logPotential σmC z = (1 - P.eval z).re := by
    have hσ_pot_eval : ∀ (σ : Measure H) [IsFiniteMeasure σ] (w_fn : ℝ → ℝ), Continuous w_fn →
        (∀ θ, 0 ≤ w_fn θ) →
        (∀ f : C(H, ℝ), ∫ x : H, f x ∂σ = (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)) →
        σ.map ((↑) : H → ℂ) ≤ ENNReal.ofReal C_H • μC →
        ∀ z ∈ H,
          (∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
            logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) z =
              Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) →
          logPotential (σ.map ((↑) : H → ℂ)) z =
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      intro σ _ w_fn hw_cont hw_nn hσ_int hle z hz hae_θ
      have hfin_map : IsFiniteMeasure (σ.map ((↑) : H → ℂ)) := Measure.isFiniteMeasure_map _ _
      have hsupp_map : (σ.map ((↑) : H → ℂ)) (closedBall (0 : ℂ) R)ᶜ = 0 :=
        le_antisymm ((hle _).trans (by simp [hsupp_μR])) bot_le
      have hint_z := hint_σ (σ.map ((↑) : H → ℂ)) hle z
      have hnb_z : logPotentialEReal (σ.map ((↑) : H → ℂ)) z ≠ ⊥ := by
        rw [logPotentialEReal_ne_bot_iff _ hsupp_map z]
        have hsing : (σ.map ((↑) : H → ℂ)) {z} = 0 := by
          have hμ_sing : μC {z} = 0 :=
            (integrable_and_eq_of_logPotentialEReal_ne_bot μC hsupp_μR
              (frostman_ge_everywhere hH hcapH z).1).2.1
          exact le_antisymm ((hle {z}).trans (by simp [hμ_sing])) bot_le
        have hae_ne : ∀ᵐ s ∂(σ.map ((↑) : H → ℂ)), z ≠ s := by
          rw [ae_iff]; have : {s : ℂ | ¬z ≠ s} = {z} := by ext s; simp [eq_comm]
          rwa [this]
        have hle_inv : ∫⁻ s : ℂ, logInvPosENN z s ∂(σ.map ((↑) : H → ℂ)) ≤
            ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(σ.map ((↑) : H → ℂ)) := by
          refine lintegral_mono_ae (hae_ne.mono fun s hs => ?_)
          simp only [logInvPosENN, hs, ↓reduceIte, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))
        exact ne_of_lt (lt_of_le_of_lt hle_inv hint_z.2)
      have hzR : ‖z‖ ≤ R := by simpa using hHR hz
      have hrep := logPotentialEReal_eq_sub_lintegral_logKernelENN (σ.map ((↑) : H → ℂ)) hsupp_map (M := R) hzR
      simp only [max_self] at hrep
      have heq_z := (integrable_and_eq_of_logPotentialEReal_ne_bot _ hsupp_map hnb_z).2.2
      rw [heq_z] at hrep
      set Kval := ∫⁻ s : ℂ, logKernelENN D z s ∂(σ.map ((↑) : H → ℂ))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_ennreal_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hrep
        exact EReal.coe_ne_bot _ hrep
      rw [ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep

      have hK_eq := hkern_σ σ w_fn hw_cont hw_nn hσ_int z hz
      have hK_θ_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          ENNReal.ofReal (w_fn θ) *
            (∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) =
          ENNReal.ofReal (w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)))) := by
        filter_upwards [hae_θ] with θ hθ
        have hsupp_θ : toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)) (closedBall (0 : ℂ) R)ᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        have hzw : z ≠ circleMap 0 R_c θ := fun h => hcm_compl θ (h ▸ hz)
        have hnb_θ := (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).1
        have hrep_θ := logPotentialEReal_eq_sub_lintegral_logKernelENN
          (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) hsupp_θ (M := R) hzR
        simp only [max_self, measure_univ, ENNReal.toReal_one, one_mul] at hrep_θ
        rw [(integrable_and_eq_of_logPotentialEReal_ne_bot _ hsupp_θ hnb_θ).2.2, hθ] at hrep_θ
        set Kθ := ∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))
        have hKθ_nt : Kθ ≠ ⊤ := by
          intro htop
          rw [htop, EReal.coe_ennreal_top] at hrep_θ
          have hbot : (↑(Real.log (2 * max R 1)) : EReal) - ⊤ = ⊥ := by
            rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
          rw [hbot] at hrep_θ
          exact EReal.coe_ne_bot _ hrep_θ
        rw [ereal_coe_ennreal_eq_toReal hKθ_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep_θ
        have hKθ_val : Kθ.toReal = Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          linarith
        rw [← ENNReal.ofReal_toReal hKθ_nt, hKθ_val, ← ENNReal.ofReal_mul (hw_nn θ)]
      rw [lintegral_congr_ae hK_θ_ae] at hK_eq
      have hcont_fn : Continuous (fun θ : ℝ =>
          w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)))) := by
        have hcont_log := hcont_log_z z hz
        have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
            unfold greenFunc
            exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
          exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
        exact hw_cont.mul (continuous_const.sub (hcont_log.sub hcont_g))
      have hnn_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          0 ≤ w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) := by
        filter_upwards [hae_θ] with θ hθ
        refine mul_nonneg (hw_nn θ) ?_
        have hsupp_θ : toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)) (closedBall (0 : ℂ) R)ᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        have hzw : z ≠ circleMap 0 R_c θ := fun h => hcm_compl θ (h ▸ hz)
        have hnb_θ := (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).1
        have hrep_θ := logPotentialEReal_eq_sub_lintegral_logKernelENN
          (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) hsupp_θ (M := R) hzR
        simp only [max_self, measure_univ, ENNReal.toReal_one, one_mul] at hrep_θ
        rw [(integrable_and_eq_of_logPotentialEReal_ne_bot _ hsupp_θ hnb_θ).2.2, hθ] at hrep_θ
        set Kθ := ∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))
        have hKθ_nt : Kθ ≠ ⊤ := by
          intro htop
          rw [htop, EReal.coe_ennreal_top] at hrep_θ
          have hbot : (↑(Real.log (2 * max R 1)) : EReal) - ⊤ = ⊥ := by
            rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
          rw [hbot] at hrep_θ
          exact EReal.coe_ne_bot _ hrep_θ
        rw [ereal_coe_ennreal_eq_toReal hKθ_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep_θ
        linarith [ENNReal.toReal_nonneg (a := Kθ)]
      rw [← ofReal_integral_eq_lintegral_ofReal hcont_fn.integrableOn_Ioc hnn_ae,
        ← ENNReal.ofReal_mul (by positivity)] at hK_eq
      have hK_toReal : Kval.toReal = (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) := by
        have hnn_int : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi),
            w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) ∂volume :=
          mul_nonneg (by positivity) (integral_nonneg_of_ae hnn_ae)
        have htr := congr_arg ENNReal.toReal hK_eq
        rw [ENNReal.toReal_ofReal hnn_int] at htr
        rw [htr, intervalIntegral.integral_of_le (by positivity)]

      have hmass_val : ((σ.map ((↑) : H → ℂ)) Set.univ).toReal =
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ := by
        rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
        let oneF : C(H, ℝ) := ⟨fun _ => 1, continuous_const⟩
        have h1 := hσ_int oneF
        have h1_l : ∫ x : H, oneF x ∂σ = (σ Set.univ).toReal := by
          dsimp only [oneF, ContinuousMap.coe_mk]; rw [integral_const, Measure.real, smul_eq_mul, mul_one]
        rw [h1_l] at h1
        have hbal1 : ∀ θ : ℝ, balayageIntegral hH hcapH oneF (circleMap 0 R_c θ) = 1 := fun θ => by
          have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
          dsimp only [balayageIntegral]; rw [dif_pos hwc]
          dsimp only [oneF, ContinuousMap.coe_mk]
          rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
        simp_rw [hbal1, mul_one] at h1
        exact h1
      have hcont_sub : Continuous (fun θ : ℝ =>
          w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) := by
        have hcont_log := hcont_log_z z hz
        have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
            unfold greenFunc
            exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
          exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
        exact hw_cont.mul (hcont_log.sub hcont_g)
      have hsplit_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ) * Real.log D -
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
        have hrew : (fun θ : ℝ => w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)))) =
            fun θ : ℝ => w_fn θ * Real.log D - w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          ext θ; ring
        have hi1 : IntervalIntegrable (fun θ : ℝ => w_fn θ * Real.log D) volume 0 (2 * Real.pi) :=
          (hw_cont.mul continuous_const).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun θ : ℝ =>
            w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) volume 0 (2 * Real.pi) :=
          hcont_sub.intervalIntegrable _ _
        rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const]
      rw [hrep, hK_toReal, hsplit_int, hmass_val]
      ring
    filter_upwards [ae_restrict_mem hH.measurableSet, hae_z_θ] with z hz hae_θ
    rw [hσ_pot_eval σp b_pos hb_pos_cont (fun _ => le_max_right _ _) hσp_int hσpC_le z hz hae_θ,
      hσ_pot_eval σm b_neg hb_neg_cont (fun _ => le_max_right _ _) hσm_int hσmC_le z hz hae_θ,
      ← mul_sub]
    have hcont_sub : Continuous (fun θ : ℝ =>
        Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      have hcont_log := hcont_log_z z hz
      have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
        have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
          unfold greenFunc
          exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
        exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
      exact hcont_log.sub hcont_g
    have hi_p : IntervalIntegrable (fun θ : ℝ =>
        b_pos θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) volume 0 (2 * Real.pi) :=
      (hb_pos_cont.mul hcont_sub).intervalIntegrable _ _
    have hi_m : IntervalIntegrable (fun θ : ℝ =>
        b_neg θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) volume 0 (2 * Real.pi) :=
      (hb_neg_cont.mul hcont_sub).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi_p hi_m]
    have hrew : (fun θ : ℝ =>
        b_pos θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) -
        b_neg θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) =
        fun θ : ℝ => b θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      ext θ; rw [hb_split θ]; ring
    rw [hrew]
    exact hfull_eval z hz

  refine ⟨C_H, hCH_nn, fun t ht_pos ht_lt => ?_⟩
  let gp : ℂ → ℝ := fun z => (σpC.rnDeriv μC z).toReal
  let gm : ℂ → ℝ := fun z => (σmC.rnDeriv μC z).toReal
  have hgp_meas : Measurable gp := (Measure.measurable_rnDeriv σpC μC).ennreal_toReal
  have hgm_meas : Measurable gm := (Measure.measurable_rnDeriv σmC μC).ennreal_toReal
  have hσpC_wd : μC.withDensity (fun z => ENNReal.ofReal (gp z)) = σpC := by
    have h1 := Measure.withDensity_rnDeriv_eq σpC μC hσpC_ac
    rw [← h1]
    refine withDensity_congr_ae ?_
    filter_upwards [hgp_ae] with z hz
    have hnt : σpC.rnDeriv μC z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hz ENNReal.ofReal_lt_top)
    exact ENNReal.ofReal_toReal hnt
  have hσmC_wd : μC.withDensity (fun z => ENNReal.ofReal (gm z)) = σmC := by
    have h1 := Measure.withDensity_rnDeriv_eq σmC μC hσmC_ac
    rw [← h1]
    refine withDensity_congr_ae ?_
    filter_upwards [hgm_ae] with z hz
    have hnt : σmC.rnDeriv μC z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hz ENNReal.ofReal_lt_top)
    exact ENNReal.ofReal_toReal hnt
  have hg_bounds : ∀ᵐ z ∂μC, 0 ≤ gp z ∧ gp z ≤ C_H ∧ 0 ≤ gm z ∧ gm z ≤ C_H := by
    filter_upwards [hgp_ae, hgm_ae] with z hzp hzm
    refine ⟨ENNReal.toReal_nonneg, ?_, ENNReal.toReal_nonneg, ?_⟩
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hzp).trans_eq (ENNReal.toReal_ofReal hCH_nn)
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hzm).trans_eq (ENNReal.toReal_ofReal hCH_nn)
  let dens : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (max 0 (1 + t * (gp z - gm z)))
  have hdens_meas : Measurable dens :=
    ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_const.add (measurable_const.mul (hgp_meas.sub hgm_meas))))
  let ρC : Measure ℂ := μC.withDensity dens

  have hmeas_id : ρC + ENNReal.ofReal t • σmC = μC + ENNReal.ofReal t • σpC := by
    have hsmul_wd : ∀ (f : ℂ → ℝ≥0∞),
        ENNReal.ofReal t • μC.withDensity f = μC.withDensity (fun z => ENNReal.ofReal t * f z) := fun f => by
      refine Measure.ext fun s hs => ?_
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ENNReal.ofReal t • σmC = μC.withDensity (fun z => ENNReal.ofReal t * ENNReal.ofReal (gm z)) := by
      rw [← hσmC_wd, hsmul_wd]
    have h2 : ENNReal.ofReal t • σpC = μC.withDensity (fun z => ENNReal.ofReal t * ENNReal.ofReal (gp z)) := by
      rw [← hσpC_wd, hsmul_wd]
    have hμ_wd : μC = μC.withDensity (fun _ => 1) := (withDensity_one (μ := μC)).symm
    rw [h1, h2]
    conv_rhs => arg 1; rw [hμ_wd]
    rw [← withDensity_add_left hdens_meas, ← withDensity_add_left measurable_const]
    refine withDensity_congr_ae ?_
    filter_upwards [hg_bounds] with z ⟨h0p, hCp, h0m, hCm⟩
    have hpos_d : 0 ≤ 1 + t * (gp z - gm z) := by nlinarith
    dsimp [dens]
    rw [max_eq_right hpos_d, ← ENNReal.ofReal_mul ht_pos.le, ← ENNReal.ofReal_mul ht_pos.le,
      ← ENNReal.ofReal_add hpos_d (mul_nonneg ht_pos.le h0m),
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg ht_pos.le h0p)]
    congr 1; ring
  have hρC_prob : IsProbabilityMeasure ρC := by
    constructor
    have h1 := congr_arg (fun m : Measure ℂ => m Set.univ) hmeas_id
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ] at h1
    rw [hmass_eq] at h1
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp h1
  have hρC_K : ρC Kᶜ = 0 := by
    have h1 := congr_arg (fun m : Measure ℂ => m Kᶜ) hmeas_id
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h1
    have hμK : μC Kᶜ = 0 := hpoly.2.1
    have hσpK : σpC Kᶜ = 0 := le_antisymm ((hσpC_le Kᶜ).trans (by simp [hμK])) bot_le
    rw [hμK, hσpK, mul_zero, add_zero] at h1
    exact (add_eq_zero.mp h1).1

  have hinjK : MeasurableEmbedding ((↑) : K → ℂ) :=
    hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  let ρ : ProbabilityMeasure K :=
    ⟨ρC.comap ((↑) : K → ℂ), by
      constructor
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinjK.measurableSet_image.mpr hs)
        _ MeasurableSet.univ]
      simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
      have h1 := measure_add_measure_compl hK.measurableSet (μ := ρC)
      rw [hρC_K, add_zero, measure_univ] at h1
      exact h1⟩
  have hρ_C : toComplexMeasure ρ = ρC := by
    refine Measure.ext fun s hs => ?_
    change Measure.map ((↑) : K → ℂ) (ρC.comap ((↑) : K → ℂ)) s = ρC s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.comap_apply _ Subtype.val_injective (fun u hu => hinjK.measurableSet_image.mpr hu)
        _ (continuous_subtype_val.measurable hs)]
    have himg : ((↑) : K → ℂ) '' (((↑) : K → ℂ) ⁻¹' s) = s ∩ K := by ext z; simp [and_comm]
    rw [himg]
    have hdiff : ρC (s \ K) = 0 := measure_mono_null (fun z hz => hz.2) hρC_K
    have hunion : s = (s ∩ K) ∪ (s \ K) := (Set.inter_union_sdiff s K).symm
    have hdisj : Disjoint (s ∩ K) (s \ K) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    conv_rhs => rw [hunion, measure_union hdisj (hs.diff hK.measurableSet), hdiff, add_zero]

  have hpot_all : ∀ z : ℂ, logPotential ρC z = logPotential μC z + t * (logPotential σpC z - logPotential σmC z) := by
    intro z
    have hint_μ := (frostman_ge_everywhere hH hcapH z).2.1
    have hint_σp := hint_σ σpC hσpC_le z
    have hint_σm := hint_σ σmC hσmC_le z
    have hint_ρ : Integrable (fun s : ℂ => Real.log ‖z - s‖) ρC := by
      refine ⟨(Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂ρC
          ≤ ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(ρC + ENNReal.ofReal t • σmC) :=
            lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
        _ = ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(μC + ENNReal.ofReal t • σpC) := by rw [hmeas_id]
        _ = (∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂μC) + ENNReal.ofReal t * ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂σpC := by
            rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hint_μ.2, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_σp.2⟩
    have hsmul_int : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ],
        Integrable (fun s : ℂ => Real.log ‖z - s‖) τ →
        Integrable (fun s : ℂ => Real.log ‖z - s‖) (ENNReal.ofReal t • τ) := fun τ _ hi =>
      hi.smul_measure ENNReal.ofReal_ne_top
    have hlhs := integral_add_measure hint_ρ (hsmul_int σmC hint_σm)
    have hrhs := integral_add_measure hint_μ (hsmul_int σpC hint_σp)
    rw [hmeas_id] at hlhs
    have heq := hlhs.symm.trans hrhs
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht_pos.le, smul_eq_mul, smul_eq_mul] at heq
    unfold logPotential; linarith
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ_C]
    filter_upwards [hpot_diff_ae] with z hz
    rw [hpot_all z, hz]
  · intro w hw
    rw [hρ_C, hpot_all w, add_sub_cancel_left, abs_mul, abs_of_pos ht_pos]
    have habs_le : |logPotential σpC w - logPotential σmC w| ≤
        (2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by
      have hbd_τ : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ ≤ ENNReal.ofReal C_H • μC →
          |logPotential τ w| ≤ C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := fun τ _ hle => by
        have hint_μ_abs : Integrable (fun s : ℂ => |Real.log ‖w - s‖|) μC :=
          (frostman_ge_everywhere hH hcapH w).2.1.abs
        have hint_τ_abs : Integrable (fun s : ℂ => |Real.log ‖w - s‖|) τ :=
          (hint_σ τ hle w).abs
        have h1 : |logPotential τ w| ≤ ∫ s : ℂ, |Real.log ‖w - s‖| ∂τ := by
          unfold logPotential; rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
        have h2 : ∫ s : ℂ, |Real.log ‖w - s‖| ∂τ ≤ C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by
          have hlin1 := integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            hint_τ_abs.aestronglyMeasurable
          have hlin2 := integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            hint_μ_abs.aestronglyMeasurable
          rw [hlin1, hlin2]
          have hlin_le : ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂τ ≤
              ENNReal.ofReal C_H * ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂μC := by
            calc ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂τ
                ≤ ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂(ENNReal.ofReal C_H • μC) := lintegral_mono' hle le_rfl
              _ = ENNReal.ofReal C_H * ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂μC := by
                  rw [lintegral_smul_measure, smul_eq_mul]
          have hfin2 : ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂μC ≠ ⊤ := by
            have := hint_μ_abs.2
            have heq_e : (fun s : ℂ => ‖|Real.log ‖w - s‖|‖ₑ) = fun s => ENNReal.ofReal |Real.log ‖w - s‖| := by
              ext s; rw [Real.enorm_eq_ofReal (abs_nonneg _)]
            rw [HasFiniteIntegral, heq_e] at this; exact this.ne
          have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2) hlin_le
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCH_nn] at htoR
        exact h1.trans h2
      have h1 := hbd_τ σpC hσpC_le
      have h2 := hbd_τ σmC hσmC_le
      calc |logPotential σpC w - logPotential σmC w|
          ≤ |logPotential σpC w| + |logPotential σmC w| := abs_sub _ _
        _ ≤ C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC + C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := add_le_add h1 h2
        _ = (2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by ring
    calc t * |logPotential σpC w - logPotential σmC w|
        ≤ t * ((2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC) := mul_le_mul_of_nonneg_left habs_le ht_pos.le
      _ = t * (2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by ring

end Jsp0863




























open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863





theorem infLemniscateArea_eq_zero_of_one_lt_logCap {K : Set ℂ} (hK : IsCompact K)
    (h1 : 1 < logCap K) :
    infLemniscateArea K = 0 := by
  have hcap : 0 < logCap K := lt_trans zero_lt_one h1
  have hne : K.Nonempty := ((logCap_pos_iff hK).mp hcap).1
  let μ := equilibMeasure hK hne
  have hle := infLemniscateArea_le_volume_sublevel hK hne μ
  have hemp : {z : ℂ | logPotential (toComplexMeasure μ) z ≤ 0} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hlog_pos : 0 < Real.log (logCap K) := Real.log_pos h1
    exact lt_of_lt_of_le hlog_pos (frostman_ge_everywhere hK hcap z).2.2
  rw [hemp, measure_empty] at hle
  exact le_antisymm hle bot_le





theorem infLemniscateArea_eq_zero_of_logCap_eq_one {K : Set ℂ} (hK : IsCompact K)
    (h1 : logCap K = 1) :
    infLemniscateArea K = 0 := by
  have hcap : 0 < logCap K := by rw [h1]; exact zero_lt_one
  have hne : K.Nonempty := ((logCap_pos_iff hK).mp hcap).1
  let H := polyHull K
  have hH : IsCompact H := isCompact_polyHull hK
  have hHne : H.Nonempty := hne.mono (subset_polyHull K)
  have hpoly := equilibMeasure_polyHull_eq hK hcap
  have hcapH : logCap H = 1 := by rw [hpoly.2.2.2.1, h1]
  have hcapH_pos : 0 < logCap H := by rw [hcapH]; exact zero_lt_one
  let μH := equilibMeasure hH hHne
  let μK := equilibMeasure hK hne
  have hμ_eq : toComplexMeasure μH = toComplexMeasure μK := hpoly.2.2.2.2
  have hHc_eq : Hᶜ = extDomain K := compl_compl (extDomain K)

  by_cases hvol0 : volume H = 0
  · have hle := infLemniscateArea_le_volume_sublevel hK hne μK
    have hsub : {z : ℂ | logPotential (toComplexMeasure μK) z ≤ 0} ⊆ H := by
      intro z hz
      by_contra hnotH
      have hz_ext : z ∈ extDomain K := by rwa [← hHc_eq]
      have hgt : 0 < logPotential (toComplexMeasure μK) z :=
        (show (0 : ℝ) = Real.log (logCap K) by rw [h1, Real.log_one]).trans_lt
          (frostman_gt_on_extDomain hK hcap hz_ext)
      have hz' : logPotential (toComplexMeasure μK) z ≤ 0 := hz
      linarith
    exact le_antisymm (hle.trans ((measure_mono hsub).trans (by rw [hvol0]))) bot_le
  · have hvol_pos : 0 < volume H := pos_iff_ne_zero.mpr hvol0
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε

    have hfull : IsConnected Hᶜ := by rw [hHc_eq]; exact isConnected_extDomain hK.isBounded
    obtain ⟨E, P, hE_comp, hE_sub, _, hHE_vol, hP_int, hP_small⟩ :=
      exists_corridor_poly hH hfull hvol_pos μH (η := (ε : ℝ) / 3) (by positivity)

    obtain ⟨C, hC_nn, hpert⟩ := exists_realizing_perturbation hK hcap P hP_int

    rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R_K, hKR⟩
    set R_B := max R_K 0 + 1
    let B : Set ℂ := closedBall (0 : ℂ) R_B
    have hB_fin : volume B < ⊤ := measure_closedBall_lt_top

    let t_seq : ℕ → ℝ := fun n => (2 * (C + 1) * ((n : ℝ) + 2))⁻¹
    have ht_pos : ∀ n : ℕ, 0 < t_seq n := fun n => by dsimp [t_seq]; positivity
    have ht_lt : ∀ n : ℕ, t_seq n * (C + 1) < 1 := fun n => by
      dsimp [t_seq]
      have hden : 0 < 2 * (C + 1) * ((n : ℝ) + 2) := by positivity
      rw [inv_mul_eq_div, div_lt_one hden]
      nlinarith
    have hρ_ex : ∀ n : ℕ, ∃ ρ : ProbabilityMeasure K,
        (∀ᵐ z ∂(volume.restrict H),
          logPotential (toComplexMeasure ρ) z =
            logPotential (toComplexMeasure μH) z + t_seq n * (1 - P.eval z).re) ∧
        (∀ w ∈ Hᶜ,
          |logPotential (toComplexMeasure ρ) w - logPotential (toComplexMeasure μH) w| ≤
            t_seq n * (2 * C) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂(toComplexMeasure μH)) :=
      fun n => hpert (t_seq n) (ht_pos n) (ht_lt n)
    choose ρ_seq hρ_H hρ_ext using hρ_ex

    let ΩB : Set ℂ := Hᶜ ∩ B
    have hΩB_meas : MeasurableSet ΩB := hH.isClosed.isOpen_compl.measurableSet.inter measurableSet_closedBall
    have hΩB_fin : volume ΩB < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hB_fin
    have hmeas_Uρ : ∀ n : ℕ, Measurable (logPotential (toComplexMeasure (ρ_seq n))) := fun n =>
      ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).stronglyMeasurable.integral_prod_right').measurable
    have hbad_meas : ∀ n : ℕ, MeasurableSet {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} :=
      fun n => measurableSet_le (hmeas_Uρ n) measurable_const
    let ind_n : ℕ → ℂ → ℝ := fun n => ({w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}).indicator (fun _ => 1)
    have hpt_lim : ∀ w ∈ ΩB, Tendsto (fun n : ℕ => ind_n n w) atTop (𝓝 0) := by
      intro w hw
      have hw_ext : w ∈ extDomain K := by rw [← hHc_eq]; exact hw.1
      have hUμ_pos : 0 < logPotential (toComplexMeasure μH) w := by
        rw [hμ_eq]
        exact (show (0 : ℝ) = Real.log (logCap K) by rw [h1, Real.log_one]).trans_lt
          (frostman_gt_on_extDomain hK hcap hw_ext)
      have ht_tend0 : Tendsto t_seq atTop (𝓝 0) := by
        dsimp [t_seq]
        have hmul : Tendsto (fun n : ℕ => (2 * (C + 1)) * ((n : ℝ) + 2)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
        exact tendsto_inv_atTop_zero.comp hmul
      set M_w := (2 * C) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂(toComplexMeasure μH)
      have hM_nn : 0 ≤ M_w := mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
      have herr_tend0 : Tendsto (fun n : ℕ => t_seq n * M_w) atTop (𝓝 0) := by
        simpa using ht_tend0.mul_const M_w
      rcases ((tendsto_order.mp herr_tend0).2 (logPotential (toComplexMeasure μH) w / 2)
        (by positivity)).exists_forall_of_atTop with ⟨N, hN⟩
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hdiff := hρ_ext n w hw.1
      have hlt := hN n hn
      have hpos_n : 0 < logPotential (toComplexMeasure (ρ_seq n)) w := by
        have h1' : |logPotential (toComplexMeasure (ρ_seq n)) w - logPotential (toComplexMeasure μH) w| ≤
            t_seq n * M_w := by dsimp [M_w]; linarith
        have h2' := (abs_le.mp h1').1
        linarith
      dsimp [ind_n]
      exact Set.indicator_of_notMem (show w ∉ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} from not_le.mpr hpos_n) _
    have hint_lim : Tendsto (fun n : ℕ => ∫ w in ΩB, ind_n n w ∂volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ∫ w in ΩB, ind_n n w ∂volume) atTop
          (𝓝 (∫ _w in ΩB, (0 : ℝ) ∂volume)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => (measurable_const.indicator (hbad_meas n)).aestronglyMeasurable)
          (integrableOn_const (hs := hΩB_fin.ne))
          (fun n => Filter.Eventually.of_forall fun w => by
            dsimp [ind_n]
            by_cases hmem : w ∈ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}
            · rw [Set.indicator_of_mem hmem]; norm_num
            · rw [Set.indicator_of_notMem hmem]; norm_num)
          ((ae_restrict_mem hΩB_meas).mono hpt_lim)
      simpa using h1
    rcases ((tendsto_order.mp hint_lim).2 ((ε : ℝ) / 3) (by positivity)).exists with ⟨n, hn⟩
    have hΩB_vol : volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) <
        ENNReal.ofReal ((ε : ℝ) / 3) := by
      have heq_int : ∫ w in ΩB, ind_n n w ∂volume =
          (volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0})).toReal := by
        dsimp [ind_n]
        rw [integral_indicator (hbad_meas n), Measure.restrict_restrict (hbad_meas n),
          setIntegral_const, Measure.real, smul_eq_mul, mul_one, Set.inter_comm]
      rw [heq_int] at hn
      have hfin_int : volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hΩB_fin).ne
      rw [← ENNReal.ofReal_toReal hfin_int]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hn

    have hE_null : volume (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) = 0 := by
      have hae_E : ∀ᵐ z ∂(volume.restrict E),
          0 < logPotential (toComplexMeasure (ρ_seq n)) z := by
        have hae_H := ae_restrict_of_ae_restrict_of_subset hE_sub (hρ_H n)
        filter_upwards [hae_H, ae_restrict_mem hE_comp.measurableSet] with z hz_eq hzE
        have hμ_ge : 0 ≤ logPotential (toComplexMeasure μH) z :=
          (show (0 : ℝ) = Real.log (logCap H) by rw [hcapH, Real.log_one]).trans_le
            (frostman_ge_everywhere hH hcapH_pos z).2.2
        have hre_gt : (1 / 2 : ℝ) < (1 - P.eval z).re := by
          have hP_lt : ‖P.eval z‖ < 1 / 2 := hP_small z hzE
          have hre_le : (P.eval z).re ≤ ‖P.eval z‖ := Complex.re_le_norm _
          simp only [Complex.sub_re, Complex.one_re]
          linarith
        have ht_pos_n := ht_pos n
        nlinarith
      have h0 := ae_iff.mp hae_E
      rw [Measure.restrict_apply' hE_comp.measurableSet] at h0
      have hEq : E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} =
          {a : ℂ | ¬0 < logPotential (toComplexMeasure (ρ_seq n)) a} ∩ E := by
        ext z; simp [and_comm]
      rwa [hEq]

    have hsub_all : {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} ⊆
        (H \ E) ∪ (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) ∪
          (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) := by
      intro w hw
      have hwB : w ∈ B := by
        by_contra hnotB
        simp only [B, mem_closedBall_zero_iff, not_le] at hnotB
        have hpos := logPotential_pos_of_norm_gt hKR (ρ_seq n) hnotB
        have hw' : logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0 := hw
        linarith
      by_cases hwH : w ∈ H
      · by_cases hwE : w ∈ E
        · exact Or.inl (Or.inr ⟨hwE, hw⟩)
        · exact Or.inl (Or.inl ⟨hwH, hwE⟩)
      · exact Or.inr ⟨⟨hwH, hwB⟩, hw⟩
    have hvol_total : volume {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} ≤ (ε : ℝ≥0∞) := by
      calc volume {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}
          ≤ volume ((H \ E) ∪ (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) ∪
              (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0})) := measure_mono hsub_all
        _ ≤ volume (H \ E) + volume (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) +
              volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ ENNReal.ofReal ((ε : ℝ) / 3) + 0 + ENNReal.ofReal ((ε : ℝ) / 3) := by
            rw [hE_null]
            exact add_le_add (add_le_add hHE_vol.le le_rfl) hΩB_vol.le
        _ = ENNReal.ofReal (2 * (ε : ℝ) / 3) := by
            rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    exact (infLemniscateArea_le_volume_sublevel hK hne (ρ_seq n)).trans hvol_total






theorem erdos_1040_vanishing {F : Set ℂ} (hF_closed : IsClosed F) (hF_inf : F.Infinite)
    (hdiam : 1 ≤ transfiniteDiam F) :
    infLemniscateArea F = 0 := by
  by_cases hbdd : Bornology.IsBounded F
  · have hK : IsCompact F := Metric.isCompact_of_isClosed_isBounded hF_closed hbdd
    have hne : F.Nonempty := hF_inf.nonempty
    rw [transfiniteDiam_eq_logCap hK hne] at hdiam
    rcases eq_or_lt_of_le hdiam with h1 | hgt
    · exact infLemniscateArea_eq_zero_of_logCap_eq_one hK h1.symm
    · exact infLemniscateArea_eq_zero_of_one_lt_logCap hK hgt
  · exact infLemniscateArea_eq_zero_of_not_isBounded hbdd




lemma logCap_eq_zero_of_countable {K : Set ℂ} (hK : IsCompact K) (hcnt : K.Countable) :
    logCap K = 0 := by
  by_contra hne0
  have hcap_pos : 0 < logCap K := lt_of_le_of_ne (logCap_nonneg K) (Ne.symm hne0)
  obtain ⟨hne, hV_nt⟩ := (logCap_pos_iff hK).mp hcap_pos
  let μ := equilibMeasure hK hne
  let μC := toComplexMeasure μ
  have hμ_nt : logEnergy μC ≠ ⊤ := by
    rw [logEnergy_equilibMeasure hK hne]; exact hV_nt

  have hμK : μC K = 1 := by
    have h1 := measure_add_measure_compl hK.measurableSet (μ := μC)
    rw [toComplexMeasure_compl_eq_zero hK.isClosed μ, add_zero, measure_univ] at h1
    exact h1
  have hex_atom : ∃ x₀ ∈ K, 0 < μC {x₀} := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ K, μC {x} = 0 := fun x hx => le_antisymm (hall x hx) bot_le
    have hK_eq : K = ⋃ x ∈ K, ({x} : Set ℂ) := by ext z; simp
    have hK0 : μC K = 0 := by
      rw [hK_eq]
      exact (measure_biUnion_null_iff hcnt).mpr hzero
    rw [hK0] at hμK
    exact zero_ne_one hμK
  rcases hex_atom with ⟨x₀, _, hpos⟩

  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hinv_top : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μC.prod μC) = ⊤ := by
    have h1 : (⊤ : ℝ≥0∞) * (μC.prod μC) {(x₀, x₀)} ≤
        ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μC.prod μC) := by
      calc (⊤ : ℝ≥0∞) * (μC.prod μC) {(x₀, x₀)}
          = ∫⁻ _p in {(x₀, x₀)}, (⊤ : ℝ≥0∞) ∂(μC.prod μC) := by
              rw [lintegral_const, Measure.restrict_apply_univ]
        _ = ∫⁻ p in {(x₀, x₀)}, logInvPosENN p.1 p.2 ∂(μC.prod μC) := by
              refine setLIntegral_congr_fun (measurableSet_singleton _) fun p hp => ?_
              have hp' : p = (x₀, x₀) := hp
              rw [hp']; simp [logInvPosENN]
        _ ≤ ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μC.prod μC) := setLIntegral_le_lintegral _ _
    have hpair_pos : 0 < (μC.prod μC) {(x₀, x₀)} := by
      have heq : ({(x₀, x₀)} : Set (ℂ × ℂ)) = ({x₀} : Set ℂ) ×ˢ ({x₀} : Set ℂ) := by
        ext ⟨a, b⟩; simp [Prod.ext_iff]
      rw [heq, Measure.prod_prod]
      exact ENNReal.mul_pos hpos.ne' hpos.ne'
    rw [ENNReal.top_mul hpair_pos.ne'] at h1
    exact top_unique h1
  have hpos_nt : ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μC.prod μC) ≠ ⊤ :=
    (lintegral_logPosENN_lt_top μC μC hsuppR hsuppR).ne
  apply hμ_nt
  unfold logEnergy
  rw [hinv_top, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, EReal.top_sub_coe]





theorem erdos_1040_not_determined_by_transfiniteDiam :
    ∃ F₁ F₂ : Set ℂ,
      IsCompact F₁ ∧ F₁.Infinite ∧
      IsCompact F₂ ∧ F₂.Infinite ∧
      transfiniteDiam F₁ = transfiniteDiam F₂ ∧
      infLemniscateArea F₁ ≠ infLemniscateArea F₂ := by
  let seq : ℕ → ℂ := fun n => ((((n : ℝ) + 4)⁻¹ : ℝ) : ℂ)
  let F₁ : Set ℂ := {(0 : ℂ)} ∪ Set.range seq
  let F₂ : Set ℂ := F₁ ∪ {(100 : ℂ)}
  have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hseq_inj : Function.Injective seq := by
    intro m n h
    have h1 : ((m : ℝ) + 4)⁻¹ = ((n : ℝ) + 4)⁻¹ := Complex.ofReal_injective h
    have h2 : (m : ℝ) + 4 = (n : ℝ) + 4 := inv_injective h1
    have h3 : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective h3
  have hF₁_bdd : F₁ ⊆ closedBall (0 : ℂ) (1 / 4) := by
    rintro z (rfl | ⟨n, rfl⟩)
    · simp
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 4)⁻¹)]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hF₁_closed : IsClosed F₁ := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    by_cases hz0 : z = 0
    · left; exact hz0
    ·
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hseq_tend (‖z‖ / 2) (by positivity))
      obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlim (‖z‖ / 2) (by positivity))

      let Sfin : Set ℂ := seq '' (Finset.range N₀ : Set ℕ)
      have hSfin_closed : IsClosed Sfin := ((Finset.range N₀).finite_toSet.image seq).isClosed
      have hmem_Sfin : ∀ k ≥ K₀, u k ∈ Sfin := fun k hk => by
        rcases hu k with h0 | ⟨n, hn⟩
        · exfalso
          have h1 := hK₀ k hk
          rw [h0, dist_zero_left] at h1
          linarith
        · have hn_lt : n < N₀ := by
            by_contra hge
            push Not at hge
            have h1 := hN₀ n hge
            have h2 := hK₀ k hk
            rw [dist_zero_right] at h1
            rw [← hn, dist_eq_norm] at h2
            have htri : ‖z‖ ≤ ‖seq n - z‖ + ‖seq n‖ := by
              calc ‖z‖ = ‖(z - seq n) + seq n‖ := by ring_nf
                _ ≤ ‖z - seq n‖ + ‖seq n‖ := norm_add_le _ _
                _ = ‖seq n - z‖ + ‖seq n‖ := by rw [norm_sub_rev]
            linarith
          exact ⟨n, Finset.mem_range.mpr hn_lt, hn⟩
      have hz_Sfin : z ∈ Sfin :=
        hSfin_closed.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨K₀, hmem_Sfin⟩)
      rcases hz_Sfin with ⟨n, _, rfl⟩
      exact Or.inr ⟨n, rfl⟩
  have hF₁_comp : IsCompact F₁ :=
    Metric.isCompact_of_isClosed_isBounded hF₁_closed (isBounded_closedBall.subset hF₁_bdd)
  have hF₁_inf : F₁.Infinite := (Set.infinite_range_of_injective hseq_inj).mono Set.subset_union_right
  have hF₁_cnt : F₁.Countable := (Set.countable_singleton 0).union (Set.countable_range seq)
  have hF₂_comp : IsCompact F₂ := hF₁_comp.union isCompact_singleton
  have hF₂_inf : F₂.Infinite := hF₁_inf.mono Set.subset_union_left
  have hF₂_cnt : F₂.Countable := hF₁_cnt.union (Set.countable_singleton 100)
  refine ⟨F₁, F₂, hF₁_comp, hF₁_inf, hF₂_comp, hF₂_inf, ?_, ?_⟩
  · rw [transfiniteDiam_eq_logCap hF₁_comp hF₁_inf.nonempty,
      transfiniteDiam_eq_logCap hF₂_comp hF₂_inf.nonempty,
      logCap_eq_zero_of_countable hF₁_comp hF₁_cnt,
      logCap_eq_zero_of_countable hF₂_comp hF₂_cnt]
  ·
    have hF₁_ge : ENNReal.ofReal (Real.pi / 4) ≤ infLemniscateArea F₁ := by
      unfold infLemniscateArea
      refine le_iInf fun n => le_iInf fun hn => le_iInf fun roots => le_iInf fun hroots => ?_
      have hsub : ball (0 : ℂ) (1 / 2) ⊆ lemniscate roots := by
        intro z hz
        simp only [lemniscate, Set.mem_ofPred_eq]
        have hz_lt : ‖z‖ < 1 / 2 := by simpa using hz
        have hfac : ∀ j : Fin n, ‖z - roots j‖ ≤ 3 / 4 := fun j => by
          have hr : ‖roots j‖ ≤ 1 / 4 := by simpa using hF₁_bdd (hroots j)
          calc ‖z - roots j‖ ≤ ‖z‖ + ‖roots j‖ := norm_sub_le _ _
            _ ≤ 3 / 4 := by linarith
        have hprod : ∏ j : Fin n, ‖z - roots j‖ ≤ (3 / 4 : ℝ) ^ n := by
          calc ∏ j : Fin n, ‖z - roots j‖
              ≤ ∏ _j : Fin n, (3 / 4 : ℝ) := Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hfac j)
            _ = (3 / 4 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow_lt : (3 / 4 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        rw [norm_prod]
        linarith
      calc ENNReal.ofReal (Real.pi / 4)
          = ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ 2) := by congr 1; ring
        _ = volume (ball (0 : ℂ) (1 / 2)) := (volume_ball_complex 0 (1 / 2) (by norm_num)).symm
        _ ≤ volume (lemniscate roots) := measure_mono hsub

    have hF₂_le : infLemniscateArea F₂ ≤ ENNReal.ofReal (Real.pi / 1250) := by
      let roots : Fin 2 → ℂ := ![(0 : ℂ), (100 : ℂ)]
      have hroots : ∀ j : Fin 2, roots j ∈ F₂ := fun j => by
        fin_cases j
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr rfl
      have hsub : lemniscate roots ⊆ ball (0 : ℂ) (1 / 50) ∪ ball (100 : ℂ) (1 / 50) := by
        intro z hz
        simp only [lemniscate, Set.mem_ofPred_eq, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero, roots, norm_mul] at hz
        have htri : (100 : ℝ) ≤ ‖z‖ + ‖z - 100‖ := by
          have h1 : (100 : ℝ) = ‖(100 : ℂ)‖ := by norm_num
          rw [h1]
          calc ‖(100 : ℂ)‖ = ‖z - (z - 100)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖z - 100‖ := norm_sub_le _ _
        by_cases hle : ‖z‖ ≤ ‖z - 100‖
        · left
          rw [mem_ball_zero_iff]
          have hge50 : (50 : ℝ) ≤ ‖z - 100‖ := by linarith
          nlinarith [norm_nonneg z]
        · right
          rw [Metric.mem_ball, dist_eq_norm]
          have hge50 : (50 : ℝ) ≤ ‖z‖ := by linarith
          nlinarith [norm_nonneg (z - 100)]
      calc infLemniscateArea F₂
          ≤ volume (lemniscate roots) := infLemniscateArea_le (by norm_num) roots hroots
        _ ≤ volume (ball (0 : ℂ) (1 / 50) ∪ ball (100 : ℂ) (1 / 50)) := measure_mono hsub
        _ ≤ volume (ball (0 : ℂ) (1 / 50)) + volume (ball (100 : ℂ) (1 / 50)) := measure_union_le _ _
        _ = ENNReal.ofReal (Real.pi * (1 / 50 : ℝ) ^ 2) + ENNReal.ofReal (Real.pi * (1 / 50 : ℝ) ^ 2) := by
            rw [volume_ball_complex 0 (1 / 50) (by norm_num),
              volume_ball_complex 100 (1 / 50) (by norm_num)]
        _ = ENNReal.ofReal (Real.pi / 1250) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hlt : ENNReal.ofReal (Real.pi / 1250) < ENNReal.ofReal (Real.pi / 4) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [Real.pi_pos])
    exact ne_of_gt (lt_of_le_of_lt hF₂_le (lt_of_lt_of_le hlt hF₁_ge))

end Jsp0863

namespace Jsp0863

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators

private lemma vandermondeProd_eq_prod_univ {n : ℕ} (z : Fin n → ℂ) :
    vandermondeProd z =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then ‖z i - z j‖ else 1 := by
  unfold vandermondeProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]

private lemma prod_erase_univ_eq_prod_succAbove {n : ℕ}
    (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (∏ p ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, f p) =
      ∏ p : Fin n, f (i.succAbove p) := by
  have hset :
      (Finset.univ : Finset (Fin (n + 1))).erase i =
        Finset.univ.map (Fin.succAboveEmb i) := by
    rw [Fin.univ_succAbove n i, Finset.cons_eq_insert, Finset.erase_insert]
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨p, _, hp⟩
    exact Fin.succAbove_ne i p hp
  rw [hset, Finset.prod_map]
  rfl

private lemma prod_succAbove_succAbove {n : ℕ}
    (w : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (∏ p : Fin n, ∏ q : Fin n, w (i.succAbove p) (i.succAbove q)) =
      ∏ p ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
        ∏ q ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, w p q := by
  symm
  calc
    (∏ p ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
        ∏ q ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, w p q)
      = ∏ p : Fin n,
          ∏ q ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, w (i.succAbove p) q :=
        prod_erase_univ_eq_prod_succAbove
          (fun p => ∏ q ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, w p q) i
    _ = ∏ p : Fin n, ∏ q : Fin n, w (i.succAbove p) (i.succAbove q) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        exact prod_erase_univ_eq_prod_succAbove
          (fun q => w (i.succAbove p) q) i

private lemma prod_omit_eq_pow {n : ℕ} (p q : Fin (n + 1)) (c : ℝ)
    (hdiag : p = q → c = 1) :
    (∏ i : Fin (n + 1), if p ≠ i ∧ q ≠ i then c else 1) = c ^ (n - 1) := by
  by_cases hpq : p = q
  · subst q
    have hc : c = 1 := hdiag rfl
    simp [hc]
  · have hset :
        (Finset.univ : Finset (Fin (n + 1))).filter
            (fun i => p ≠ i ∧ q ≠ i) =
          ((Finset.univ : Finset (Fin (n + 1))).erase p).erase q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
        true_and, and_true]
      constructor
      · rintro ⟨hp, hq⟩
        exact ⟨Ne.symm hq, Ne.symm hp⟩
      · rintro ⟨hq, hp⟩
        exact ⟨Ne.symm hp, Ne.symm hq⟩
    have hprod :
        (∏ i : Fin (n + 1), if p ≠ i ∧ q ≠ i then c else 1) =
          ∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase p).erase q, c := by
      rw [← Finset.prod_filter, hset]
    have hqmem :
        q ∈ (Finset.univ : Finset (Fin (n + 1))).erase p :=
      Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩
    have hcard₁ :
        Finset.card ((Finset.univ : Finset (Fin (n + 1))).erase p) = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
      simp
    have hcard₂ :
        Finset.card (((Finset.univ : Finset (Fin (n + 1))).erase p).erase q) = n - 1 := by
      rw [Finset.card_erase_of_mem hqmem, hcard₁]
    rw [hprod, Finset.prod_const, hcard₂]

lemma p1040_delete_product {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∏ i : Fin (n + 1), vandermondeProd (fun j : Fin n => z (i.succAbove j))) =
      (vandermondeProd z) ^ (n - 1) := by
  let w : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun p q => if p < q then ‖z p - z q‖ else 1
  have hvp : vandermondeProd z =
      ∏ p : Fin (n + 1), ∏ q : Fin (n + 1), w p q := by
    simpa only [w] using vandermondeProd_eq_prod_univ z
  have herase : ∀ i : Fin (n + 1),
      (Finset.univ : Finset (Fin (n + 1))).erase i =
        Finset.univ.filter (fun p => p ≠ i) := by
    intro i
    ext p
    simp
  have hcount : ∀ p q : Fin (n + 1),
      (∏ i : Fin (n + 1), if p ≠ i ∧ q ≠ i then w p q else 1) =
        w p q ^ (n - 1) := by
    intro p q
    refine prod_omit_eq_pow p q (w p q) ?_
    intro hpq
    subst q
    change (if p < p then ‖z p - z p‖ else 1) = 1
    simp
  calc
    (∏ i : Fin (n + 1), vandermondeProd (fun j : Fin n => z (i.succAbove j)))
      = ∏ i : Fin (n + 1),
          ∏ p ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
            ∏ q ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, w p q := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [vandermondeProd_eq_prod_univ]
        refine Eq.trans ?_ (prod_succAbove_succAbove w i)
        refine Finset.prod_congr rfl fun p _ => ?_
        refine Finset.prod_congr rfl fun q _ => ?_
        change (if p < q then
            ‖z (i.succAbove p) - z (i.succAbove q)‖ else 1) =
          (if i.succAbove p < i.succAbove q then
            ‖z (i.succAbove p) - z (i.succAbove q)‖ else 1)
        by_cases hpq : p < q
        · have hsucc : i.succAbove p < i.succAbove q :=
            (Fin.succAbove_lt_succAbove_iff).mpr hpq
          simp [hpq, hsucc]
        · have hsucc : ¬ i.succAbove p < i.succAbove q :=
            fun hsucc => hpq ((Fin.succAbove_lt_succAbove_iff).mp hsucc)
          simp [hpq, hsucc]
    _ = ∏ i : Fin (n + 1), ∏ p : Fin (n + 1), ∏ q : Fin (n + 1),
          if p ≠ i ∧ q ≠ i then w p q else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [herase i, Finset.prod_filter]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hp : p ≠ i
        · rw [if_pos hp, Finset.prod_filter]
          refine Finset.prod_congr rfl fun (q : Fin (n + 1)) _ => ?_
          by_cases hq : q ≠ i
          · rw [if_pos hq, if_pos ⟨hp, hq⟩]
          · rw [if_neg hq, if_neg (fun h => hq h.2)]
        · rw [if_neg hp]
          symm
          refine Finset.prod_eq_one fun (q : Fin (n + 1)) _ => ?_
          exact if_neg (fun h => hp h.1)
    _ = ∏ p : Fin (n + 1), ∏ i : Fin (n + 1), ∏ q : Fin (n + 1),
          if p ≠ i ∧ q ≠ i then w p q else 1 := Finset.prod_comm
    _ = ∏ p : Fin (n + 1), ∏ q : Fin (n + 1), ∏ i : Fin (n + 1),
          if p ≠ i ∧ q ≠ i then w p q else 1 := by
        refine Finset.prod_congr rfl fun p _ => ?_
        exact Finset.prod_comm
    _ = ∏ p : Fin (n + 1), ∏ q : Fin (n + 1), w p q ^ (n - 1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        refine Finset.prod_congr rfl fun q _ => ?_
        exact hcount p q
    _ = ∏ p : Fin (n + 1), (∏ q : Fin (n + 1), w p q) ^ (n - 1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        exact Finset.prod_pow Finset.univ (n - 1)
          (fun q : Fin (n + 1) => w p q)
    _ = (∏ p : Fin (n + 1), ∏ q : Fin (n + 1), w p q) ^ (n - 1) :=
        Finset.prod_pow Finset.univ (n - 1)
          (fun p : Fin (n + 1) => ∏ q : Fin (n + 1), w p q)
    _ = (vandermondeProd z) ^ (n - 1) := by
        rw [← hvp]

end Jsp0863

namespace Jsp0863

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators

private lemma p1040_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) :
    (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, f i ^ a := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      simp
  | insert x s hx ih =>
      intro hf
      have hx0 : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
      have hs0 : ∀ y ∈ s, 0 ≤ f y :=
        fun y hy => hf y (Finset.mem_insert_of_mem hy)
      rw [Finset.prod_insert hx, Finset.prod_insert hx,
        Real.mul_rpow hx0 (Finset.prod_nonneg hs0), ih hs0]

private lemma p1040_delete_exponent {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
      (2 : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  have hn1' : (n : ℝ) - 1 ≠ 0 := by
    have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Nat.cast_sub hn1]
  push_cast
  field_simp <;> ring

private lemma p1040_root_exponent {n : ℕ} (hn : 2 ≤ n) :
    ((2 : ℝ) / (n : ℝ)) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (2 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n + 1 ≠ 0)
  have hcast : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by
    push_cast
    ring
  rw [hcast]
  field_simp <;> ring

private lemma p1040_nthDiam_succ_le {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {n : ℕ} (hn : 2 ≤ n) :
    nthDiam K (n + 1) ≤ nthDiam K n := by
  rcases exists_fekete_points hK hne (by omega : 2 ≤ n + 1) with ⟨z, hz⟩
  let w : Fin (n + 1) → ℂ := fun i => (z i : ℂ)
  have hw :
      vandermondeProd w ^
          ((2 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) =
        nthDiam K (n + 1) := hz
  have hdel_le : ∀ i : Fin (n + 1),
      vandermondeProd (fun j : Fin n => w (i.succAbove j)) ^
          ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiam K n := by
    intro i
    exact le_csSup (nthDiam_bddAbove hK.isBounded n)
      ⟨fun j : Fin n => w (i.succAbove j),
        fun j => (z (i.succAbove j)).2, rfl⟩
  have hprod_le :
      ∏ i : Fin (n + 1),
          vandermondeProd (fun j : Fin n => w (i.succAbove j)) ^
            ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
        nthDiam K n ^ (n + 1) := by
    calc
      ∏ i : Fin (n + 1),
          vandermondeProd (fun j : Fin n => w (i.succAbove j)) ^
            ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
          ∏ _ : Fin (n + 1), nthDiam K n := by
        exact Finset.prod_le_prod₀
          (fun (i : Fin (n + 1)) _ =>
            Real.rpow_nonneg
              (vandermondeProd_nonneg
                (fun j : Fin n => w (i.succAbove j)))
              ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))))
          (fun (i : Fin (n + 1)) _ => hdel_le i)
      _ = nthDiam K n ^ (n + 1) := by simp
  have hprod_eq :
      ∏ i : Fin (n + 1),
          vandermondeProd (fun j : Fin n => w (i.succAbove j)) ^
            ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
        vandermondeProd w ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [← p1040_finset_prod_rpow Finset.univ
      (fun i : Fin (n + 1) =>
        vandermondeProd (fun j : Fin n => w (i.succAbove j)))
      (fun i _ => vandermondeProd_nonneg _)
      ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))]
    rw [p1040_delete_product w]
    rw [← Real.rpow_natCast (vandermondeProd w) (n - 1)]
    rw [← Real.rpow_mul (vandermondeProd_nonneg w)]
    rw [p1040_delete_exponent hn]
  have hroot :
      (vandermondeProd w ^ ((2 : ℝ) / (n : ℝ))) ^
          ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        (nthDiam K n ^ (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [← hprod_eq]
    exact Real.rpow_le_rpow
      (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (vandermondeProd_nonneg _) _)
      hprod_le
      (by positivity)
  have hlhs :
      (vandermondeProd w ^ ((2 : ℝ) / (n : ℝ))) ^
          ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        vandermondeProd w ^
          ((2 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) := by
    rw [← Real.rpow_mul (vandermondeProd_nonneg w)]
    rw [p1040_root_exponent hn]
  have hrhs :
      (nthDiam K n ^ (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        nthDiam K n := by
    rw [← Real.rpow_natCast (nthDiam K n) (n + 1)]
    rw [← Real.rpow_mul (nthDiam_nonneg hne n)]
    have hmul :
        ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := by
      have hnz : ((n + 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : n + 1 ≠ 0)
      field_simp <;> ring
    rw [hmul, Real.rpow_one]
  have hle :
      vandermondeProd w ^
          ((2 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) ≤
        nthDiam K n := by
    calc
      vandermondeProd w ^
          ((2 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) =
          (vandermondeProd w ^ ((2 : ℝ) / (n : ℝ))) ^
            ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := hlhs.symm
      _ ≤ (nthDiam K n ^ (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := hroot
      _ = nthDiam K n := hrhs
  rw [hw] at hle
  exact hle

lemma p1040_nth_antitone {K : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty) :
    Antitone (fun k : ℕ => nthDiam K (k + 2)) := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep :
          nthDiam K ((a + (d + 1)) + 2) ≤ nthDiam K ((a + d) + 2) := by
        have hidx : (a + (d + 1)) + 2 = ((a + d) + 2) + 1 := by omega
        rw [hidx]
        exact p1040_nthDiam_succ_le hc hne (by omega : 2 ≤ (a + d) + 2)
      exact hstep.trans (ih (by omega))

end Jsp0863

namespace Jsp0863

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators

noncomputable def p1040Cap (F : Set ℂ) : ℝ≥0∞ :=
  liminf (fun n : ℕ =>
    ⨆ a : Fin n → F, ENNReal.ofReal
      ((∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
         dist (a p.1 : ℂ) (a p.2 : ℂ)) ^ ((1 : ℝ)/n.choose 2))) atTop

private noncomputable def p1040Max (F : Set ℂ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : Fin n → F, ENNReal.ofReal
    ((∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
       dist (a p.1 : ℂ) (a p.2 : ℂ)) ^ ((1 : ℝ)/n.choose 2))

private lemma p1040_pair_product_eq_vandermondeProd {n : ℕ} (z : Fin n → ℂ) :
    (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      dist (z p.1) (z p.2)) = vandermondeProd z := by
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  unfold vandermondeProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [dist_eq_norm]

private lemma p1040_choose_two_cast (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  exact Nat.cast_choose_two ℝ n

private lemma p1040_choose_two_exponent (n : ℕ) :
    (1 : ℝ) / ((n.choose 2 : ℕ) : ℝ) =
      (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [p1040_choose_two_cast, one_div, inv_div]

private lemma p1040Max_eq_nthDiam {K : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty)
    {n : ℕ} (hn : 2 ≤ n) :
    p1040Max K n = ENNReal.ofReal (nthDiam K n) := by
  unfold p1040Max
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rw [ENNReal.ofReal_le_ofReal_iff (nthDiam_nonneg hne n)]
    rw [p1040_pair_product_eq_vandermondeProd (fun i : Fin n => (a i : ℂ)),
      p1040_choose_two_exponent]
    exact le_csSup (nthDiam_bddAbove hc.isBounded n)
      ⟨fun i : Fin n => (a i : ℂ), fun i : Fin n => (a i).2, rfl⟩
  · rcases exists_fekete_points hc hne hn with ⟨z, hz⟩
    refine le_iSup_of_le z ?_
    rw [← hz,
      p1040_pair_product_eq_vandermondeProd (fun i : Fin n => (z i : ℂ)),
      p1040_choose_two_exponent]

private lemma p1040_eventually_of_add_two {P : ℕ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, P (n + 2)) :
    ∀ᶠ n : ℕ in atTop, P n := by
  rw [Filter.eventually_atTop] at h ⊢
  rcases h with ⟨N, hN⟩
  refine ⟨N + 2, fun n hn => ?_⟩
  have hn' : n - 2 + 2 = n := by omega
  simpa only [hn'] using hN (n - 2) (by omega)

lemma p1040_compact_capacity {K : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty) :
    p1040Cap K = ENNReal.ofReal (transfiniteDiam K) := by
  have hreal :
      Tendsto (fun k : ℕ => nthDiam K (k + 2)) atTop
        (𝓝 (compactTransfiniteDiam K)) := by
    unfold compactTransfiniteDiam
    refine tendsto_atTop_ciInf (α := ℝ) (p1040_nth_antitone hc hne) ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact nthDiam_nonneg hne (k + 2)
  have hshift :
      Tendsto (fun k : ℕ => p1040Max K (k + 2)) atTop
        (𝓝 (ENNReal.ofReal (compactTransfiniteDiam K))) := by
    have heq :
        (fun k : ℕ => p1040Max K (k + 2)) =
          (fun k : ℕ => ENNReal.ofReal (nthDiam K (k + 2))) := by
      funext k
      exact p1040Max_eq_nthDiam hc hne (by omega)
    rw [heq]
    exact ENNReal.tendsto_ofReal hreal
  have hfull :
      Tendsto (p1040Max K) atTop
        (𝓝 (ENNReal.ofReal (compactTransfiniteDiam K))) := by
    rw [tendsto_order] at hshift
    rw [tendsto_order]
    constructor
    · intro a ha
      exact p1040_eventually_of_add_two (hshift.1 a ha)
    · intro a ha
      exact p1040_eventually_of_add_two (hshift.2 a ha)
  rw [transfiniteDiam_eq_compactTransfiniteDiam hc hne]
  exact hfull.liminf_eq

end Jsp0863

namespace Jsp0863

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators

noncomputable def p1040Area (F : Set ℂ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n) (a : Fin n → F),
    volume {z : ℂ | ‖∏ i : Fin n, (z-(a i : ℂ))‖ < 1}

private lemma p1040_iInf_roots (F : Set ℂ) (n : ℕ) :
    (⨅ roots : Fin n → ℂ, ⨅ _ : ∀ j, roots j ∈ F, volume (lemniscate roots)) =
      ⨅ a : Fin n → F,
        volume {z : ℂ | ‖∏ i : Fin n, (z-(a i : ℂ))‖ < 1} := by
  apply le_antisymm
  · refine le_iInf fun a => ?_
    exact le_trans
      (iInf_le
        (fun roots : Fin n → ℂ =>
          ⨅ _ : ∀ j, roots j ∈ F, volume (lemniscate roots))
        (fun j => (a j : ℂ)))
      (iInf_le
        (fun _ : ∀ j : Fin n, (a j : ℂ) ∈ F =>
          volume (lemniscate (fun j : Fin n => (a j : ℂ))))
        (fun j : Fin n => (a j).2))
  · refine le_iInf fun roots => le_iInf fun hroots => ?_
    exact iInf_le
      (fun a : Fin n → F =>
        volume {z : ℂ | ‖∏ i : Fin n, (z-(a i : ℂ))‖ < 1})
      (fun j => ⟨roots j, hroots j⟩)

lemma p1040Area_eq_infLemniscateArea (F : Set ℂ) :
    p1040Area F = infLemniscateArea F := by
  unfold p1040Area infLemniscateArea
  refine iInf_congr fun n => iInf_congr fun hn => ?_
  exact (p1040_iInf_roots F n).symm

end Jsp0863

open Jsp0863
open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators

theorem Conjectures.Erdos.P1040 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open MeasureTheory in
let area (F : Set ℂ) := ⨅ (n : ℕ) (_ : 0 < n) (a : Fin n → F),
  volume {z : ℂ | ‖∏ i : Fin n, (z-(a i : ℂ))‖ < 1};
let cap (F : Set ℂ) := liminf (fun n : ℕ =>
  ⨆ a : Fin n → F, ENNReal.ofReal
    ((∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
       dist (a p.1 : ℂ) (a p.2 : ℂ)) ^ ((1 : ℝ)/n.choose 2))) atTop;
(∃ A B : Set ℂ, IsClosed A ∧ A.Infinite ∧ IsClosed B ∧ B.Infinite ∧
  cap A = cap B ∧ area A ≠ area B) ∧
  ∀ F : Set ℂ, IsClosed F → F.Infinite → 1 ≤ cap F → area F = 0
) := by
  intro area cap
  have harea : area = p1040Area := by
    funext F
    unfold p1040Area
    rfl
  have hcap : cap = p1040Cap := by
    funext F
    unfold p1040Cap
    apply congrArg (fun f : ℕ → ℝ≥0∞ => liminf f atTop)
    funext n
    apply congrArg (fun f : (Fin n → F) → ℝ≥0∞ => ⨆ a : Fin n → F, f a)
    funext a
    apply congrArg ENNReal.ofReal
    apply congrArg (fun x : ℝ => x ^ ((1 : ℝ) / n.choose 2))
    apply congrArg (fun s : Finset (Fin n × Fin n) =>
      ∏ p ∈ s, dist (a p.1 : ℂ) (a p.2 : ℂ))
    exact Finset.ext fun p => by
      simp
  rw [harea, hcap]
  constructor
  · rcases erdos_1040_not_determined_by_transfiniteDiam with
      ⟨F₁, F₂, hF₁_comp, hF₁_inf, hF₂_comp, hF₂_inf, hdiam, harea⟩
    refine ⟨F₁, F₂, hF₁_comp.isClosed, hF₁_inf, hF₂_comp.isClosed, hF₂_inf, ?_, ?_⟩
    · calc
        p1040Cap F₁ = ENNReal.ofReal (transfiniteDiam F₁) :=
          p1040_compact_capacity hF₁_comp hF₁_inf.nonempty
        _ = ENNReal.ofReal (transfiniteDiam F₂) :=
          congrArg ENNReal.ofReal hdiam
        _ = p1040Cap F₂ :=
          (p1040_compact_capacity hF₂_comp hF₂_inf.nonempty).symm
    · simpa only [p1040Area_eq_infLemniscateArea] using harea
  · intro F hF_closed hF_inf hcap
    by_cases hbounded : Bornology.IsBounded F
    · have hF_comp : IsCompact F :=
        Metric.isCompact_of_isClosed_isBounded hF_closed hbounded
      have hF_ne : F.Nonempty := hF_inf.nonempty
      have hcap_real :
          ENNReal.ofReal 1 ≤ ENNReal.ofReal (transfiniteDiam F) := by
        calc
          ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
          _ ≤ p1040Cap F := hcap
          _ = ENNReal.ofReal (transfiniteDiam F) :=
            p1040_compact_capacity hF_comp hF_ne
      have hdiam : 1 ≤ transfiniteDiam F :=
        (ENNReal.ofReal_le_ofReal_iff (by
          rw [transfiniteDiam_eq_compactTransfiniteDiam hF_comp hF_ne]
          exact compactTransfiniteDiam_nonneg hF_ne)).mp hcap_real
      rw [p1040Area_eq_infLemniscateArea]
      exact erdos_1040_vanishing hF_closed hF_inf hdiam
    · rw [p1040Area_eq_infLemniscateArea]
      exact infLemniscateArea_eq_zero_of_not_isBounded hbounded
