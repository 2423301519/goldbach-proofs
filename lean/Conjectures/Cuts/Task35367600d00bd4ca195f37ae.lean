import Mathlib
import Conjectures.Cuts.Task6f12aa5e951b69594961b022
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

open private Psi14.rangeB from Conjectures.Cuts.Task67355b135a5a1ae0ca134930
open private Psi14.rangeC from Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

theorem Conjectures.Cuts.Task35367600d00bd4ca195f37ae : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hlo _ hhi
  constructor
  · by_cases hx : x ≤ (10 : ℝ) ^ (11 : ℕ)
    · exact Conjectures.Cuts.Task6f12aa5e951b69594961b022 x hx hlo hhi
    · have hlo' : ((49863999504 : ℕ) : ℝ) ≤ x :=
        (by norm_num : ((49863999504 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (11 : ℕ)).trans
          (le_of_lt (lt_of_not_ge hx))
      have hhi' : x ≤ (Psi14.B : ℝ) := hhi.trans (by norm_num [Psi14.B])
      exact (W11bLeaf.both.comp (Psi12.range4.comp (Psi13.range4.comp
        (Psi14.rangeA.comp (Psi14.rangeB.comp Psi14.rangeC))))) x hlo' hhi'
  · exact (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans hlo
