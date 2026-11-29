import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace ResearchSupport.Defs.LiLiu

noncomputable section

/-- Local GRH for the primitive characters of conductors dividing N (including 1). -/
def LocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) [NeZero d], d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The even-target singular series, Li–Liu (1.2). -/
def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
    (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- The prescribed width in Hypothesis S, equation (1.7). -/
def zeroFreeWidth (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  (h N)^2 * (Real.log N)^3 / ((N : ℝ) * singularSeries N)

end
end ResearchSupport.Defs.LiLiu
