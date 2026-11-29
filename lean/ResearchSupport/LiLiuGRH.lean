import ResearchSupport.Defs.LiLiu
import ResearchSupport.GRH

/-- Specialize the project's primitive-character theorem to the divisors of one modulus. -/
theorem ResearchSupport.liLiuLocalGRH (N : ℕ) : ResearchSupport.Defs.LiLiu.LocalGRH N := by
  intro d hd _ χ hχ s hs₀ hs₁ hzero
  exact LFunction_eq_zero_re_of_isPrimitive d χ hχ s hs₀ hs₁ hzero
