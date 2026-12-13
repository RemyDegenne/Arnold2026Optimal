/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs

/-!
# Theorem 2 (b): one-sided testing against smaller means

For the laws on `[A, B]` with mean at least `μ₀` against those with mean smaller than `μ₁ < μ₀`, the
GROW e-variable is `E_{α_G}`, with `α_G` as in Theorem 2 (a), and the REGROW e-variable is `E_{α̃}`
for the unique `α̃ ∈ (α_min, α_G)` with `F_{α̃, α_min}(A) = G_{α̃, α_G}(μ₁)`, where
`α_min = (μ₀ - B)⁻¹` [AC26, Theorem 2 (b)]. Each is the only GROW, respectively REGROW,
e-variable among the coin-betting ones.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ : ℝ}

/-- **One-sided testing against smaller means** [AC26, Theorem 2 (b)]. -/
theorem theorem_2_b (hA : A < μ₁) (h₁₀ : μ₁ < μ₀) (hB : μ₀ < B) :
    IsGROW (meanLaws A B (Ici μ₀)) (meanLaws A B (Iio μ₁)) (coinBet μ₀ (growParam A B μ₀ μ₁)) ∧
    (∀ α, IsGROW (meanLaws A B (Ici μ₀)) (meanLaws A B (Iio μ₁)) (coinBet μ₀ α) →
      α = growParam A B μ₀ μ₁) ∧
    ∃ α ∈ Ioo (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁),
      logBetRatio μ₀ α (μ₀ - B)⁻¹ A = logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ ∧
      (∀ α' ∈ Ioo (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁),
        logBetRatio μ₀ α' (μ₀ - B)⁻¹ A = logBetRatioChord A B μ₀ α' (growParam A B μ₀ μ₁) μ₁ →
          α' = α) ∧
      IsREGROW (meanLaws A B (Ici μ₀)) (meanLaws A B (Iio μ₁)) (coinBet μ₀ α) ∧
      ∀ α', IsREGROW (meanLaws A B (Ici μ₀)) (meanLaws A B (Iio μ₁)) (coinBet μ₀ α') →
        α' = α := by
  sorry

end Arnold2026Optimal
