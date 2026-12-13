/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs

/-!
# Theorem 2 (a): testing a mean against a smaller mean

For the laws on `[A, B]` with mean `μ₀` against those with mean `μ₁ < μ₀`, the GROW e-variable is
`E_{α_G}` with `α_G = (μ₁ - μ₀) / ((μ₀ - A) (B - μ₀)) ∈ (α_min, 0)`, and the REGROW e-variable is
`E_{α_R}` for the unique `α_R ∈ (α_min, α_G)` with `F_{α_R, α_min}(μ₁) = G_{α_R, α_G}(μ₁)`, where
`α_min = (μ₀ - B)⁻¹` [AC26, Theorem 2 (a)], the mirror image of Theorem 1 (a) that [AC26, Remark 2]
refers to. Each is the only GROW, respectively REGROW, e-variable among the coin-betting ones.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ : ℝ}

/-- **Testing a mean against a smaller mean** [AC26, Theorem 2 (a)]. -/
theorem theorem_2_a (hA : A < μ₁) (h₁₀ : μ₁ < μ₀) (hB : μ₀ < B) :
    growParam A B μ₀ μ₁ ∈ Ioo (μ₀ - B)⁻¹ 0 ∧
    IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ (growParam A B μ₀ μ₁)) ∧
    (∀ α, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) →
      α = growParam A B μ₀ μ₁) ∧
    ∃ αR ∈ Ioo (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁),
      logBetRatio μ₀ αR (μ₀ - B)⁻¹ μ₁ = logBetRatioChord A B μ₀ αR (growParam A B μ₀ μ₁) μ₁ ∧
      (∀ α ∈ Ioo (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁),
        logBetRatio μ₀ α (μ₀ - B)⁻¹ μ₁ = logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ →
          α = αR) ∧
      IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ αR) ∧
      ∀ α, IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) → α = αR := by
  sorry

end Arnold2026Optimal
