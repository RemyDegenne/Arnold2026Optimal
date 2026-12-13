/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs

/-!
# Theorem 1 (a): testing a mean against a mean

For the laws on `[A, B]` with mean `μ₀` against those with mean `μ₁ > μ₀`, the GROW e-variable is
the coin-betting e-variable `E_{α_G}` with `α_G = (μ₁ - μ₀) / ((μ₀ - A) (B - μ₀)) ∈ (0, α_max)`, and
the REGROW e-variable is `E_{α_R}` for the unique `α_R ∈ (α_G, α_max)` with
`F_{α_R, α_max}(μ₁) = G_{α_R, α_G}(μ₁)`, where `α_max = (μ₀ - A)⁻¹` [AC26, Theorem 1 (a)]. Each is
the only GROW, respectively REGROW, e-variable among the coin-betting ones. The paper states
uniqueness of `α_R` among `α > α_G` in `[α_min, α_max]`; `α_R = α_max` is not a solution, since
`G_{α_max, α_G}(μ₁) = -∞` with the paper's conventions.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ : ℝ}

/-- **Testing a mean against a mean** [AC26, Theorem 1 (a)]. -/
theorem theorem_1_a (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B) :
    growParam A B μ₀ μ₁ ∈ Ioo 0 (μ₀ - A)⁻¹ ∧
    IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ (growParam A B μ₀ μ₁)) ∧
    (∀ α, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) →
      α = growParam A B μ₀ μ₁) ∧
    ∃ αR ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹,
      logBetRatio μ₀ αR (μ₀ - A)⁻¹ μ₁ = logBetRatioChord A B μ₀ αR (growParam A B μ₀ μ₁) μ₁ ∧
      (∀ α ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹,
        logBetRatio μ₀ α (μ₀ - A)⁻¹ μ₁ = logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ →
          α = αR) ∧
      IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ αR) ∧
      ∀ α, IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) → α = αR := by
  sorry

end Arnold2026Optimal
