/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs

/-!
# Theorem 1 (b): one-sided testing

For the laws on `[A, B]` with mean at most `μ₀` against those with mean larger than `μ₁ > μ₀`, the
GROW e-variable is `E_{α_G}`, with `α_G` as in Theorem 1 (a), and the REGROW e-variable is `E_{α̃}`
for the explicit `α̃ = oneSidedRegrowParam A B μ₀ μ₁ ∈ (0, α_max)` of [AC26, (6)]
[AC26, Theorem 1 (b)]. Each is the only GROW, respectively REGROW, e-variable among the
coin-betting ones.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ : ℝ}

/-- **One-sided testing** [AC26, Theorem 1 (b)]. -/
theorem theorem_1_b (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B) :
    IsGROW (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁)) (coinBet μ₀ (growParam A B μ₀ μ₁)) ∧
    (∀ α, IsGROW (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁)) (coinBet μ₀ α) →
      α = growParam A B μ₀ μ₁) ∧
    oneSidedRegrowParam A B μ₀ μ₁ ∈ Ioo 0 (μ₀ - A)⁻¹ ∧
    IsREGROW (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁))
      (coinBet μ₀ (oneSidedRegrowParam A B μ₀ μ₁)) ∧
    ∀ α, IsREGROW (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁)) (coinBet μ₀ α) →
      α = oneSidedRegrowParam A B μ₀ μ₁ := by
  sorry

end Arnold2026Optimal
