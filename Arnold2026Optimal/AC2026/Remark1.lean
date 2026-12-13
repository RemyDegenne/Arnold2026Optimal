/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs

/-!
# Remark 1: the one-sided REGROW parameter

The REGROW parameter `α̃` of the one-sided problem [AC26, (6)] lies in `(α_G, α_max)` and is the
unique solution there of `F_{α̃, α_max}(B) = G_{α̃, α_G}(μ₁)`, where `α_max = (μ₀ - A)⁻¹`
[AC26, Remark 1]. As in Theorem 1 (a), `α = α_max` is not a solution under the paper's conventions.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ : ℝ}

/-- **The one-sided REGROW parameter solves the balancing equation** [AC26, Remark 1]. -/
theorem remark_1 (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B) :
    oneSidedRegrowParam A B μ₀ μ₁ ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹ ∧
    logBetRatio μ₀ (oneSidedRegrowParam A B μ₀ μ₁) (μ₀ - A)⁻¹ B =
      logBetRatioChord A B μ₀ (oneSidedRegrowParam A B μ₀ μ₁) (growParam A B μ₀ μ₁) μ₁ ∧
    ∀ α ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹,
      logBetRatio μ₀ α (μ₀ - A)⁻¹ B = logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ →
        α = oneSidedRegrowParam A B μ₀ μ₁ := by
  sorry

end Arnold2026Optimal
