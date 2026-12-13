/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs
import Arnold2026Optimal.AC2026.TwoSided

/-!
# Theorem 1 (c): two-sided testing

For the laws on `[A, B]` with mean `μ₀` against those with mean different from `μ₀`, the GROW
e-variable is the constant `1`, and the REGROW e-variable is `E_{α̂}` for
`α̂ = ((A + B) / 2 - μ₀) / ((μ₀ - A) (B - μ₀)) ∈ [α_min, α_max]` [AC26, Theorem 1 (c)]. The same
holds against the laws with mean at distance larger than `δ` from `μ₀`, for every `δ > 0` with
`[μ₀ - δ, μ₀ + δ] ⊆ (A, B)`. In each case, the constant `1 = E_0` and `E_{α̂}` are the only GROW,
respectively REGROW, e-variables among the coin-betting ones.

## Implementation notes

The paper only assumes `(μ₀ - δ, μ₀ + δ) ⊆ (A, B)`, for the open interval, which also allows
`δ = min (μ₀ - A) (B - μ₀)`. Its claim is false for this `δ`: see the entry E2 of
`notes/paper-errata.md`, and `not_forall_isGROW_coinBet_abs_sub` and `not_isGROW_one_abs_sub` in
`AC2026/TwoSided.lean`. The proof is in that file.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ : ℝ}

/-- **Two-sided testing** [AC26, Theorem 1 (c)], with the condition on `δ` corrected: the paper
assumes `(μ₀ - δ, μ₀ + δ) ⊆ (A, B)`, with which the claim is false for `δ = min (μ₀ - A) (B - μ₀)`,
instead of `[μ₀ - δ, μ₀ + δ] ⊆ (A, B)`. -/
theorem theorem_1_c (hA : A < μ₀) (hB : μ₀ < B) :
    twoSidedRegrowParam A B μ₀ ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ ∧
    IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (fun _ ↦ 1) ∧
    (∀ α, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (coinBet μ₀ α) → α = 0) ∧
    IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (coinBet μ₀ (twoSidedRegrowParam A B μ₀)) ∧
    (∀ α, IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (coinBet μ₀ α) →
      α = twoSidedRegrowParam A B μ₀) ∧
    ∀ δ > 0, Icc (μ₀ - δ) (μ₀ + δ) ⊆ Ioo A B →
      IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|}) (fun _ ↦ 1) ∧
      (∀ α, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|}) (coinBet μ₀ α) →
        α = 0) ∧
      IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|})
        (coinBet μ₀ (twoSidedRegrowParam A B μ₀)) ∧
      ∀ α, IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|}) (coinBet μ₀ α) →
        α = twoSidedRegrowParam A B μ₀ := by
  obtain ⟨hG, hG', hR, hR'⟩ := isGROW_isREGROW_compl_singleton hA hB
  exact ⟨Ioo_subset_Icc_self (twoSidedRegrowParam_mem_Ioo hA hB), hG, hG', hR, hR',
    fun _ hδ h ↦ isGROW_isREGROW_abs_sub hA hB hδ h⟩

end Arnold2026Optimal
