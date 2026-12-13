/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs
import Arnold2026Optimal.AC2026.Reflection
import Arnold2026Optimal.AC2026.Theorem1A

/-!
# Theorem 2 (a): testing a mean against a smaller mean

For the laws on `[A, B]` with mean `μ₀` against those with mean `μ₁ < μ₀`, the GROW e-variable is
`E_{α_G}` with `α_G = (μ₁ - μ₀) / ((μ₀ - A) (B - μ₀)) ∈ (α_min, 0)`, and the REGROW e-variable is
`E_{α_R}` for the unique `α_R ∈ (α_min, α_G)` with `F_{α_R, α_min}(μ₁) = G_{α_R, α_G}(μ₁)`, where
`α_min = (μ₀ - B)⁻¹` [AC26, Theorem 2 (a)], the mirror image of Theorem 1 (a) that [AC26, Remark 2]
refers to. Each is the only GROW, respectively REGROW, e-variable among the coin-betting ones.

## Implementation notes

The reflection `x ↦ A + B - x` of `[A, B]` turns the problem into that of Theorem 1 (a) for the
means `ν₀ = A + B - μ₀ < ν₁ = A + B - μ₁`, with `α ↦ -α` (`Arnold2026Optimal.AC2026.Reflection`).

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
  -- The reflection `x ↦ A + B - x` gives the problem of Theorem 1 (a) for `ν₀ < ν₁`.
  set ν₀ := A + B - μ₀ with hν₀
  set ν₁ := A + B - μ₁ with hν₁
  have hA' : A < ν₀ := by linarith
  have h₀₁ : ν₀ < ν₁ := by linarith
  have hB' : ν₁ < B := by linarith
  have hM (μ : ℝ) : meanLaws A B {A + B - μ} = meanLaws A B ((fun m ↦ A + B - m) ⁻¹' {μ}) := by
    congr 1
    ext m
    simp only [mem_singleton_iff, mem_preimage]
    constructor <;> intro h <;> linarith
  have hgrow (α : ℝ) : IsGROW (meanLaws A B {ν₀}) (meanLaws A B {ν₁}) (coinBet ν₀ (-α)) ↔
      IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) := by
    rw [hM, hM, isGROW_coinBet_reflect_iff]
  have hregrow (α : ℝ) : IsREGROW (meanLaws A B {ν₀}) (meanLaws A B {ν₁}) (coinBet ν₀ (-α)) ↔
      IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) := by
    rw [hM, hM, isREGROW_coinBet_reflect_iff]
  have hG : growParam A B ν₀ ν₁ = -growParam A B μ₀ μ₁ := growParam_add_sub A B μ₀ μ₁
  have hinv : (ν₀ - A)⁻¹ = -(μ₀ - B)⁻¹ := inv_add_sub_sub_left A B μ₀
  obtain ⟨hGmem, hgrow₁, hgrow₂, αR, hmem, heq, -, hregrow₁, hregrow₂⟩ := theorem_1_a hA' h₀₁ hB'
  have hmem' : -αR ∈ Ioo (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁) := by
    rw [hG, hinv] at hmem
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have heq' : logBetRatio μ₀ (-αR) (μ₀ - B)⁻¹ μ₁ =
      logBetRatioChord A B μ₀ (-αR) (growParam A B μ₀ μ₁) μ₁ := by
    rw [← logBetRatio_sub_neg_neg (A + B), ← logBetRatioChord_add_sub_neg_neg, neg_neg, ← hinv,
      ← hG]
    exact heq
  refine ⟨?_, (hgrow _).1 (hG ▸ hgrow₁), fun α h ↦ ?_, -αR, hmem', heq', fun α hα h ↦ ?_,
    (hregrow _).1 (by rwa [neg_neg]), fun α h ↦ ?_⟩
  · rw [hG, hinv] at hGmem
    exact ⟨neg_lt_neg_iff.1 hGmem.2, neg_pos.1 hGmem.1⟩
  · exact neg_injective ((hgrow₂ _ ((hgrow α).2 h)).trans hG)
  · exact (existsUnique_logBetRatio_eq_logBetRatioChord_of_lt hA h₁₀ hB
      ⟨hA.le, h₁₀⟩).unique ⟨hα, h⟩ ⟨hmem', heq'⟩
  · rw [← hregrow₂ _ ((hregrow α).2 h), neg_neg]

end Arnold2026Optimal
