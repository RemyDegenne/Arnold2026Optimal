/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs
import Arnold2026Optimal.AC2026.Reflection
import Arnold2026Optimal.AC2026.Remark1
import Arnold2026Optimal.AC2026.Theorem1B

/-!
# Theorem 2 (b): one-sided testing against smaller means

For the laws on `[A, B]` with mean at least `μ₀` against those with mean smaller than `μ₁ < μ₀`, the
GROW e-variable is `E_{α_G}`, with `α_G` as in Theorem 2 (a), and the REGROW e-variable is `E_{α̃}`
for the unique `α̃ ∈ (α_min, α_G)` with `F_{α̃, α_min}(A) = G_{α̃, α_G}(μ₁)`, where
`α_min = (μ₀ - B)⁻¹` [AC26, Theorem 2 (b)]. Each is the only GROW, respectively REGROW,
e-variable among the coin-betting ones.

## Implementation notes

The reflection `x ↦ A + B - x` of `[A, B]` turns the problem into the one-sided problem of
Theorem 1 (b) for the means `ν₀ = A + B - μ₀ < ν₁ = A + B - μ₁`
(`Arnold2026Optimal.AC2026.Reflection`). The parameter `α̃` is therefore explicit, as in
Theorem 1 (b): it is `-oneSidedRegrowParam A B ν₀ ν₁`, the opposite of the parameter (8) of [AC26]
for `ν₀` and `ν₁`. [AC26] only characterizes it by the equation, which is the form stated here.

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
  -- The reflection `x ↦ A + B - x` gives the problem of Theorem 1 (b) for `ν₀ < ν₁`.
  set ν₀ := A + B - μ₀ with hν₀
  set ν₁ := A + B - μ₁ with hν₁
  have hA' : A < ν₀ := by linarith
  have h₀₁ : ν₀ < ν₁ := by linarith
  have hB' : ν₁ < B := by linarith
  have hS : meanLaws A B (Iic ν₀) = meanLaws A B ((fun m ↦ A + B - m) ⁻¹' Ici μ₀) := by
    congr 1
    ext m
    simp only [mem_Iic, mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  have hQ : meanLaws A B (Ioi ν₁) = meanLaws A B ((fun m ↦ A + B - m) ⁻¹' Iio μ₁) := by
    congr 1
    ext m
    simp only [mem_Ioi, mem_preimage, mem_Iio]
    constructor <;> intro h <;> linarith
  have hgrow (α : ℝ) : IsGROW (meanLaws A B (Iic ν₀)) (meanLaws A B (Ioi ν₁)) (coinBet ν₀ (-α)) ↔
      IsGROW (meanLaws A B (Ici μ₀)) (meanLaws A B (Iio μ₁)) (coinBet μ₀ α) := by
    rw [hS, hQ, isGROW_coinBet_reflect_iff]
  have hregrow (α : ℝ) :
      IsREGROW (meanLaws A B (Iic ν₀)) (meanLaws A B (Ioi ν₁)) (coinBet ν₀ (-α)) ↔
        IsREGROW (meanLaws A B (Ici μ₀)) (meanLaws A B (Iio μ₁)) (coinBet μ₀ α) := by
    rw [hS, hQ, isREGROW_coinBet_reflect_iff]
  have hG : growParam A B ν₀ ν₁ = -growParam A B μ₀ μ₁ := growParam_add_sub A B μ₀ μ₁
  obtain ⟨hgrow₁, hgrow₂, -, hregrow₁, hregrow₂⟩ := theorem_1_b hA' h₀₁ hB'
  obtain ⟨hmem, heq, -⟩ := remark_1 hA' h₀₁ hB'
  set αR := oneSidedRegrowParam A B ν₀ ν₁
  have hinv : (ν₀ - A)⁻¹ = -(μ₀ - B)⁻¹ := inv_add_sub_sub_left A B μ₀
  have hmem' : -αR ∈ Ioo (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁) := by
    rw [hG, hinv] at hmem
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have heq' : logBetRatio μ₀ (-αR) (μ₀ - B)⁻¹ A =
      logBetRatioChord A B μ₀ (-αR) (growParam A B μ₀ μ₁) μ₁ := by
    rw [← logBetRatio_sub_neg_neg (A + B), ← logBetRatioChord_add_sub_neg_neg, neg_neg, ← hinv,
      ← hG, add_sub_cancel_left]
    exact heq
  refine ⟨(hgrow _).1 (hG ▸ hgrow₁), fun α h ↦ ?_, -αR, hmem', heq', fun α' hα' h ↦ ?_,
    (hregrow _).1 (by rwa [neg_neg]), fun α' h ↦ ?_⟩
  · exact neg_injective ((hgrow₂ _ ((hgrow α).2 h)).trans hG)
  · exact (existsUnique_logBetRatio_eq_logBetRatioChord_of_lt hA h₁₀ hB
      (left_mem_Ico.2 (hA.trans h₁₀))).unique ⟨hα', h⟩ ⟨hmem', heq'⟩
  · rw [← hregrow₂ _ ((hregrow α').2 h), neg_neg]

end Arnold2026Optimal
