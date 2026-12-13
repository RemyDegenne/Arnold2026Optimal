/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.CoinBetting

/-!
# The reflection of the interval

The reflection `x ↦ A + B - x` of `[A, B]` carries the laws with mean in `M` onto those with mean in
`{m | A + B - m ∈ M}`, and the coin-betting e-variable `E_{-α}` for the mean `A + B - μ₀` to `E_α`
for the mean `μ₀`. GROW and REGROW for a set of means and for its mirror image are therefore the
same problem, with `α ↦ -α`. This reduces Theorem 2 of [AC26], the case of the alternatives below
`μ₀`, to Theorem 1 of [AC26].

## Main definitions

* `reflectIcc A B`: the reflection `x ↦ A + B - x` of `[A, B]`, a measurable equivalence.

## Main statements

* `mapNull_reflectIcc_meanLaws`: the image of the laws with mean in `M`.
* `isGROW_coinBet_reflect_iff`, `isREGROW_coinBet_reflect_iff`: GROW and REGROW for the mirror
  images of the null and of the alternatives.

## Implementation notes

The invariance of `F`, `G` and of the GROW parameter is in `Arnold2026Optimal.AC2026.LogBetRatio`:
`logBetRatio_sub_neg_neg`, `logBetRatioChord_add_sub_neg_neg` and `growParam_add_sub`.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ α : ℝ} {M M' : Set ℝ}

/-- **The reflection** `x ↦ A + B - x` of `[A, B]`, as a measurable equivalence. -/
def reflectIcc (A B : ℝ) : Icc A B ≃ᵐ Icc A B :=
  MeasurableEquiv.ofInvolutive
    (fun x ↦ ⟨A + B - x, by linarith [x.property.2], by linarith [x.property.1]⟩)
    (fun x ↦ Subtype.ext (sub_sub_cancel (A + B) (x : ℝ)))
    (Measurable.subtype_mk (measurable_subtypeVal.const_sub (A + B)))

@[simp]
lemma coe_reflectIcc (x : Icc A B) : (reflectIcc A B x : ℝ) = A + B - x :=
  rfl

@[simp]
lemma reflectIcc_symm (A B : ℝ) : (reflectIcc A B).symm = reflectIcc A B :=
  rfl

@[simp]
lemma reflectIcc_reflectIcc (x : Icc A B) : reflectIcc A B (reflectIcc A B x) = x :=
  (reflectIcc A B).symm_apply_apply x

/-- The reflection exchanges the largest betting parameter and the opposite of the smallest one:
`α_max` for the mean `A + B - μ₀` is `-α_min` for the mean `μ₀`. -/
lemma inv_add_sub_sub_left (A B μ₀ : ℝ) : (A + B - μ₀ - A)⁻¹ = -(μ₀ - B)⁻¹ := by
  rw [← inv_neg]
  congr 1
  ring

/-- The mean of the image of a law on `[A, B]` by the reflection. -/
lemma integral_coe_map_reflectIcc (Q : Measure (Icc A B)) [IsProbabilityMeasure Q] :
    ∫ x, (x : ℝ) ∂(Q.map (reflectIcc A B)) = A + B - ∫ x, (x : ℝ) ∂Q := by
  simp [integral_map_equiv, integral_sub (integrable_const _) (integrable_coe_Icc Q)]

/-- The reflection carries the laws with mean in `M` onto those with mean in
`{m | A + B - m ∈ M}`. -/
lemma mapNull_reflectIcc_meanLaws (A B : ℝ) (M : Set ℝ) :
    mapNull (reflectIcc A B) (meanLaws A B M) = meanLaws A B ((fun m ↦ A + B - m) ⁻¹' M) := by
  ext Q
  rw [mem_mapNull, mem_meanLaws_iff]
  constructor
  · rintro ⟨P, ⟨_, hPM⟩, rfl⟩
    refine ⟨inferInstance, ?_⟩
    rwa [mem_preimage, integral_coe_map_reflectIcc, sub_sub_cancel]
  · rintro ⟨_, hQ⟩
    refine ⟨Q.map (reflectIcc A B), ⟨inferInstance, ?_⟩, (reflectIcc A B).map_symm_map⟩
    rwa [integral_coe_map_reflectIcc]

/-- The reflection carries the bet with parameter `-α` for the mean `A + B - μ₀` to the bet with
parameter `α` for the mean `μ₀`. -/
lemma coinBet_comp_reflectIcc (A B μ₀ α : ℝ) :
    coinBet (A + B - μ₀) (-α) ∘ reflectIcc A B = coinBet (A := A) (B := B) μ₀ α := by
  ext x
  simp only [coinBet, Function.comp_apply, coe_reflectIcc]
  congr 2
  ring

/-- **GROW for the mirror images of the null and of the alternatives**: `E_{-α}` is GROW for the
reflected problem exactly when `E_α` is GROW. -/
lemma isGROW_coinBet_reflect_iff :
    IsGROW (meanLaws A B ((fun m ↦ A + B - m) ⁻¹' M)) (meanLaws A B ((fun m ↦ A + B - m) ⁻¹' M'))
        (coinBet (A + B - μ₀) (-α)) ↔
      IsGROW (meanLaws A B M) (meanLaws A B M') (coinBet μ₀ α) := by
  rw [← mapNull_reflectIcc_meanLaws, ← mapNull_reflectIcc_meanLaws, isGROW_mapNull_iff,
    coinBet_comp_reflectIcc]

/-- **REGROW for the mirror images of the null and of the alternatives**: `E_{-α}` is REGROW for the
reflected problem exactly when `E_α` is REGROW. -/
lemma isREGROW_coinBet_reflect_iff :
    IsREGROW (meanLaws A B ((fun m ↦ A + B - m) ⁻¹' M)) (meanLaws A B ((fun m ↦ A + B - m) ⁻¹' M'))
        (coinBet (A + B - μ₀) (-α)) ↔
      IsREGROW (meanLaws A B M) (meanLaws A B M') (coinBet μ₀ α) := by
  rw [← mapNull_reflectIcc_meanLaws, ← mapNull_reflectIcc_meanLaws, isREGROW_mapNull_iff,
    coinBet_comp_reflectIcc]

end Arnold2026Optimal
