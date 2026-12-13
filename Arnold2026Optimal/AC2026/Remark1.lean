/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.LogBetRatio

/-!
# Remark 1: the one-sided REGROW parameter

The REGROW parameter `α̃` of the one-sided problem [AC26, (8)] lies in `(α_G, α_max)` and is the
unique solution there of `F_{α̃, α_max}(B) = G_{α̃, α_G}(μ₁)`, where `α_max = (μ₀ - A)⁻¹`
[AC26, Remark 1]. As in Theorem 1 (a), `α = α_max` is not a solution under the paper's conventions.

The proof computes the bet `1 + α̃ (x - μ₀)` at `A` and at `B`. Both sides of the equation are then
`-log (1 + q r)`, with `q = (B - μ₁) / (B - A)` and the `r` in (8) of [AC26]
(`logBetRatio_oneSidedRegrowParam`, `logBetRatioChord_oneSidedRegrowParam`). Uniqueness is the case
`c = B` of `existsUnique_logBetRatio_eq_logBetRatioChord`.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ : ℝ}

/-- The factor `r = p ^ (p / (1 - p))` in (8) of [AC26], for `p = (μ₁ - A) / (B - A)`, lies in
`(0, 1)`. -/
lemma rpow_div_mem_Ioo (hμ₁ : μ₁ ∈ Ioo A B) :
    ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)) ∈ Ioo (0 : ℝ) 1 := by
  have hμA := sub_pos.2 hμ₁.1
  have hμB := sub_pos.2 hμ₁.2
  have hAB : 0 < B - A := by linarith
  have hp : 0 < (μ₁ - A) / (B - A) := div_pos hμA hAB
  exact ⟨Real.rpow_pos_of_pos hp _,
    Real.rpow_lt_one hp.le ((div_lt_one hAB).2 (by linarith)) (div_pos hμA hμB)⟩

/-- The value at `A` of the bet with the one-sided REGROW parameter. -/
lemma one_add_oneSidedRegrowParam_mul_sub_left (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B) :
    1 + oneSidedRegrowParam A B μ₀ μ₁ * (A - μ₀) =
      (B - μ₁) * ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)) /
        ((B - μ₀) *
          (1 + (B - μ₁) / (B - A) * ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)))) := by
  have hr := (rpow_div_mem_Ioo hμ₁).1
  rw [oneSidedRegrowParam]
  generalize ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)) = r at hr ⊢
  have h₀A := sub_pos.2 hA
  have h₀B := sub_pos.2 hB
  have hμB := sub_pos.2 hμ₁.2
  have hAB : 0 < B - A := by linarith
  have h : 0 < B - A + (B - μ₁) * r := by positivity
  have h' : 1 + (B - μ₁) / (B - A) * r = (B - A + (B - μ₁) * r) / (B - A) := by field_simp
  rw [h']
  field_simp
  ring

/-- The value at `B` of the bet with the one-sided REGROW parameter. -/
lemma one_add_oneSidedRegrowParam_mul_sub_right (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B) :
    1 + oneSidedRegrowParam A B μ₀ μ₁ * (B - μ₀) =
      (B - A) / ((μ₀ - A) *
        (1 + (B - μ₁) / (B - A) * ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)))) := by
  have hr := (rpow_div_mem_Ioo hμ₁).1
  rw [oneSidedRegrowParam]
  generalize ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)) = r at hr ⊢
  have h₀A := sub_pos.2 hA
  have h₀B := sub_pos.2 hB
  have hμB := sub_pos.2 hμ₁.2
  have hAB : 0 < B - A := by linarith
  have h : 0 < B - A + (B - μ₁) * r := by positivity
  have h' : 1 + (B - μ₁) / (B - A) * r = (B - A + (B - μ₁) * r) / (B - A) := by field_simp
  rw [h']
  field_simp
  ring

/-- The one-sided REGROW parameter lies in `(α_G, α_max)` [AC26, Remark 1]. -/
lemma oneSidedRegrowParam_mem_Ioo (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B) :
    oneSidedRegrowParam A B μ₀ μ₁ ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹ := by
  have h₀A := sub_pos.2 hA
  have h₀B := sub_pos.2 hB
  have hμA := sub_pos.2 hμ₁.1
  have hμB := sub_pos.2 hμ₁.2
  have hAB : 0 < B - A := by linarith
  have hr := rpow_div_mem_Ioo hμ₁
  have hleft := one_add_oneSidedRegrowParam_mul_sub_left hA hB hμ₁
  generalize ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)) = r at hr hleft
  obtain ⟨hr₀, hr₁⟩ := hr
  have hq : 0 < (B - μ₁) / (B - A) := div_pos hμB hAB
  constructor
  · -- Compare the bets at `A`.
    suffices h : 1 + oneSidedRegrowParam A B μ₀ μ₁ * (A - μ₀) <
        1 + growParam A B μ₀ μ₁ * (A - μ₀) from
      lt_of_mul_lt_mul_of_nonpos_right (lt_of_add_lt_add_left h) (by linarith)
    rw [hleft, one_add_growParam_mul_sub_left hA hB, div_lt_div_iff₀ (by positivity) h₀B]
    have h : r < 1 + (B - μ₁) / (B - A) * r := by linarith [mul_pos hq hr₀]
    calc (B - μ₁) * r * (B - μ₀) = (B - μ₁) * (B - μ₀) * r := by ring
      _ < (B - μ₁) * (B - μ₀) * (1 + (B - μ₁) / (B - A) * r) := by gcongr
      _ = _ := by ring
  · rw [← one_add_mul_sub_left_pos_iff hA, hleft]
    positivity

/-- At the one-sided REGROW parameter, `F_{α,α_max}(B) = -log (1 + q r)` for the `r` in
(8) of [AC26] and `q = (B - μ₁) / (B - A)` [AC26, Remark 1]. -/
lemma logBetRatio_oneSidedRegrowParam (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B) :
    logBetRatio μ₀ (oneSidedRegrowParam A B μ₀ μ₁) (μ₀ - A)⁻¹ B =
      -Real.log (1 + (B - μ₁) / (B - A) * ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁))) := by
  have h₀A := sub_pos.2 hA
  have hμB := sub_pos.2 hμ₁.2
  have hAB : 0 < B - A := by linarith
  have hr := (rpow_div_mem_Ioo hμ₁).1
  have h : 1 + (μ₀ - A)⁻¹ * (B - μ₀) = (B - A) / (μ₀ - A) := by
    field_simp
    ring
  rw [logBetRatio, one_add_oneSidedRegrowParam_mul_sub_right hA hB hμ₁, h, ← Real.log_inv]
  generalize ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)) = r at hr ⊢
  have hqr : 0 < 1 + (B - μ₁) / (B - A) * r := by positivity
  generalize 1 + (B - μ₁) / (B - A) * r = u at hqr ⊢
  congr 1
  field_simp

/-- At the one-sided REGROW parameter, `G_{α,α_G}(μ₁) = -log (1 + q r)` for the `r` in
(8) of [AC26] and `q = (B - μ₁) / (B - A)` [AC26, Remark 1]. -/
lemma logBetRatioChord_oneSidedRegrowParam (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B) :
    logBetRatioChord A B μ₀ (oneSidedRegrowParam A B μ₀ μ₁) (growParam A B μ₀ μ₁) μ₁ =
      -Real.log (1 + (B - μ₁) / (B - A) * ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁))) := by
  have h₀A := sub_pos.2 hA
  have h₀B := sub_pos.2 hB
  have hμA := sub_pos.2 hμ₁.1
  have hμB := sub_pos.2 hμ₁.2
  have hAB : 0 < B - A := by linarith
  have hr := (rpow_div_mem_Ioo hμ₁).1
  have hlog : Real.log (((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁))) =
      (μ₁ - A) / (B - μ₁) * Real.log ((μ₁ - A) / (B - A)) :=
    Real.log_rpow (div_pos hμA hAB) _
  rw [logBetRatioChord, logBetRatio, logBetRatio,
    one_add_oneSidedRegrowParam_mul_sub_left hA hB hμ₁,
    one_add_oneSidedRegrowParam_mul_sub_right hA hB hμ₁, one_add_growParam_mul_sub_left hA hB,
    one_add_growParam_mul_sub_right hA hB]
  generalize ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁)) = r at hr hlog ⊢
  have hqr : 0 < 1 + (B - μ₁) / (B - A) * r := by positivity
  generalize 1 + (B - μ₁) / (B - A) * r = u at hqr ⊢
  have h₁ : (B - μ₁) * r / ((B - μ₀) * u) / ((B - μ₁) / (B - μ₀)) = r / u := by field_simp
  have h₂ : (B - A) / ((μ₀ - A) * u) / ((μ₁ - A) / (μ₀ - A)) = ((μ₁ - A) / (B - A))⁻¹ / u := by
    field_simp
  rw [h₁, h₂, Real.log_div hr.ne' hqr.ne', Real.log_div (by positivity) hqr.ne', Real.log_inv, hlog]
  field_simp
  ring

/-- **The one-sided REGROW parameter solves the balancing equation** [AC26, Remark 1]. -/
theorem remark_1 (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B) :
    oneSidedRegrowParam A B μ₀ μ₁ ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹ ∧
    logBetRatio μ₀ (oneSidedRegrowParam A B μ₀ μ₁) (μ₀ - A)⁻¹ B =
      logBetRatioChord A B μ₀ (oneSidedRegrowParam A B μ₀ μ₁) (growParam A B μ₀ μ₁) μ₁ ∧
    ∀ α ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹,
      logBetRatio μ₀ α (μ₀ - A)⁻¹ B = logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ →
        α = oneSidedRegrowParam A B μ₀ μ₁ := by
  have h₀B := h₀₁.trans hB
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hmem := oneSidedRegrowParam_mem_Ioo hA h₀B hμ₁
  have heq := (logBetRatio_oneSidedRegrowParam hA h₀B hμ₁).trans
    (logBetRatioChord_oneSidedRegrowParam hA h₀B hμ₁).symm
  exact ⟨hmem, heq, fun α hα h ↦ (existsUnique_logBetRatio_eq_logBetRatioChord hA h₀₁ hB
    (right_mem_Ioc.2 h₀B)).unique ⟨hα, h⟩ ⟨hmem, heq⟩⟩

end Arnold2026Optimal
