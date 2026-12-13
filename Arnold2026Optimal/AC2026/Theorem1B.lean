/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.EPower
import Arnold2026Optimal.AC2026.Remark1

/-!
# Theorem 1 (b): one-sided testing

For the laws on `[A, B]` with mean at most `μ₀` against those with mean larger than `μ₁ > μ₀`, the
GROW e-variable is `E_{α_G}`, with `α_G` as in Theorem 1 (a), and the REGROW e-variable is `E_{α̃}`
for the explicit `α̃ = oneSidedRegrowParam A B μ₀ μ₁ ∈ (0, α_max)` of [AC26, (8)]
[AC26, Theorem 1 (b)]. Each is the only GROW, respectively REGROW, e-variable among the
coin-betting ones.

## Main statements

* `worstEPower_coinBet_Ioi`: the worst-case e-power of `E_α` over the means larger than `μ₁` is
  `G_{α,0}(μ₁)` [AC26, proof of Theorem 1 (b)].
* `worstRelEPower_coinBet_oneSidedRegrowParam`: the worst-case relative e-power of `E_{α̃}`, the
  value of REGROW, is `-log (1 + q r)`, with `q = (B - μ₁) / (B - A)` and the `r` in (8) of [AC26].
* `worstRelEPower_coinBet_Ioi_lt`: that of every other coin-betting e-variable is smaller.
* `theorem_1_b`: the GROW and REGROW e-variables of the one-sided problem [AC26, Theorem 1 (b)].

## Implementation notes

The alternative with mean `μ₁`, the worst case of GROW and one of the two of REGROW, is not in the
set of alternatives: the bounds at `μ₁` are limits of those at the means `μ > μ₁`
(`le_logBetRatioChord_of_forall_Ioo`). The lower bound on the relative e-power of `E_{α̃}` needs no
convexity of `F_{α̃,β}` for `β ≥ α̃`: its minimum on `[A, B]`, at `B`, is a constant minorant.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ α β : ℝ}

/-! ### The alternatives with a mean close to `μ₁` -/

/-- A bound by `G_{α,β}(μ)` for every `μ` in `(μ₁, B)` is a bound by `G_{α,β}(μ₁)`, by continuity
[AC26, proof of Theorem 1 (b)]. -/
lemma le_logBetRatioChord_of_forall_Ioo (hB : μ₁ < B) {c : EReal}
    (h : ∀ μ ∈ Ioo μ₁ B, c ≤ (logBetRatioChord A B μ₀ α β μ : ℝ)) :
    c ≤ (logBetRatioChord A B μ₀ α β μ₁ : ℝ) := by
  have hc : Continuous fun μ ↦ ((logBetRatioChord A B μ₀ α β μ : ℝ) : EReal) := by
    refine continuous_coe_real_ereal.comp ?_
    unfold logBetRatioChord
    fun_prop
  refine ge_of_tendsto ((hc.tendsto μ₁).mono_left (nhdsWithin_le_nhds (s := Ioi μ₁))) ?_
  filter_upwards [Ioo_mem_nhdsGT hB] with μ hμ using h μ hμ

/-- Some alternative of mean larger than `μ₁ < B` charges the point `A`. -/
private lemma exists_mem_meanLaws_Ioi_singleton_ne_zero (hAB : A < B) (hμ₁ : μ₁ ∈ Ico A B) :
    ∃ Q ∈ meanLaws A B (Ioi μ₁), Q {(⟨A, left_mem_Icc.2 hAB.le⟩ : Icc A B)} ≠ 0 := by
  obtain ⟨μ, hμ₁μ, hμB⟩ := exists_between hμ₁.2
  refine ⟨_, endpointLaw_mem_meanLaws hAB ⟨hμ₁.1.trans hμ₁μ.le, hμB.le⟩ hμ₁μ, ?_⟩
  have h : 0 < (B - μ) / (B - A) := div_pos (sub_pos.2 hμB) (sub_pos.2 hAB)
  simp [endpointLaw, h]

private lemma one_add_inv_mul_sub_left (hA : A < μ₀) : 1 + (μ₀ - A)⁻¹ * (A - μ₀) = 0 := by
  have := (sub_pos.2 hA).ne'
  field_simp
  ring

/-! ### GROW -/

/-- **The worst-case e-power of `E_α` over the means larger than `μ₁`** is `G_{α,0}(μ₁)`, the value
at `μ₁` of the chord of `log (1 + α (· - μ₀))`, for `0 ≤ α < (μ₀ - A)⁻¹`
[AC26, proof of Theorem 1 (b)]. -/
lemma worstEPower_coinBet_Ioi (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ico A B)
    (hα : α ∈ Ico 0 (μ₀ - A)⁻¹) :
    worstEPower (meanLaws A B (Ioi μ₁)) (coinBet μ₀ α) = (logBetRatioChord A B μ₀ α 0 μ₁ : ℝ) := by
  have hAB := hA.trans hB
  have hm : (μ₀ - B)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hB)
  have hα' : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hm.trans_le hα.1, hα.2⟩
  have h0 : (0 : ℝ) ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hm, inv_pos.2 (sub_pos.2 hA)⟩
  have hpos (x : ℝ) (hx : x ∈ Icc A B) := one_add_mul_sub_pos_of_mem_Ioo hA hB hα' hx
  refine le_antisymm (le_logBetRatioChord_of_forall_Ioo hμ₁.2 fun μ hμ ↦ ?_)
    (le_worstEPower_iff.2 fun Q hQ ↦ ?_)
  · have hμ' : μ ∈ Icc A B := ⟨hμ₁.1.trans hμ.1.le, hμ.2.le⟩
    refine (worstEPower_le (endpointLaw_mem_meanLaws hAB hμ' hμ.1)).trans_eq ?_
    rw [eintegral_endpointLaw hAB hμ', log_coinBet_of_pos (hpos A (left_mem_Icc.2 hAB.le)),
      log_coinBet_of_pos (hpos B (right_mem_Icc.2 hAB.le))]
    norm_cast
    rw [logBetRatioChord, logBetRatio_zero_right, logBetRatio_zero_right]
    ring
  · obtain ⟨_, hQμ⟩ := mem_meanLaws_iff.1 hQ
    have h := logBetRatioChord_add_eintegral_log_coinBet_le hA hB hα' (Q := Q)
      (concaveOn_logBetRatio_zero_right (convex_Icc A B) hpos)
    simp only [coinBet_zero, ENNReal.log_one, eintegral_zero, add_zero] at h
    exact (EReal.coe_le_coe_iff.2
      (monotone_logBetRatioChord hA hB hα.1 hα' h0 (mem_Ioi.1 hQμ).le)).trans h

/-- The worst-case e-power of `E_α` over the means larger than `μ₁` is `-∞` for the largest
parameter `α = (μ₀ - A)⁻¹`, at which the bet vanishes at `A`. -/
lemma worstEPower_coinBet_Ioi_inv (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ico A B) :
    worstEPower (meanLaws A B (Ioi μ₁)) (coinBet μ₀ (μ₀ - A)⁻¹) = ⊥ := by
  obtain ⟨Q, hQ, hQA⟩ := exists_mem_meanLaws_Ioi_singleton_ne_zero (hA.trans hB) hμ₁
  exact worstEPower_coinBet_eq_bot hQ hQA (one_add_inv_mul_sub_left hA).le

/-- Among the parameters `α ∈ [0, (μ₀ - A)⁻¹]`, the GROW parameter `α_G` is the only maximizer of
the worst-case e-power over the means larger than `μ₁` [AC26, proof of Theorem 1 (b)]. -/
lemma worstEPower_coinBet_Ioi_lt (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B)
    (hα : α ∈ Icc 0 (μ₀ - A)⁻¹) (hne : α ≠ growParam A B μ₀ μ₁) :
    worstEPower (meanLaws A B (Ioi μ₁)) (coinBet μ₀ α) <
      worstEPower (meanLaws A B (Ioi μ₁)) (coinBet μ₀ (growParam A B μ₀ μ₁)) := by
  have h₀B := h₀₁.trans hB
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hG := growParam_mem_Ioo hA h₀B hμ₁
  have hm : (μ₀ - B)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 h₀B)
  rw [worstEPower_coinBet_Ioi hA h₀B ⟨hμ₁.1.le, hB⟩ ⟨(growParam_pos hA h₀B h₀₁).le, hG.2⟩]
  rcases hα.2.eq_or_lt with rfl | hαA
  · rw [worstEPower_coinBet_Ioi_inv hA h₀B ⟨hμ₁.1.le, hB⟩]
    exact EReal.bot_lt_coe _
  · rw [worstEPower_coinBet_Ioi hA h₀B ⟨hμ₁.1.le, hB⟩ ⟨hα.1, hαA⟩, EReal.coe_lt_coe_iff,
      ← logBetRatioChord_add hA h₀B ⟨hm.trans_le hα.1, hαA⟩ hG ⟨hm, inv_pos.2 (sub_pos.2 hA)⟩]
    linarith [logBetRatioChord_growParam_neg hA h₀B hμ₁ ⟨hm.trans_le hα.1, hαA⟩ hne]

/-! ### REGROW -/

/-- The worst-case relative e-power of the bet with the one-sided REGROW parameter is at least
`F_{α̃,α_max}(B)`: for `β ≥ α̃`, `F_{α̃,β}` is at least its value at `B`, and for `β ≤ α̃`, it is
above its chord `G_{α̃,β}`, which is nondecreasing [AC26, proof of Theorem 1 (b)]. -/
private lemma le_worstRelEPower_coinBet_oneSidedRegrowParam (hA : A < μ₀) (h₀₁ : μ₀ < μ₁)
    (hB : μ₁ < B) :
    (logBetRatio μ₀ (oneSidedRegrowParam A B μ₀ μ₁) (μ₀ - A)⁻¹ B : ℝ) ≤
      worstRelEPower (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁))
        (coinBet μ₀ (oneSidedRegrowParam A B μ₀ μ₁)) := by
  obtain ⟨hR, heq, -⟩ := remark_1 hA h₀₁ hB
  set αR := oneSidedRegrowParam A B μ₀ μ₁
  have h₀B := h₀₁.trans hB
  have hAB := hA.trans h₀B
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hG := growParam_mem_Ioo hA h₀B hμ₁
  have hG0 := growParam_pos hA h₀B h₀₁
  have hm : (μ₀ - B)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 h₀B)
  have hR' : αR ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hG.1.trans hR.1, hR.2⟩
  have hpos (x : ℝ) (hx : x ∈ Icc A B) := one_add_mul_sub_pos_of_mem_Ioo hA h₀B hR' hx
  refine coe_le_worstRelEPower_coinBet_Iic hA h₀B hR' fun μ hμ _ β hβ ↦ ?_
  have hβB (b : ℝ) (hb : b ∈ Icc 0 (μ₀ - A)⁻¹) : 0 < 1 + b * (B - μ₀) := by
    linarith [mul_nonneg hb.1 (sub_pos.2 h₀B).le]
  rcases le_total αR β with hRβ | hβR
  · -- the constant minorant `F_{α̃,β}(B)`
    refine ⟨0, fun x hx hxβ ↦ ?_⟩
    rw [zero_mul, add_zero]
    calc logBetRatio μ₀ αR (μ₀ - A)⁻¹ B ≤ logBetRatio μ₀ αR β B :=
          (strictAntiOn_logBetRatio_right h₀B (hpos B (right_mem_Icc.2 hAB.le)) hβB).antitoneOn hβ
            (right_mem_Icc.2 (inv_pos.2 (sub_pos.2 hA)).le) hβ.2
      _ ≤ logBetRatio μ₀ αR β x :=
          antitoneOn_logBetRatio (s := {x ∈ Icc A B | 0 < 1 + β * (x - μ₀)}) hRβ
            (fun y hy ↦ hpos y hy.1) (fun y hy ↦ hy.2) ⟨hx, hxβ⟩
            ⟨right_mem_Icc.2 hAB.le, hβB β hβ⟩ hx.2
  · -- the chord `G_{α̃,β}`
    have hβ' : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hm.trans_le hβ.1, hβR.trans_lt hR.2⟩
    refine ⟨(logBetRatio μ₀ αR β B - logBetRatio μ₀ αR β A) / (B - A), fun x hx _ ↦ ?_⟩
    have h₁ := logBetRatioChord_le_logBetRatio
      (concaveOn_logBetRatio (convex_Icc A B) hβ.1 hβR hpos) hAB hx
    have h₂ := logBetRatioChord_sub_logBetRatioChord A B μ₀ αR β μ x
    have h₃ := monotone_logBetRatioChord hA h₀B hβR hR' hβ' (mem_Ioi.1 hμ).le
    have h₄ := logBetRatioChord_growParam_right_le hA h₀B hμ₁ hR' hβ'
    rw [div_mul_eq_mul_div, mul_comm, ← h₂]
    linarith

/-- The point mass at `B` bounds the worst-case relative e-power of `E_α` by `F_{α,α_max}(B)`
[AC26, proof of Theorem 1 (b)]. -/
lemma worstRelEPower_coinBet_Ioi_le_logBetRatio (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ < B)
    (hα : 0 ≤ α) :
    worstRelEPower (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁)) (coinBet μ₀ α) ≤
      (logBetRatio μ₀ α (μ₀ - A)⁻¹ B : ℝ) := by
  have h₀A := inv_pos.2 (sub_pos.2 hA)
  have h₀B := sub_pos.2 hB
  exact worstRelEPower_coinBet_le_logBetRatio
    (x := ⟨B, right_mem_Icc.2 (hA.trans hB).le⟩)
    ((isEVar_coinBet_Iic_iff hA hB).2 (right_mem_Icc.2 h₀A.le)) (dirac_mem_meanLaws hμ₁)
    (by dsimp only; positivity) (by dsimp only; positivity)

/-- The laws on `{A, B}` with a mean close to `μ₁` bound the worst-case relative e-power of `E_α` by
`G_{α,β}(μ₁)`, for every `β ∈ [0, (μ₀ - A)⁻¹)` [AC26, proof of Theorem 1 (b)]. -/
lemma worstRelEPower_coinBet_Ioi_le_logBetRatioChord (hA : A < μ₀) (hB : μ₀ < B)
    (hμ₁ : μ₁ ∈ Ico A B) (hα : α ∈ Ico 0 (μ₀ - A)⁻¹) (hβ : β ∈ Ico 0 (μ₀ - A)⁻¹) :
    worstRelEPower (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁)) (coinBet μ₀ α) ≤
      (logBetRatioChord A B μ₀ α β μ₁ : ℝ) := by
  have hAB := hA.trans hB
  have h₀B := sub_pos.2 hB
  refine le_logBetRatioChord_of_forall_Ioo hμ₁.2 fun μ hμ ↦ ?_
  have hμ' : μ ∈ Icc A B := ⟨hμ₁.1.trans hμ.1.le, hμ.2.le⟩
  have hα₀ := hα.1
  have hβ₀ := hβ.1
  exact worstRelEPower_coinBet_le_logBetRatioChord hAB
    ((isEVar_coinBet_Iic_iff hA hB).2 (Ico_subset_Icc_self hβ)) hμ'
    (endpointLaw_mem_meanLaws hAB hμ' hμ.1) ((one_add_mul_sub_left_pos_iff hA).2 hα.2)
    (by positivity) ((one_add_mul_sub_left_pos_iff hA).2 hβ.2) (by positivity)

/-- **The value of REGROW for one-sided testing**: the worst-case relative e-power of the
coin-betting e-variable with the one-sided REGROW parameter is `-log (1 + q r)`, with
`q = (B - μ₁) / (B - A)` and the `r` in (8) of [AC26]. It is the common value of `F_{α̃,α_max}(B)`
and `G_{α̃,α_G}(μ₁)` [AC26, proof of Theorem 1 (b)]. -/
lemma worstRelEPower_coinBet_oneSidedRegrowParam (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B) :
    worstRelEPower (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁))
        (coinBet μ₀ (oneSidedRegrowParam A B μ₀ μ₁)) =
      ((-Real.log (1 + (B - μ₁) / (B - A) *
        ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁))) : ℝ) : EReal) := by
  have h₀B := h₀₁.trans hB
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hR := oneSidedRegrowParam_mem_Ioo hA h₀B hμ₁
  rw [← logBetRatio_oneSidedRegrowParam hA h₀B hμ₁]
  exact (worstRelEPower_coinBet_Ioi_le_logBetRatio hA h₀B hB
    ((growParam_pos hA h₀B h₀₁).trans hR.1).le).antisymm
    (le_worstRelEPower_coinBet_oneSidedRegrowParam hA h₀₁ hB)

/-- Among the parameters `α ∈ [0, (μ₀ - A)⁻¹]`, the one-sided REGROW parameter is the only maximizer
of the worst-case relative e-power over the means larger than `μ₁`
[AC26, proof of Theorem 1 (b)]. -/
lemma worstRelEPower_coinBet_Ioi_lt (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B)
    (hα : α ∈ Icc 0 (μ₀ - A)⁻¹) (hne : α ≠ oneSidedRegrowParam A B μ₀ μ₁) :
    worstRelEPower (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁)) (coinBet μ₀ α) <
      worstRelEPower (meanLaws A B (Iic μ₀)) (meanLaws A B (Ioi μ₁))
        (coinBet μ₀ (oneSidedRegrowParam A B μ₀ μ₁)) := by
  have h₀B := h₀₁.trans hB
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hG := growParam_mem_Ioo hA h₀B hμ₁
  have hG0 := growParam_pos hA h₀B h₀₁
  have hR := oneSidedRegrowParam_mem_Ioo hA h₀B hμ₁
  have h₀A := inv_pos.2 (sub_pos.2 hA)
  have hpos (b : ℝ) (hb : b ∈ Icc 0 (μ₀ - A)⁻¹) : 0 < 1 + b * (B - μ₀) := by
    linarith [mul_nonneg hb.1 (sub_pos.2 h₀B).le]
  refine lt_of_lt_of_le ?_ (le_worstRelEPower_coinBet_oneSidedRegrowParam hA h₀₁ hB)
  rcases hne.lt_or_gt with hlt | hgt
  · -- the point mass at `B`
    exact (worstRelEPower_coinBet_Ioi_le_logBetRatio hA h₀B hB hα.1).trans_lt
      (EReal.coe_lt_coe_iff.2 (strictMonoOn_logBetRatio_left h₀B
        (hpos _ (right_mem_Icc.2 h₀A.le)) hpos hα ⟨(hG0.trans hR.1).le, hR.2.le⟩ hlt))
  rcases hα.2.eq_or_lt with rfl | hαA
  · -- an alternative that charges `A`
    obtain ⟨Q, hQ, hQA⟩ := exists_mem_meanLaws_Ioi_singleton_ne_zero (hA.trans h₀B)
      (Ioo_subset_Ico_self hμ₁)
    rw [worstRelEPower_coinBet_eq_bot hQ hQA (one_add_inv_mul_sub_left hA).le]
    exact EReal.bot_lt_coe _
  · -- the laws on `{A, B}` with a mean close to `μ₁`
    rw [(remark_1 hA h₀₁ hB).2.1]
    exact (worstRelEPower_coinBet_Ioi_le_logBetRatioChord hA h₀B (Ioo_subset_Ico_self hμ₁)
      ⟨hα.1, hαA⟩ ⟨hG0.le, hG.2⟩).trans_lt (EReal.coe_lt_coe_iff.2
        (strictAntiOn_logBetRatioChord_left hA h₀B hμ₁ hG ⟨hR.1.le, hR.2⟩
          ⟨(hR.1.trans hgt).le, hαA⟩ hgt))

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
  have h₀B := h₀₁.trans hB
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hG := growParam_mem_Ioo hA h₀B hμ₁
  have hG0 := growParam_pos hA h₀B h₀₁
  have hR := oneSidedRegrowParam_mem_Ioo hA h₀B hμ₁
  have hR0 := hG0.trans hR.1
  refine ⟨(isGROW_coinBet_Iic_iff hA h₀B).2 ⟨⟨hG0.le, hG.2.le⟩, fun β hβ ↦ ?_⟩, fun α h ↦ ?_,
    ⟨hR0, hR.2⟩, (isREGROW_coinBet_Iic_iff hA h₀B).2 ⟨⟨hR0.le, hR.2.le⟩, fun β hβ ↦ ?_⟩,
    fun α h ↦ ?_⟩
  · rcases eq_or_ne β (growParam A B μ₀ μ₁) with rfl | hne
    · exact le_rfl
    · exact (worstEPower_coinBet_Ioi_lt hA h₀₁ hB hβ hne).le
  · obtain ⟨hα, hmax⟩ := (isGROW_coinBet_Iic_iff hA h₀B).1 h
    by_contra hne
    exact (hmax _ ⟨hG0.le, hG.2.le⟩).not_gt (worstEPower_coinBet_Ioi_lt hA h₀₁ hB hα hne)
  · rcases eq_or_ne β (oneSidedRegrowParam A B μ₀ μ₁) with rfl | hne
    · exact le_rfl
    · exact (worstRelEPower_coinBet_Ioi_lt hA h₀₁ hB hβ hne).le
  · obtain ⟨hα, hmax⟩ := (isREGROW_coinBet_Iic_iff hA h₀B).1 h
    by_contra hne
    exact (hmax _ ⟨hR0.le, hR.2.le⟩).not_gt (worstRelEPower_coinBet_Ioi_lt hA h₀₁ hB hα hne)

end Arnold2026Optimal
