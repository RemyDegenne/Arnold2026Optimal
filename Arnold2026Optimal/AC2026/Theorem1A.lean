/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs
import Arnold2026Optimal.AC2026.EPower

/-!
# Theorem 1 (a): testing a mean against a mean

For the laws on `[A, B]` with mean `μ₀` against those with mean `μ₁ > μ₀`, the GROW e-variable is
the coin-betting e-variable `E_{α_G}` with `α_G = (μ₁ - μ₀) / ((μ₀ - A) (B - μ₀)) ∈ (0, α_max)`, and
the REGROW e-variable is `E_{α_R}` for the unique `α_R ∈ (α_G, α_max)` with
`F_{α_R, α_max}(μ₁) = G_{α_R, α_G}(μ₁)`, where `α_max = (μ₀ - A)⁻¹` [AC26, Theorem 1 (a)]. Each is
the only GROW, respectively REGROW, e-variable among the coin-betting ones. The paper states
uniqueness of `α_R` among `α > α_G` in `[α_min, α_max]`; `α_R = α_max` is not a solution, since
`G_{α_max, α_G}(μ₁) = -∞` with the paper's conventions.

## Main results

* `worstEPower_coinBet_lt_growParam`: the worst-case e-power of `E_α` is strictly smaller than that
  of `E_{α_G}`, for `α ≠ α_G`.
* `coe_le_worstRelEPower_coinBet_of_le`: the worst-case relative e-power of `E_α` is at least the
  smaller of `F_{α,α_max}(μ₁)` and `G_{α,α_G}(μ₁)`.
* `theorem_1_a`: [AC26, Theorem 1 (a)].
* `exists_isGROW_forall_ne_coinBet`: some GROW e-variable is not a coin-betting one, so that the
  uniqueness of `theorem_1_a` is among the coin-betting e-variables.

## Implementation notes

For the parameters `β ≤ 0` of the bound on REGROW, the paper uses the two-point formula of its
Lemma 1. Here Jensen's inequality for the convex `F_{0,β}` compares `E_β` with the trivial bet
`E_0`, and the case `β = 0` concludes.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ α β μ : ℝ} {Q : Measure (Icc A B)}

/-! ### The extreme betting parameters -/

/-- The law on the endpoints of `[A, B]` with a mean in `(A, B)` charges `A`. -/
private lemma endpointLaw_left_ne_zero (hAB : A < B) (hμ : μ ∈ Ioo A B) :
    endpointLaw hAB.le μ {⟨A, left_mem_Icc.2 hAB.le⟩} ≠ 0 := by
  have h : 0 < (B - μ) / (B - A) := div_pos (sub_pos.2 hμ.2) (sub_pos.2 hAB)
  simp [endpointLaw, h]

/-- The law on the endpoints of `[A, B]` with a mean in `(A, B)` charges `B`. -/
private lemma endpointLaw_right_ne_zero (hAB : A < B) (hμ : μ ∈ Ioo A B) :
    endpointLaw hAB.le μ {⟨B, right_mem_Icc.2 hAB.le⟩} ≠ 0 := by
  have h : 0 < (μ - A) / (B - A) := div_pos (sub_pos.2 hμ.1) (sub_pos.2 hAB)
  simp [endpointLaw, h]

/-- For a parameter outside `(α_min, α_max)`, the bet vanishes at a point that the law on the
endpoints charges. -/
private lemma exists_endpointLaw_ne_zero (hA : A < μ₀) (hB : μ₀ < B) (hμ : μ ∈ Ioo A B)
    (hα : α ∉ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    ∃ x : Icc A B, endpointLaw (hA.trans hB).le μ {x} ≠ 0 ∧ 1 + α * ((x : ℝ) - μ₀) ≤ 0 := by
  by_cases h : α < (μ₀ - A)⁻¹
  · exact ⟨_, endpointLaw_right_ne_zero (hA.trans hB) hμ, not_lt.1 fun h' ↦
      hα ⟨(one_add_mul_sub_right_pos_iff hB).1 h', h⟩⟩
  · exact ⟨_, endpointLaw_left_ne_zero (hA.trans hB) hμ, not_lt.1 fun h' ↦
      h ((one_add_mul_sub_left_pos_iff hA).1 h')⟩

/-! ### GROW -/

/-- The worst-case e-power of `E_α` over the laws of mean `μ` is `G_{α,0}(μ)`, for
`α ∈ (α_min, α_max)`. -/
lemma worstEPower_coinBet_eq_logBetRatioChord (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hμ : μ ∈ Icc A B) :
    worstEPower (meanLaws A B {μ}) (coinBet μ₀ α) = (logBetRatioChord A B μ₀ α 0 μ : ℝ) := by
  have hAB := (hA.trans hB).le
  rw [worstEPower_coinBet_singleton hA hB (Ioo_subset_Icc_self hα) hμ,
    log_coinBet_of_pos (one_add_mul_sub_pos_of_mem_Ioo hA hB hα (left_mem_Icc.2 hAB)),
    log_coinBet_of_pos (one_add_mul_sub_pos_of_mem_Ioo hA hB hα (right_mem_Icc.2 hAB)),
    logBetRatioChord, logBetRatio_zero_right, logBetRatio_zero_right]
  norm_cast
  ring

/-- Against the laws of mean `μ₁`, the worst-case e-power of `E_α` is strictly smaller than that of
the GROW parameter, for every other `α` [AC26, proof of Theorem 1 (a)]. -/
lemma worstEPower_coinBet_lt_growParam (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B)
    (h : α ≠ growParam A B μ₀ μ₁) :
    worstEPower (meanLaws A B {μ₁}) (coinBet μ₀ α) <
      worstEPower (meanLaws A B {μ₁}) (coinBet μ₀ (growParam A B μ₀ μ₁)) := by
  have hG := growParam_mem_Ioo hA hB hμ₁
  have h0 : (0 : ℝ) ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ :=
    ⟨inv_lt_zero.2 (sub_neg.2 hB), inv_pos.2 (sub_pos.2 hA)⟩
  have hμ₁' := Ioo_subset_Icc_self hμ₁
  rw [worstEPower_coinBet_eq_logBetRatioChord hA hB hG hμ₁']
  by_cases hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹
  · rw [worstEPower_coinBet_eq_logBetRatioChord hA hB hα hμ₁', EReal.coe_lt_coe_iff,
      ← logBetRatioChord_add hA hB hα hG h0]
    linarith [logBetRatioChord_growParam_neg hA hB hμ₁ hα h]
  · obtain ⟨x, hx, hαx⟩ := exists_endpointLaw_ne_zero hA hB hμ₁ hα
    rw [worstEPower_coinBet_eq_bot (endpointLaw_mem_meanLaws (hA.trans hB) hμ₁' rfl) hx hαx]
    exact EReal.bot_lt_coe _

/-! ### REGROW -/

/-- The part of `[A, B]` where the bet `1 + β (x - μ₀)` is positive is convex. -/
private lemma convex_setOf_one_add_mul_sub_pos (A B μ₀ β : ℝ) :
    Convex ℝ {x ∈ Icc A B | 0 < 1 + β * (x - μ₀)} := by
  convert (convex_Icc A B).inter (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul β) (β * μ₀ - 1))
    using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, smul_eq_mul, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `β ≤ 0`, the e-power of `E_β` under a law of mean at least `μ₀` is at most that of the
trivial bet `E_0`, since `F_{0,β}` is convex and nonnegative at the mean. -/
lemma eintegral_log_coinBet_le_of_nonpos (hA : A < μ₀) (hB : μ₀ < B) (hβ : β ≤ 0)
    [IsProbabilityMeasure Q] (hQ : μ₀ ≤ ∫ x, (x : ℝ) ∂Q)
    (hpos : 0 < 1 + β * (∫ x, (x : ℝ) ∂Q - μ₀)) :
    ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q ≤ ∫ᵉ x, ENNReal.log (coinBet μ₀ 0 x) ∂Q := by
  have h0 : (0 : ℝ) ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ :=
    ⟨inv_lt_zero.2 (sub_neg.2 hB), inv_pos.2 (sub_pos.2 hA)⟩
  have h := logBetRatio_add_eintegral_log_coinBet_le (Q := Q) hA hB h0
    (convexOn_logBetRatio_of_nonpos (convex_setOf_one_add_mul_sub_pos A B μ₀ β) le_rfl hβ
      fun x hx ↦ hx.2)
  refine le_trans ?_ h
  have hF : 0 ≤ logBetRatio μ₀ 0 β (∫ x, (x : ℝ) ∂Q) := by
    rw [← neg_logBetRatio, logBetRatio_zero_right, Left.nonneg_neg_iff]
    exact Real.log_nonpos hpos.le (by nlinarith)
  calc ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q
      = ((0 : ℝ) : EReal) + ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q := by simp
    _ ≤ _ := by gcongr

/-- **The lower bound of REGROW.** For `α ∈ [0, α_max)`, the worst-case relative e-power of `E_α`
against the laws of mean `μ₁ > μ₀` is at least the smaller of `F_{α,α_max}(μ₁)` and
`G_{α,α_G}(μ₁)` [AC26, proof of Theorem 1 (a)]. -/
lemma coe_le_worstRelEPower_coinBet_of_le (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B)
    (hα : α ∈ Ico 0 (μ₀ - A)⁻¹) {c : ℝ} (hcF : c ≤ logBetRatio μ₀ α (μ₀ - A)⁻¹ μ₁)
    (hcG : c ≤ logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁) :
    c ≤ worstRelEPower (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) := by
  have h₀B := h₀₁.trans hB
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hm : (μ₀ - B)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 h₀B)
  have hα' : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hm.trans_le hα.1, hα.2⟩
  have hpos {β : ℝ} (hβ : β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) : 0 < 1 + β * (μ₁ - μ₀) :=
    one_add_mul_sub_pos_of_mem_Icc hA h₀B hβ hμ₁
  rw [coe_le_worstRelEPower_iff_of_isCompleteClass
    (fun _ hP ↦ measure_univ_le_one_of_mem_meanLaws hP) (isCompleteClass_coinBet_singleton hA h₀B)
    (fun _ _ ↦ le_top) fun Q (hQ : Q ∈ meanLaws A B {μ₁}) ↦
      have := (mem_meanLaws_iff.1 hQ).1
      eintegral_log_coinBet_ne_top Q μ₀ α]
  rintro Q hQ _ ⟨β, hβ, rfl⟩
  obtain ⟨_, hQμ⟩ := mem_meanLaws_iff.1 hQ
  rw [mem_singleton_iff] at hQμ
  -- for `0 ≤ β ≤ α`, the function `F_{α,β}` is concave
  have h_conc {β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
      c + ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q ≤ ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂Q := by
    refine le_trans ?_ (logBetRatioChord_add_eintegral_log_coinBet_le hA h₀B hα'
      (concaveOn_logBetRatio (convex_Icc A B) hβ0 hβα fun x hx ↦
        one_add_mul_sub_pos_of_mem_Ioo hA h₀B hα' hx))
    rw [hQμ]
    gcongr
    exact hcG.trans (logBetRatioChord_growParam_right_le hA h₀B hμ₁ hα'
      ⟨hm.trans_le hβ0, hβα.trans_lt hα.2⟩)
  rcases le_total α β with hαβ | hβα
  · -- for `α ≤ β`, it is convex
    refine le_trans ?_ (logBetRatio_add_eintegral_log_coinBet_le hA h₀B hα'
      (convexOn_logBetRatio (convex_setOf_one_add_mul_sub_pos A B μ₀ β) hα.1 hαβ
        fun x hx ↦ hx.2))
    rw [hQμ]
    gcongr
    refine hcF.trans ((strictAntiOn_logBetRatio_right h₀₁ (hpos (Ioo_subset_Icc_self hα'))
      fun β hβ ↦ hpos hβ).antitoneOn hβ (right_mem_Icc.2 (hβ.1.trans hβ.2)) hβ.2)
  rcases le_total 0 β with hβ0 | hβ0
  · exact h_conc hβ0 hβα
  · -- for `β ≤ 0`, compare with the trivial bet
    refine le_trans (add_le_add le_rfl ?_) (h_conc le_rfl hα.1)
    exact eintegral_log_coinBet_le_of_nonpos hA h₀B hβ0 (hQμ ▸ h₀₁.le) (hQμ ▸ hpos hβ)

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
  have h₀B := h₀₁.trans hB
  have hμ₁ : μ₁ ∈ Ioo A B := ⟨hA.trans h₀₁, hB⟩
  have hG := growParam_mem_Ioo hA h₀B hμ₁
  have hG0 := growParam_pos hA h₀B h₀₁
  obtain ⟨αR, ⟨hαR, hαR_eq⟩, hαR_unique⟩ :=
    existsUnique_logBetRatio_eq_logBetRatioChord hA h₀₁ hB ⟨h₀₁, hB.le⟩
  have hαR' : αR ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hG.1.trans hαR.1, hαR.2⟩
  -- the worst-case relative e-power is strictly smaller at every other parameter
  have hlt (α : ℝ) (h : α ≠ αR) :
      worstRelEPower (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ α) <
        worstRelEPower (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) (coinBet μ₀ αR) := by
    refine lt_of_lt_of_le ?_ (coe_le_worstRelEPower_coinBet_of_le hA h₀₁ hB
      ⟨(hG0.trans hαR.1).le, hαR.2⟩ le_rfl hαR_eq.le)
    have hQ := endpointLaw_mem_meanLaws (hA.trans h₀B) (Ioo_subset_Icc_self hμ₁)
      (mem_singleton μ₁)
    by_cases hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹
    swap
    · obtain ⟨x, hx, hαx⟩ := exists_endpointLaw_ne_zero hA h₀B hμ₁ hα
      rw [worstRelEPower_coinBet_eq_bot hQ hx hαx]
      exact EReal.bot_lt_coe _
    have hpos {β : ℝ} (hβ : β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) : 0 < 1 + β * (μ₁ - μ₀) :=
      one_add_mul_sub_pos_of_mem_Icc hA h₀B hβ hμ₁
    have hmax : (μ₀ - A)⁻¹ ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := right_mem_Icc.2 (hα.1.trans hα.2).le
    rcases h.lt_or_gt with h | h
    · refine (worstRelEPower_coinBet_le_logBetRatio (x := ⟨μ₁, Ioo_subset_Icc_self hμ₁⟩)
        ((isEVar_coinBet_singleton_iff hA h₀B).2 hmax) (dirac_mem_meanLaws rfl)
        (hpos (Ioo_subset_Icc_self hα)) (hpos hmax)).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      exact strictMonoOn_logBetRatio_left h₀₁ (hpos hmax)
        (fun β hβ ↦ hpos (Ioo_subset_Icc_self hβ)) hα hαR' h
    · have hA' := left_mem_Icc.2 (hA.trans h₀B).le
      have hB' := right_mem_Icc.2 (hA.trans h₀B).le
      refine (worstRelEPower_coinBet_le_logBetRatioChord (hA.trans h₀B)
        ((isEVar_coinBet_singleton_iff hA h₀B).2 (Ioo_subset_Icc_self hG))
        (Ioo_subset_Icc_self hμ₁) hQ (one_add_mul_sub_pos_of_mem_Ioo hA h₀B hα hA')
        (one_add_mul_sub_pos_of_mem_Ioo hA h₀B hα hB')
        (one_add_mul_sub_pos_of_mem_Ioo hA h₀B hG hA')
        (one_add_mul_sub_pos_of_mem_Ioo hA h₀B hG hB')).trans_lt ?_
      rw [hαR_eq, EReal.coe_lt_coe_iff]
      exact strictAntiOn_logBetRatioChord_left hA h₀B hμ₁ hG ⟨hαR.1.le, hαR.2⟩
        ⟨(hαR.1.trans h).le, hα.2⟩ h
  refine ⟨⟨hG0, hG.2⟩, ?_, fun α hα ↦ ?_, αR, hαR, hαR_eq,
    fun α hα h ↦ hαR_unique α ⟨hα, h⟩, ?_, fun α hα ↦ ?_⟩
  · refine (isGROW_coinBet_singleton_iff hA h₀B).2 ⟨Ioo_subset_Icc_self hG, fun β _ ↦ ?_⟩
    rcases eq_or_ne β (growParam A B μ₀ μ₁) with rfl | h
    · exact le_rfl
    · exact (worstEPower_coinBet_lt_growParam hA h₀B hμ₁ h).le
  · by_contra h
    exact ((isGROW_coinBet_singleton_iff hA h₀B).1 hα).2 _ (Ioo_subset_Icc_self hG) |>.not_gt
      (worstEPower_coinBet_lt_growParam hA h₀B hμ₁ h)
  · refine (isREGROW_coinBet_singleton_iff hA h₀B).2 ⟨Ioo_subset_Icc_self hαR', fun β _ ↦ ?_⟩
    rcases eq_or_ne β αR with rfl | h
    · exact le_rfl
    · exact (hlt β h).le
  · by_contra h
    exact ((isREGROW_coinBet_singleton_iff hA h₀B).1 hα).2 _ (Ioo_subset_Icc_self hαR') |>.not_gt
      (hlt α h)

/-! ### The GROW e-variable is not unique as a function -/

/-- At the mean `μ₁`, the chord of `log E_{α_G}` is strictly below `log E_{α_G}`. -/
private lemma logBetRatioChord_growParam_lt (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B) :
    logBetRatioChord A B μ₀ (growParam A B μ₀ μ₁) 0 μ₁ <
      Real.log (1 + growParam A B μ₀ μ₁ * (μ₁ - μ₀)) := by
  have h₀B := h₀₁.trans hB
  have hAB := hA.trans h₀B
  have hBA := sub_pos.2 hAB
  have hG := growParam_mem_Ioo hA h₀B ⟨hA.trans h₀₁, hB⟩
  have hG0 := growParam_pos hA h₀B h₀₁
  have h := strictConcaveOn_log_Ioi.2
    (one_add_mul_sub_pos_of_mem_Ioo hA h₀B hG (left_mem_Icc.2 hAB.le))
    (one_add_mul_sub_pos_of_mem_Ioo hA h₀B hG (right_mem_Icc.2 hAB.le))
    (by nlinarith [mul_pos hG0 hBA]) (div_pos (sub_pos.2 hB) hBA)
    (div_pos (sub_pos.2 (hA.trans h₀₁)) hBA) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [logBetRatioChord, logBetRatio_zero_right, logBetRatio_zero_right]
  convert h using 1
  · ring
  · congr 1
    field_simp
    ring

/-- **The GROW e-variable of Theorem 1 (a) is not unique as a function**: some GROW e-variable is
not a coin-betting function. It is `E_{α_G}`, lowered at the point `μ₁` to the exponential of the
chord of `log E_{α_G}`, which changes neither the e-power under the worst case, the law on `{A, B}`,
nor the worst case. The proof of Theorem 1 (a) of [AC26] says that the GROW e-variable can only be a
coin-betting one (E1 in `notes/paper-errata.md`); `theorem_1_a` states the uniqueness among
these. -/
lemma exists_isGROW_forall_ne_coinBet (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B) :
    ∃ E : Icc A B → ℝ≥0∞, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₁}) E ∧
      ∀ α, E ≠ coinBet μ₀ α := by
  classical
  have h₀B := h₀₁.trans hB
  have hAB := hA.trans h₀B
  have hμ₁ : μ₁ ∈ Icc A B := ⟨(hA.trans h₀₁).le, hB.le⟩
  have hG := growParam_mem_Ioo hA h₀B ⟨hA.trans h₀₁, hB⟩
  have hGROW := (theorem_1_a hA h₀₁ hB).2.1
  have hlt := logBetRatioChord_growParam_lt hA h₀₁ hB
  set αG := growParam A B μ₀ μ₁
  set c := logBetRatioChord A B μ₀ αG 0 μ₁ with hc
  have hpos {x : ℝ} (hx : x ∈ Icc A B) : 0 < 1 + αG * (x - μ₀) :=
    one_add_mul_sub_pos_of_mem_Ioo hA h₀B hG hx
  set E : Icc A B → ℝ≥0∞ :=
    Function.update (coinBet μ₀ αG) ⟨μ₁, hμ₁⟩ (ENNReal.ofReal (Real.exp c)) with hE
  have hEμ₁ : E ⟨μ₁, hμ₁⟩ = ENNReal.ofReal (Real.exp c) := Function.update_self ..
  have hE_ne {x : Icc A B} (hx : (x : ℝ) ≠ μ₁) : E x = coinBet μ₀ αG x :=
    Function.update_of_ne (fun h ↦ hx (congr_arg Subtype.val h)) ..
  have hEA := hE_ne (x := ⟨A, left_mem_Icc.2 hAB.le⟩) (hA.trans h₀₁).ne
  have hEB := hE_ne (x := ⟨B, right_mem_Icc.2 hAB.le⟩) hB.ne'
  have hEm : Measurable E := by
    refine (measurable_coinBet μ₀ αG).measurable_of_countable_ne
      ((countable_singleton (⟨μ₁, hμ₁⟩ : Icc A B)).mono fun x hx ↦ ?_)
    by_contra h
    exact hx (hE_ne fun h' ↦ h (Subtype.ext h')).symm
  have hEle : E ≤ coinBet μ₀ αG := by
    refine update_le_iff.2 ⟨?_, fun _ _ ↦ le_rfl⟩
    exact ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le (hpos hμ₁)).1 hlt.le)
  have hEtop (x : Icc A B) : ENNReal.log (E x) ≠ ⊤ :=
    ENNReal.log_eq_top_iff.not.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEle x))
  have hEvar : IsEVar E (meanLaws A B {μ₀}) :=
    (isEVar_meanLaws_singleton_iff hA h₀B).2 ⟨hEm, αG, Ioo_subset_Icc_self hG, hEle⟩
  refine ⟨E, (isGROW_iff.2 ⟨hEvar, fun E' hE' ↦ ((isGROW_iff.1 hGROW).2 E' hE').trans ?_⟩), ?_⟩
  · -- the worst case of `E` is the law on the endpoints, as for `E_{α_G}`
    rw [worstEPower_coinBet_singleton hA h₀B (Ioo_subset_Icc_self hG) hμ₁, ← hEA, ← hEB,
      ← eintegral_endpointLaw hAB hμ₁ fun x ↦ ENNReal.log (E x)]
    refine le_worstEPower_iff.2 fun Q hQ ↦ ?_
    obtain ⟨_, hQμ⟩ := mem_meanLaws_iff.1 hQ
    obtain ⟨C, hC, hlogC⟩ := exists_log_coinBet_le A B μ₀ αG
    have h := eintegral_endpointLaw_le (Q := Q) hAB hEm.ennreal_log
      (eintegrable_of_le (ae_of_all _ fun x ↦ (ENNReal.log_le_log (hEle x)).trans (hlogC x)) hC)
      (hEtop _) (hEtop _) fun y ↦ ?_
    · rwa [mem_singleton_iff.1 hQμ] at h
    · rw [hEA, hEB]
      by_cases hy : (y : ℝ) = μ₁
      · obtain rfl : y = ⟨μ₁, hμ₁⟩ := Subtype.ext hy
        rw [hEμ₁, ENNReal.log_ofReal_of_pos (Real.exp_pos c), Real.log_exp,
          log_coinBet_of_pos (hpos (left_mem_Icc.2 hAB.le)),
          log_coinBet_of_pos (hpos (right_mem_Icc.2 hAB.le)), hc, logBetRatioChord,
          logBetRatio_zero_right, logBetRatio_zero_right]
        refine le_of_eq ?_
        norm_cast
        ring
      · rw [hE_ne hy]
        exact chord_le_log_coinBet hA h₀B (Ioo_subset_Icc_self hG) y
  · intro α h
    -- `E` is below `E_{α_G}`, so `α = α_G`
    obtain rfl := eq_of_coinBet_le_coinBet hA h₀B (Ioo_subset_Icc_self hG) (h ▸ hEle)
    have h' := hEμ₁.symm.trans (congr_fun h _)
    rw [coinBet_apply, ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos c).le (hpos hμ₁).le] at h'
    rw [← h', Real.log_exp] at hlt
    exact lt_irrefl _ hlt

end Arnold2026Optimal
