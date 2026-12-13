/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.EPower
public import Arnold2026Optimal.AC2026.LogBetRatio

/-!
# Two-sided testing: the proof of Theorem 1 (c)

The null is the set of laws on `[A, B]` with mean `μ₀`, and the alternatives are the laws with mean
in a set `M` that contains both endpoints `A` and `B`. The point masses at `A` and `B` are then
alternatives, and they are the worst cases of REGROW: the constant `1` is GROW and `E_{α̂}` is
REGROW, with the value `-log 2`, whatever the rest of `M` is. This gives Theorem 1 (c) of [AC26] for
`M = {μ₀}ᶜ`, and for `M = {μ | δ < |μ - μ₀|}` when `[μ₀ - δ, μ₀ + δ] ⊆ (A, B)`.

The paper only assumes `(μ₀ - δ, μ₀ + δ) ⊆ (A, B)`, which also allows `δ = min (μ₀ - A) (B - μ₀)`.
The claim is false for this `δ`, since `A` or `B` is then not in `M`: if `μ₀` is the middle of
`[A, B]`, there is no alternative and every e-variable is GROW
(`not_forall_isGROW_coinBet_abs_sub`), and if not, the alternative is one-sided and the constant `1`
is not GROW (`not_isGROW_one_abs_sub`). See `notes/paper-errata.md`.

## Main statements

* `isGROW_one_of_mem`, `eq_zero_of_isGROW_coinBet`: the constant `1` is GROW, and is the only such
  coin-betting e-variable.
* `isREGROW_coinBet_twoSidedRegrowParam`, `eq_twoSidedRegrowParam_of_isREGROW_coinBet`: `E_{α̂}` is
  REGROW, and is the only such coin-betting e-variable.
* `worstRelEPower_coinBet_twoSidedRegrowParam`: the value `-log 2` of REGROW.
* `isGROW_isREGROW_compl_singleton`: the result against the laws of mean different from `μ₀`.
* `isGROW_isREGROW_abs_sub`: the corrected result against the laws of mean at distance more than
  `δ` from `μ₀`.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ α δ : ℝ} {M : Set ℝ}

/-! ### GROW -/

/-- A coin-betting e-variable `E_α` with `α ≠ 0` has a negative worst-case e-power when the point
masses at `A` and at `B` are alternatives: it loses at `A` if `α > 0`, and at `B` if `α < 0`
[AC26, proof of Theorem 1 (c)]. -/
lemma worstEPower_coinBet_neg (hA : A < μ₀) (hB : μ₀ < B) (hMA : A ∈ M) (hMB : B ∈ M)
    (hα : α ≠ 0) : worstEPower (meanLaws A B M) (coinBet μ₀ α) < 0 := by
  have hAB := (hA.trans hB).le
  -- a point of `M` where the bet is below `1`
  obtain ⟨x, hxM, hx⟩ : ∃ x : Icc A B, (x : ℝ) ∈ M ∧ α * ((x : ℝ) - μ₀) < 0 := by
    rcases hα.lt_or_gt with h | h
    · exact ⟨⟨B, right_mem_Icc.2 hAB⟩, hMB, mul_neg_of_neg_of_pos h (sub_pos.2 hB)⟩
    · exact ⟨⟨A, left_mem_Icc.2 hAB⟩, hMA, mul_neg_of_pos_of_neg h (sub_neg.2 hA)⟩
  refine (worstEPower_le (dirac_mem_meanLaws hxM)).trans_lt ?_
  rw [eintegral_dirac, ENNReal.log_lt_zero_iff, coinBet_apply, ENNReal.ofReal_lt_one]
  linarith

/-- **The constant `1` is GROW** for the mean `μ₀` against the laws with mean in `M`, when `M`
contains `A` and `B` [AC26, Theorem 1 (c)]. -/
lemma isGROW_one_of_mem (hA : A < μ₀) (hB : μ₀ < B) (hMA : A ∈ M) (hMB : B ∈ M) :
    IsGROW (meanLaws A B {μ₀}) (meanLaws A B M) (fun _ ↦ 1) := by
  rw [← coinBet_zero μ₀, isGROW_coinBet_singleton_iff hA hB]
  refine ⟨⟨(inv_lt_zero.2 (sub_neg.2 hB)).le, (inv_pos.2 (sub_pos.2 hA)).le⟩, fun β _ ↦ ?_⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · exact le_rfl
  refine (worstEPower_coinBet_neg hA hB hMA hMB hβ).le.trans (le_worstEPower_iff.2 fun Q _ ↦ ?_)
  simp

/-- The constant `1 = E_0` is the only GROW e-variable among the coin-betting ones, when `M`
contains `A` and `B` [AC26, Theorem 1 (c)]. -/
lemma eq_zero_of_isGROW_coinBet (hA : A < μ₀) (hB : μ₀ < B) (hMA : A ∈ M) (hMB : B ∈ M)
    (h : IsGROW (meanLaws A B {μ₀}) (meanLaws A B M) (coinBet μ₀ α)) : α = 0 := by
  by_contra hα
  have h1 := h.2 _ (isGROW_one_of_mem hA hB hMA hMB).1
  refine (h1.trans_lt (worstEPower_coinBet_neg hA hB hMA hMB hα)).not_ge
    (le_worstEPower_iff.2 fun Q _ ↦ ?_)
  simp

/-! ### REGROW -/

/-- `-log 2` is a lower bound on `F_{α̂,β}` on `[A, B]`, for every betting parameter `β`
[AC26, proof of Theorem 1 (c)]: `F_{α̂,β}` is monotone, so that it is at least its value at `A` or
at `B`, where the worst `β` is `α_min`, respectively `α_max`. -/
lemma neg_log_two_le_logBetRatio_twoSidedRegrowParam (hA : A < μ₀) (hB : μ₀ < B) {β x : ℝ}
    (hβ : β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hx : x ∈ Icc A B) (hβx : 0 < 1 + β * (x - μ₀)) :
    -Real.log 2 ≤ logBetRatio μ₀ (twoSidedRegrowParam A B μ₀) β x := by
  have hAB := hA.trans hB
  have hα := twoSidedRegrowParam_mem_Ioo hA hB
  have hlt := hα.1.trans hα.2
  have hαs (y : ℝ) (hy : y ∈ Icc A B) := one_add_mul_sub_pos_of_mem_Ioo hA hB hα hy
  rcases le_total β (twoSidedRegrowParam A B μ₀) with h | h
  · -- the value at `A`
    have hβA : 0 < 1 + β * (A - μ₀) := (one_add_mul_sub_left_pos_iff hA).2 (h.trans_lt hα.2)
    rw [← logBetRatio_twoSidedRegrowParam_left hA hB]
    refine ((strictMonoOn_logBetRatio_right (s := Iio (μ₀ - A)⁻¹) hA (hαs A (left_mem_Icc.2 hAB.le))
      fun γ hγ ↦ (one_add_mul_sub_left_pos_iff hA).2 hγ).monotoneOn hlt (h.trans_lt hα.2)
      hβ.1).trans ?_
    refine monotoneOn_logBetRatio (s := {y ∈ Icc A B | 0 < 1 + β * (y - μ₀)}) h
      (fun y hy ↦ hαs y hy.1) (fun y hy ↦ hy.2) ⟨left_mem_Icc.2 hAB.le, hβA⟩ ⟨hx, hβx⟩ hx.1
  · -- the value at `B`
    have hβB : 0 < 1 + β * (B - μ₀) := (one_add_mul_sub_right_pos_iff hB).2 (hα.1.trans_le h)
    rw [← logBetRatio_twoSidedRegrowParam_right hA hB]
    refine ((strictAntiOn_logBetRatio_right (s := Ioi (μ₀ - B)⁻¹) hB
      (hαs B (right_mem_Icc.2 hAB.le)) fun γ hγ ↦
      (one_add_mul_sub_right_pos_iff hB).2 hγ).antitoneOn (hα.1.trans_le h) hlt hβ.2).trans ?_
    exact antitoneOn_logBetRatio (s := {y ∈ Icc A B | 0 < 1 + β * (y - μ₀)}) h
      (fun y hy ↦ hαs y hy.1) (fun y hy ↦ hy.2) ⟨hx, hβx⟩ ⟨right_mem_Icc.2 hAB.le, hβB⟩ hx.2

/-- The worst-case relative e-power of `E_{α̂}` is at least `-log 2`, for every set `M` of means
[AC26, proof of Theorem 1 (c)]. -/
lemma neg_log_two_le_worstRelEPower_coinBet_twoSidedRegrowParam (hA : A < μ₀) (hB : μ₀ < B)
    (M : Set ℝ) : ((-Real.log 2 : ℝ) : EReal) ≤
      worstRelEPower (meanLaws A B {μ₀}) (meanLaws A B M)
        (coinBet μ₀ (twoSidedRegrowParam A B μ₀)) := by
  refine coe_le_worstRelEPower_coinBet_singleton hA hB (twoSidedRegrowParam_mem_Ioo hA hB)
    fun _ _ _ β hβ ↦ ⟨0, fun x hx hβx ↦ ?_⟩
  simpa using neg_log_two_le_logBetRatio_twoSidedRegrowParam hA hB hβ hx hβx

/-- The worst-case relative e-power of a coin-betting e-variable other than `E_{α̂}` is less than
`-log 2`, when `M` contains `A` and `B` [AC26, proof of Theorem 1 (c)]. -/
lemma worstRelEPower_coinBet_lt_neg_log_two (hA : A < μ₀) (hB : μ₀ < B) (hMA : A ∈ M)
    (hMB : B ∈ M) (hα : α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hne : α ≠ twoSidedRegrowParam A B μ₀) :
    worstRelEPower (meanLaws A B {μ₀}) (meanLaws A B M) (coinBet μ₀ α) <
      ((-Real.log 2 : ℝ) : EReal) := by
  have hAB := (hA.trans hB).le
  have hα' := twoSidedRegrowParam_mem_Ioo hA hB
  have hlt := hα'.1.trans hα'.2
  rcases hne.lt_or_gt with h | h
  · -- the point mass at `B`, against `E_{α_max}`
    have hQ : Measure.dirac ⟨B, right_mem_Icc.2 hAB⟩ ∈ meanLaws A B M := dirac_mem_meanLaws hMB
    rcases hα.1.eq_or_lt with h0 | h0
    · rw [worstRelEPower_coinBet_eq_bot (x := ⟨B, right_mem_Icc.2 hAB⟩) hQ (by simp)
        (not_lt.1 fun h' ↦ h0.not_lt ((one_add_mul_sub_right_pos_iff hB).1 h'))]
      exact EReal.bot_lt_coe _
    have hpos (γ : ℝ) (hγ : γ ∈ Ioi (μ₀ - B)⁻¹) := (one_add_mul_sub_right_pos_iff hB).2 hγ
    refine (worstRelEPower_coinBet_le_logBetRatio
      ((isEVar_coinBet_singleton_iff hA hB).2 ⟨hlt.le, le_rfl⟩) hQ (hpos _ h0)
      (hpos _ hlt)).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
    rw [← logBetRatio_twoSidedRegrowParam_right hA hB]
    exact strictMonoOn_logBetRatio_left hB (hpos _ hlt) hpos h0 hα'.1 h
  · -- the point mass at `A`, against `E_{α_min}`
    have hQ : Measure.dirac ⟨A, left_mem_Icc.2 hAB⟩ ∈ meanLaws A B M := dirac_mem_meanLaws hMA
    rcases hα.2.eq_or_lt with h0 | h0
    · rw [worstRelEPower_coinBet_eq_bot (x := ⟨A, left_mem_Icc.2 hAB⟩) hQ (by simp)
        (not_lt.1 fun h' ↦ h0.not_lt ((one_add_mul_sub_left_pos_iff hA).1 h'))]
      exact EReal.bot_lt_coe _
    have hpos (γ : ℝ) (hγ : γ ∈ Iio (μ₀ - A)⁻¹) := (one_add_mul_sub_left_pos_iff hA).2 hγ
    refine (worstRelEPower_coinBet_le_logBetRatio
      ((isEVar_coinBet_singleton_iff hA hB).2 ⟨le_rfl, hlt.le⟩) hQ (hpos _ h0)
      (hpos _ hlt)).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
    rw [← logBetRatio_twoSidedRegrowParam_left hA hB]
    exact strictAntiOn_logBetRatio_left hA (hpos _ hlt) hpos hα'.2 h0 h

/-- **`E_{α̂}` is REGROW** for the mean `μ₀` against the laws with mean in `M`, when `M` contains
`A` and `B` [AC26, Theorem 1 (c)]. -/
lemma isREGROW_coinBet_twoSidedRegrowParam (hA : A < μ₀) (hB : μ₀ < B) (hMA : A ∈ M)
    (hMB : B ∈ M) : IsREGROW (meanLaws A B {μ₀}) (meanLaws A B M)
      (coinBet μ₀ (twoSidedRegrowParam A B μ₀)) := by
  rw [isREGROW_coinBet_singleton_iff hA hB]
  refine ⟨Ioo_subset_Icc_self (twoSidedRegrowParam_mem_Ioo hA hB), fun β hβ ↦ ?_⟩
  rcases eq_or_ne β (twoSidedRegrowParam A B μ₀) with rfl | hne
  · exact le_rfl
  · exact (worstRelEPower_coinBet_lt_neg_log_two hA hB hMA hMB hβ hne).le.trans
      (neg_log_two_le_worstRelEPower_coinBet_twoSidedRegrowParam hA hB M)

/-- `E_{α̂}` is the only REGROW e-variable among the coin-betting ones, when `M` contains `A` and
`B` [AC26, Theorem 1 (c)]. -/
lemma eq_twoSidedRegrowParam_of_isREGROW_coinBet (hA : A < μ₀) (hB : μ₀ < B) (hMA : A ∈ M)
    (hMB : B ∈ M) (h : IsREGROW (meanLaws A B {μ₀}) (meanLaws A B M) (coinBet μ₀ α)) :
    α = twoSidedRegrowParam A B μ₀ := by
  by_contra hne
  obtain ⟨hα, h⟩ := (isREGROW_coinBet_singleton_iff hA hB).1 h
  exact (((neg_log_two_le_worstRelEPower_coinBet_twoSidedRegrowParam hA hB M).trans
    (h _ (Ioo_subset_Icc_self (twoSidedRegrowParam_mem_Ioo hA hB)))).trans_lt
      (worstRelEPower_coinBet_lt_neg_log_two hA hB hMA hMB hα hne)).false

/-- **The value of REGROW** for two-sided testing is `-log 2`, as soon as `M` contains `A`
[AC26, proof of Theorem 1 (c)]. -/
lemma worstRelEPower_coinBet_twoSidedRegrowParam (hA : A < μ₀) (hB : μ₀ < B) (hMA : A ∈ M) :
    worstRelEPower (meanLaws A B {μ₀}) (meanLaws A B M)
      (coinBet μ₀ (twoSidedRegrowParam A B μ₀)) = ((-Real.log 2 : ℝ) : EReal) := by
  have hAB := (hA.trans hB).le
  have hα := twoSidedRegrowParam_mem_Ioo hA hB
  have hlt := hα.1.trans hα.2
  refine le_antisymm ?_ (neg_log_two_le_worstRelEPower_coinBet_twoSidedRegrowParam hA hB M)
  rw [← logBetRatio_twoSidedRegrowParam_left hA hB]
  exact worstRelEPower_coinBet_le_logBetRatio (x := ⟨A, left_mem_Icc.2 hAB⟩)
    ((isEVar_coinBet_singleton_iff hA hB).2 ⟨le_rfl, hlt.le⟩) (dirac_mem_meanLaws hMA)
    ((one_add_mul_sub_left_pos_iff hA).2 hα.2) ((one_add_mul_sub_left_pos_iff hA).2 hlt)

/-! ### The alternatives of Theorem 1 (c) -/

/-- **Two-sided testing** against the laws of mean different from `μ₀` [AC26, Theorem 1 (c)]: the
constant `1` is GROW, `E_{α̂}` is REGROW, and they are the only ones among the coin-betting
e-variables. -/
lemma isGROW_isREGROW_compl_singleton (hA : A < μ₀) (hB : μ₀ < B) :
    IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (fun _ ↦ 1) ∧
    (∀ α, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (coinBet μ₀ α) → α = 0) ∧
    IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (coinBet μ₀ (twoSidedRegrowParam A B μ₀)) ∧
    ∀ α, IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ₀}ᶜ) (coinBet μ₀ α) →
      α = twoSidedRegrowParam A B μ₀ :=
  ⟨isGROW_one_of_mem hA hB hA.ne hB.ne',
    fun _ ↦ eq_zero_of_isGROW_coinBet hA hB hA.ne hB.ne',
    isREGROW_coinBet_twoSidedRegrowParam hA hB hA.ne hB.ne',
    fun _ ↦ eq_twoSidedRegrowParam_of_isREGROW_coinBet hA hB hA.ne hB.ne'⟩

/-- The endpoints `A` and `B` are at distance more than `δ` from `μ₀` when
`[μ₀ - δ, μ₀ + δ] ⊆ (A, B)`. -/
lemma lt_abs_sub_endpoints_of_Icc_subset (hδ : 0 < δ) (h : Icc (μ₀ - δ) (μ₀ + δ) ⊆ Ioo A B) :
    δ < |A - μ₀| ∧ δ < |B - μ₀| := by
  have h1 := (h (left_mem_Icc.2 (by linarith))).1
  have h2 := (h (right_mem_Icc.2 (by linarith))).2
  exact ⟨lt_abs.2 (.inr (by linarith)), lt_abs.2 (.inl (by linarith))⟩

/-- **Two-sided testing** against the laws of mean at distance more than `δ` from `μ₀`
[AC26, Theorem 1 (c)], in corrected form: the paper assumes `(μ₀ - δ, μ₀ + δ) ⊆ (A, B)`, with which
the claim is false for `δ = min (μ₀ - A) (B - μ₀)`, instead of `[μ₀ - δ, μ₀ + δ] ⊆ (A, B)`. -/
lemma isGROW_isREGROW_abs_sub (hA : A < μ₀) (hB : μ₀ < B) (hδ : 0 < δ)
    (h : Icc (μ₀ - δ) (μ₀ + δ) ⊆ Ioo A B) :
    IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|}) (fun _ ↦ 1) ∧
    (∀ α, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|}) (coinBet μ₀ α) →
      α = 0) ∧
    IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|})
      (coinBet μ₀ (twoSidedRegrowParam A B μ₀)) ∧
    ∀ α, IsREGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|}) (coinBet μ₀ α) →
      α = twoSidedRegrowParam A B μ₀ := by
  obtain ⟨hMA, hMB⟩ := lt_abs_sub_endpoints_of_Icc_subset hδ h
  exact ⟨isGROW_one_of_mem hA hB hMA hMB, fun _ ↦ eq_zero_of_isGROW_coinBet hA hB hMA hMB,
    isREGROW_coinBet_twoSidedRegrowParam hA hB hMA hMB,
    fun _ ↦ eq_twoSidedRegrowParam_of_isREGROW_coinBet hA hB hMA hMB⟩

/-! ### The boundary case, where the claim of the paper is false -/

/-- **Theorem 1 (c) of [AC26] is false for `δ = μ₀ - A = B - μ₀`**: on `[0, 1]`, with
`μ₀ = δ = 1 / 2`, the interval `(μ₀ - δ, μ₀ + δ)` is contained in `(0, 1)`, but no law has a mean at
distance more than `δ` from `μ₀`, so that `E_1` is GROW as well as `E_0 = 1`. -/
lemma not_forall_isGROW_coinBet_abs_sub :
    ¬ ∀ A B μ₀ : ℝ, A < μ₀ → μ₀ < B → ∀ δ > 0, Ioo (μ₀ - δ) (μ₀ + δ) ⊆ Ioo A B →
      ∀ α, IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | δ < |μ - μ₀|}) (coinBet μ₀ α) →
        α = 0 := by
  intro h
  have hempty : meanLaws (0 : ℝ) 1 {μ | 1 / 2 < |μ - 1 / 2|} = ∅ := by
    refine eq_empty_of_forall_notMem fun Q hQ ↦ ?_
    obtain ⟨_, hQ⟩ := mem_meanLaws_iff.1 hQ
    have hm := integral_coe_mem_Icc Q
    exact (mem_ofPred_eq ▸ hQ).not_ge (abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  refine one_ne_zero (h 0 1 (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (Ioo_subset_Ioo (by norm_num) (by norm_num)) 1 ?_)
  rw [hempty, isGROW_coinBet_singleton_iff (by norm_num) (by norm_num)]
  exact ⟨by norm_num, by simp⟩

/-- **Theorem 1 (c) of [AC26] is false for `δ = μ₀ - A < B - μ₀`**: the alternatives are then the
laws of mean larger than `μ₁ = μ₀ + δ`, and the constant `1` is not GROW, since the GROW e-variable
for the mean `μ₁` has a positive worst-case e-power. -/
lemma not_isGROW_one_abs_sub (hA : A < μ₀) (h : μ₀ - A < B - μ₀) :
    ¬ IsGROW (meanLaws A B {μ₀}) (meanLaws A B {μ | μ₀ - A < |μ - μ₀|}) (fun _ ↦ 1) := by
  intro hG
  have hB : μ₀ < B := by linarith
  have hμ₁ : μ₀ + (μ₀ - A) ∈ Ioo A B := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ :=
    ⟨inv_lt_zero.2 (sub_neg.2 hB), inv_pos.2 (sub_pos.2 hA)⟩
  have hα := growParam_mem_Ioo hA hB hμ₁
  have hα0 := growParam_pos hA hB (μ₁ := μ₀ + (μ₀ - A)) (by linarith)
  set α := growParam A B μ₀ (μ₀ + (μ₀ - A)) with hα_def
  -- the worst-case e-power of `E_α` is at least `G_{α,0}(μ₁) > 0`
  have hpos : 0 < logBetRatioChord A B μ₀ α 0 (μ₀ + (μ₀ - A)) := by
    rw [← neg_logBetRatioChord]
    exact neg_pos.2 (logBetRatioChord_growParam_neg hA hB hμ₁ h0 hα0.ne)
  have hlow : (logBetRatioChord A B μ₀ α 0 (μ₀ + (μ₀ - A)) : EReal) ≤
      worstEPower (meanLaws A B {μ | μ₀ - A < |μ - μ₀|}) (coinBet μ₀ α) := by
    refine le_worstEPower_iff.2 fun Q hQ ↦ ?_
    obtain ⟨_, hQ⟩ := mem_meanLaws_iff.1 hQ
    have hm := (integral_coe_mem_Icc Q).1
    have hmean : μ₀ + (μ₀ - A) ≤ ∫ x, (x : ℝ) ∂Q := by
      rcases lt_abs.1 (mem_ofPred_eq ▸ hQ) with h' | h' <;> linarith
    have hchord := logBetRatioChord_add_eintegral_log_coinBet_le (Q := Q) hA hB hα
      (concaveOn_logBetRatio_zero_right (convex_Icc A B)
        fun x hx ↦ one_add_mul_sub_pos_of_mem_Ioo hA hB hα hx)
    simp only [coinBet_zero, ENNReal.log_one, eintegral_zero, add_zero] at hchord
    exact (EReal.coe_le_coe_iff.2 (monotone_logBetRatioChord hA hB hα0.le hα h0 hmean)).trans hchord
  -- the worst-case e-power of `1` is `0`
  have hone := worstEPower_le (E := fun _ ↦ 1) (dirac_mem_meanLaws (x := ⟨B, right_mem_Icc.2
    (hA.trans hB).le⟩) (M := {μ | μ₀ - A < |μ - μ₀|}) (lt_abs.2 (.inl h)))
  have hle := hG.2 _ ((isEVar_coinBet_singleton_iff hA hB).2 (Ioo_subset_Icc_self hα))
  have := (hlow.trans hle).trans hone
  simp only [ENNReal.log_one, eintegral_zero] at this
  exact (EReal.coe_pos.2 hpos).not_ge this

end Arnold2026Optimal
