/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.LogBetRatio
import LMLExplore.EValues.ConstraintNull.UnitInterval
import Mathlib.Topology.UnitInterval

/-!
# The coin-betting e-variables are a complete class

The e-variables for the laws on `[A, B]` with mean `μ₀ ∈ (A, B)` are the measurable functions below
a coin-betting e-variable `E_α : x ↦ 1 + α (x - μ₀)`, with `α ∈ [α_min, α_max]` for
`α_min = (μ₀ - B)⁻¹` and `α_max = (μ₀ - A)⁻¹` [AC26, Proposition 1], a result of [Cle25]. For the
laws with mean at most `μ₀`, the parameters are those of `[0, α_max]` [AC26, Corollary 1]. GRO, GROW
and REGROW therefore reduce to the betting parameter.

## Main statements

* `isEVar_meanLaws_singleton_iff`: the e-variables for the mean `μ₀` [AC26, Proposition 1].
* `isEVar_meanLaws_Iic_iff`: the e-variables for a mean at most `μ₀` [AC26, Corollary 1].
* `isEVar_coinBet_singleton_iff`, `isEVar_coinBet_Iic_iff`: the parameters for which `E_α` is an
  e-variable.
* `isCompleteClass_coinBet_singleton`, `isCompleteClass_coinBet_Iic`: the complete classes.
* `maxEPower_meanLaws_singleton`, `maxEPower_meanLaws_Iic`: `GRO(Q)` as a supremum over the betting
  parameter.
* `isGROW_coinBet_singleton_iff`, `isREGROW_coinBet_singleton_iff`, `isGROW_coinBet_Iic_iff`,
  `isREGROW_coinBet_Iic_iff`: GROW and REGROW in terms of the betting parameter.

## Implementation notes

The increasing affine map from `[0, 1]` onto `[A, B]` carries LMLExplore's nulls
`ProbabilityTheory.meanEqNull` and `ProbabilityTheory.meanLeNull` onto `meanLaws A B {μ₀}` and
`meanLaws A B (Iic μ₀)`, and their complete classes with them. [AC26] deduces Corollary 1 from
Proposition 1 instead, with the point masses at the `x < μ₀`.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*, arXiv:2412.02640v4
  (2025).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace Arnold2026Optimal

variable {A B μ₀ α β : ℝ} {M : Set ℝ} {Q : Measure (Icc A B)} {E : Icc A B → ℝ≥0∞}
  {𝒬 : Set (Measure (Icc A B))}

/-! ### The laws of given mean -/

lemma mem_meanLaws_iff :
    Q ∈ meanLaws A B M ↔ IsProbabilityMeasure Q ∧ ∫ x, (x : ℝ) ∂Q ∈ M :=
  Iff.rfl

lemma measure_univ_le_one_of_mem_meanLaws (hQ : Q ∈ meanLaws A B M) : Q univ ≤ 1 :=
  have := hQ.1
  prob_le_one

/-- The coordinate of `[A, B]` is integrable under every finite measure. -/
lemma integrable_coe_Icc (Q : Measure (Icc A B)) [IsFiniteMeasure Q] :
    Integrable (fun x : Icc A B ↦ (x : ℝ)) Q :=
  Integrable.of_mem_Icc A B measurable_subtypeVal.aemeasurable (ae_of_all _ fun x ↦ x.property)

/-- The mean of a probability measure on `[A, B]` is in `[A, B]`. -/
lemma integral_coe_mem_Icc (Q : Measure (Icc A B)) [IsProbabilityMeasure Q] :
    ∫ x, (x : ℝ) ∂Q ∈ Icc A B :=
  (convex_Icc A B).integral_mem isClosed_Icc (ae_of_all _ fun x ↦ x.property) (integrable_coe_Icc Q)

/-- The laws on `[A, B]` are the images of the laws on `[0, 1]` by the increasing affine map. -/
private lemma meanLaws_eq_mapNull (hAB : A < B) {T : Set (Measure I)} (N : Set ℝ)
    (hT : ∀ P, P ∈ T ↔ IsProbabilityMeasure P ∧ ∫ x, (x : ℝ) ∂P ∈ N)
    (hMN : ∀ x, x ∈ N ↔ (B - A) * x + A ∈ M) :
    meanLaws A B M = mapNull (iccHomeoI A B hAB).toMeasurableEquiv.symm T := by
  set e := (iccHomeoI A B hAB).toMeasurableEquiv.symm
  have he (x : I) : (e x : ℝ) = (B - A) * x + A := iccHomeoI_symm_apply_coe A B hAB x
  have hmap (P : Measure I) (hP : IsProbabilityMeasure P) :
      ∫ x, (x : ℝ) ∂(P.map e) = (B - A) * ∫ x, (x : ℝ) ∂P + A := by
    have hint : Integrable (fun x : I ↦ (x : ℝ)) P := integrable_coe_Icc P
    rw [integral_map_equiv, integral_congr_ae (ae_of_all _ he),
      integral_add (hint.const_mul _) (integrable_const A), integral_const_mul]
    simp
  ext Q
  rw [mem_mapNull, mem_meanLaws_iff]
  constructor
  · rintro ⟨_, hQ⟩
    have hP : IsProbabilityMeasure (Q.map e.symm) := inferInstance
    have hQe : (Q.map e.symm).map e = Q := e.map_map_symm
    refine ⟨Q.map e.symm, (hT _).2 ⟨hP, (hMN _).2 ?_⟩, hQe⟩
    rwa [← hmap _ hP, hQe]
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hP, hPN⟩ := (hT P).1 hP
    exact ⟨inferInstance, (hmap P hP).symm ▸ (hMN _).1 hPN⟩

/-! ### The coin-betting e-variables are a complete class -/

@[fun_prop]
lemma measurable_coinBet (μ₀ α : ℝ) : Measurable (coinBet μ₀ α : Icc A B → ℝ≥0∞) := by
  unfold coinBet
  fun_prop

lemma coinBet_apply (μ₀ α : ℝ) (x : Icc A B) :
    coinBet μ₀ α x = ENNReal.ofReal (1 + α * ((x : ℝ) - μ₀)) :=
  rfl

@[simp]
lemma coinBet_zero (μ₀ : ℝ) : (coinBet μ₀ 0 : Icc A B → ℝ≥0∞) = fun _ ↦ 1 := by
  ext x
  simp [coinBet_apply]

/-- A function on `[A, B]` is below a coin-betting function exactly when its image on `[0, 1]` is
below a bet with the rescaled slope. -/
private lemma comp_symm_le_iff (hAB : A < B) (l : ℝ) :
    (∀ y : I, (E ∘ (iccHomeoI A B hAB).toMeasurableEquiv.symm) y ≤
      ENNReal.ofReal (1 + l * ((y : ℝ) - (μ₀ - A) / (B - A)))) ↔
      E ≤ coinBet μ₀ (l / (B - A)) := by
  have hBA : B - A ≠ 0 := (sub_pos.2 hAB).ne'
  have h (y : I) : 1 + l * ((y : ℝ) - (μ₀ - A) / (B - A)) =
      1 + l / (B - A) * (((iccHomeoI A B hAB).symm y : ℝ) - μ₀) := by
    rw [iccHomeoI_symm_apply_coe]
    field_simp
    ring
  simp only [h]
  exact (iccHomeoI A B hAB).symm.surjective.forall
    (p := fun x ↦ E x ≤ ENNReal.ofReal (1 + l / (B - A) * ((x : ℝ) - μ₀))) |>.symm

/-- **The e-variables for the laws on `[A, B]` with mean `μ₀`** [AC26, Proposition 1], for
`A < μ₀ < B`: the measurable functions below a coin-betting e-variable `E_α`, with
`α ∈ [(μ₀ - B)⁻¹, (μ₀ - A)⁻¹]`, at every point. -/
lemma isEVar_meanLaws_singleton_iff (hA : A < μ₀) (hB : μ₀ < B) :
    IsEVar E (meanLaws A B {μ₀}) ↔
      Measurable E ∧ ∃ α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹, E ≤ coinBet μ₀ α := by
  have hAB := hA.trans hB
  have hBA := sub_pos.2 hAB
  have hm0 : 0 < (μ₀ - A) / (B - A) := div_pos (sub_pos.2 hA) hBA
  have hm1 : (μ₀ - A) / (B - A) < 1 := (div_lt_one hBA).2 (by linarith)
  rw [meanLaws_eq_mapNull hAB (T := meanEqNull ((μ₀ - A) / (B - A))) {(μ₀ - A) / (B - A)}
    (fun P ↦ mem_meanEqNull_iff) fun x ↦ ?_, isEVar_mapNull_equiv_iff,
    isEVar_meanEqNull_iff hm0 hm1, MeasurableEquiv.measurable_comp_iff]
  · refine and_congr_right fun _ ↦ ?_
    simp only [comp_symm_le_iff hAB]
    have h0 : (1 - (μ₀ - A) / (B - A))⁻¹ = (B - A) * (B - μ₀)⁻¹ := by
      have := (sub_pos.2 hB).ne'
      rw [one_sub_div hBA.ne', inv_div, div_eq_mul_inv]
      congr 2
      ring
    have h1 : ((μ₀ - A) / (B - A))⁻¹ = (B - A) * (μ₀ - A)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have h2 : (μ₀ - B)⁻¹ = -(B - μ₀)⁻¹ := by rw [← neg_sub, inv_neg]
    constructor
    · rintro ⟨l, ⟨hl0, hl1⟩, hE⟩
      rw [h0] at hl0
      rw [h1] at hl1
      refine ⟨l / (B - A), ⟨?_, (div_le_iff₀' hBA).2 hl1⟩, hE⟩
      rw [h2, le_div_iff₀' hBA]
      linarith
    · rintro ⟨α, ⟨hα0, hα1⟩, hE⟩
      refine ⟨(B - A) * α, ⟨?_, ?_⟩, by rwa [mul_div_cancel_left₀ _ hBA.ne']⟩
      · rw [h0, ← mul_neg, ← h2]
        gcongr
      · rw [h1]
        gcongr
  · rw [mem_singleton_iff, mem_singleton_iff, eq_div_iff hBA.ne', ← eq_sub_iff_add_eq, mul_comm]

/-- **The e-variables for the laws on `[A, B]` with mean at most `μ₀`** [AC26, Corollary 1], for
`A < μ₀` and `A < B`: the measurable functions below a coin-betting e-variable `E_α`, with
`α ∈ [0, (μ₀ - A)⁻¹]`, at every point. -/
lemma isEVar_meanLaws_Iic_iff (hA : A < μ₀) (hAB : A < B) :
    IsEVar E (meanLaws A B (Iic μ₀)) ↔
      Measurable E ∧ ∃ α ∈ Icc 0 (μ₀ - A)⁻¹, E ≤ coinBet μ₀ α := by
  have hBA := sub_pos.2 hAB
  have hm0 : 0 < (μ₀ - A) / (B - A) := div_pos (sub_pos.2 hA) hBA
  rw [meanLaws_eq_mapNull hAB (T := meanLeNull ((μ₀ - A) / (B - A))) (Iic ((μ₀ - A) / (B - A)))
    (fun P ↦ mem_meanLeNull_iff) fun x ↦ ?_, isEVar_mapNull_equiv_iff,
    isEVar_meanLeNull_iff hm0, MeasurableEquiv.measurable_comp_iff]
  · refine and_congr_right fun _ ↦ ?_
    simp only [comp_symm_le_iff hAB]
    have h1 : ((μ₀ - A) / (B - A))⁻¹ = (B - A) * (μ₀ - A)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    constructor
    · rintro ⟨l, ⟨hl0, hl1⟩, hE⟩
      rw [h1] at hl1
      exact ⟨l / (B - A), ⟨div_nonneg hl0 hBA.le, (div_le_iff₀' hBA).2 hl1⟩, hE⟩
    · rintro ⟨α, ⟨hα0, hα1⟩, hE⟩
      refine ⟨(B - A) * α, ⟨by positivity, ?_⟩, by rwa [mul_div_cancel_left₀ _ hBA.ne']⟩
      rw [h1]
      gcongr
  · rw [mem_Iic, mem_Iic, le_div_iff₀' hBA, le_sub_iff_add_le]

/-! ### The coin-betting parameters -/

/-- The parameters `α ∈ [(μ₀ - B)⁻¹, (μ₀ - A)⁻¹]` are those for which `1 + α (x - μ₀)` is
nonnegative at `A` and at `B`. -/
lemma mem_Icc_param_iff (hA : A < μ₀) (hB : μ₀ < B) :
    α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ ↔ 0 ≤ 1 + α * (A - μ₀) ∧ 0 ≤ 1 + α * (B - μ₀) := by
  rw [mem_Icc, and_comm, one_add_mul_sub_left_nonneg_iff hA, one_add_mul_sub_right_nonneg_iff hB]

/-- A coin-betting function that is below another one at every point of `[A, B]`, for
`A < μ₀ < B`, is equal to it, if the larger one is not truncated. -/
lemma eq_of_coinBet_le_coinBet (hA : A < μ₀) (hB : μ₀ < B)
    (hβ : β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹)
    (h : (coinBet μ₀ α : Icc A B → ℝ≥0∞) ≤ coinBet μ₀ β) : α = β := by
  have hAB := (hA.trans hB).le
  obtain ⟨h1, h2⟩ := (mem_Icc_param_iff hA hB).1 hβ
  have hAle := (ENNReal.ofReal_le_ofReal_iff h1).1 (h ⟨A, left_mem_Icc.2 hAB⟩)
  have hBle := (ENNReal.ofReal_le_ofReal_iff h2).1 (h ⟨B, right_mem_Icc.2 hAB⟩)
  nlinarith

/-- For `A < μ₀ < B`, the function `E_α` is an e-variable for the laws of mean `μ₀` exactly when
`α ∈ [(μ₀ - B)⁻¹, (μ₀ - A)⁻¹]`. -/
lemma isEVar_coinBet_singleton_iff (hA : A < μ₀) (hB : μ₀ < B) :
    IsEVar (coinBet μ₀ α) (meanLaws A B {μ₀}) ↔ α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := by
  rw [isEVar_meanLaws_singleton_iff hA hB]
  refine ⟨fun ⟨_, β, hβ, h⟩ ↦ ?_, fun h ↦ ⟨measurable_coinBet _ _, α, h, le_rfl⟩⟩
  rwa [eq_of_coinBet_le_coinBet hA hB hβ h]

/-- For `A < μ₀ < B`, the function `E_α` is an e-variable for the laws of mean at most `μ₀` exactly
when `α ∈ [0, (μ₀ - A)⁻¹]`. -/
lemma isEVar_coinBet_Iic_iff (hA : A < μ₀) (hB : μ₀ < B) :
    IsEVar (coinBet μ₀ α) (meanLaws A B (Iic μ₀)) ↔ α ∈ Icc 0 (μ₀ - A)⁻¹ := by
  rw [isEVar_meanLaws_Iic_iff hA (hA.trans hB)]
  refine ⟨fun ⟨_, β, hβ, h⟩ ↦ ?_, fun h ↦ ⟨measurable_coinBet _ _, α, h, le_rfl⟩⟩
  have hβ' : β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ :=
    ⟨(inv_nonpos.2 (sub_neg.2 hB).le).trans hβ.1, hβ.2⟩
  rwa [eq_of_coinBet_le_coinBet hA hB hβ' h]

/-- The coin-betting e-variables with `α ∈ [(μ₀ - B)⁻¹, (μ₀ - A)⁻¹]` are a complete class of
e-variables for the laws of mean `μ₀`, for the order at every point. -/
lemma isCompleteClass_coinBet_singleton (hA : A < μ₀) (hB : μ₀ < B) :
    (⊤ : Filter (Icc A B)).IsCompleteClass {E | IsEVar E (meanLaws A B {μ₀})}
      (coinBet μ₀ '' Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) where
  subset := image_subset_iff.2 fun _ hα ↦ (isEVar_coinBet_singleton_iff hA hB).2 hα
  exists_eventuallyLE _ hE := by
    obtain ⟨_, α, hα, h⟩ := (isEVar_meanLaws_singleton_iff hA hB).1 hE
    exact ⟨_, mem_image_of_mem _ hα, Filter.eventually_top.2 h⟩

/-- The coin-betting e-variables with `α ∈ [0, (μ₀ - A)⁻¹]` are a complete class of e-variables for
the laws of mean at most `μ₀`, for the order at every point. -/
lemma isCompleteClass_coinBet_Iic (hA : A < μ₀) (hB : μ₀ < B) :
    (⊤ : Filter (Icc A B)).IsCompleteClass {E | IsEVar E (meanLaws A B (Iic μ₀))}
      (coinBet μ₀ '' Icc 0 (μ₀ - A)⁻¹) where
  subset := image_subset_iff.2 fun _ hα ↦ (isEVar_coinBet_Iic_iff hA hB).2 hα
  exists_eventuallyLE _ hE := by
    obtain ⟨_, α, hα, h⟩ := (isEVar_meanLaws_Iic_iff hA (hA.trans hB)).1 hE
    exact ⟨_, mem_image_of_mem _ hα, Filter.eventually_top.2 h⟩

/-! ### GRO, GROW and REGROW reduce to the betting parameter -/

/-- The largest e-power against the mean `μ₀` is the supremum over the coin-betting e-variables:
`GRO(Q) = sup_β 𝔼_Q[f_β]` [AC26, proof of Theorem 1]. -/
lemma maxEPower_meanLaws_singleton (hA : A < μ₀) (hB : μ₀ < B) (Q : Measure (Icc A B)) :
    maxEPower Q (meanLaws A B {μ₀}) =
      ⨆ β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹, ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q := by
  rw [maxEPower_eq_iSup_of_isCompleteClass (isCompleteClass_coinBet_singleton hA hB) le_top,
    iSup_image]

/-- The largest e-power against a mean at most `μ₀` is the supremum over the coin-betting
e-variables with a nonnegative parameter. -/
lemma maxEPower_meanLaws_Iic (hA : A < μ₀) (hB : μ₀ < B) (Q : Measure (Icc A B)) :
    maxEPower Q (meanLaws A B (Iic μ₀)) =
      ⨆ β ∈ Icc 0 (μ₀ - A)⁻¹, ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q := by
  rw [maxEPower_eq_iSup_of_isCompleteClass (isCompleteClass_coinBet_Iic hA hB) le_top, iSup_image]

/-- GROW for the mean `μ₀`, in terms of the betting parameter. -/
lemma isGROW_coinBet_singleton_iff (hA : A < μ₀) (hB : μ₀ < B) :
    IsGROW (meanLaws A B {μ₀}) 𝒬 (coinBet μ₀ α) ↔ α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ ∧
      ∀ β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹,
        worstEPower 𝒬 (coinBet μ₀ β) ≤ worstEPower 𝒬 (coinBet μ₀ α) := by
  rw [isGROW_iff_of_isCompleteClass (isCompleteClass_coinBet_singleton hA hB) fun _ _ ↦ le_top,
    isEVar_coinBet_singleton_iff hA hB, forall_mem_image]

/-- REGROW for the mean `μ₀`, in terms of the betting parameter. -/
lemma isREGROW_coinBet_singleton_iff (hA : A < μ₀) (hB : μ₀ < B) :
    IsREGROW (meanLaws A B {μ₀}) 𝒬 (coinBet μ₀ α) ↔ α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ ∧
      ∀ β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹, worstRelEPower (meanLaws A B {μ₀}) 𝒬 (coinBet μ₀ β) ≤
        worstRelEPower (meanLaws A B {μ₀}) 𝒬 (coinBet μ₀ α) := by
  rw [isREGROW_iff_of_isCompleteClass (isCompleteClass_coinBet_singleton hA hB) fun _ _ ↦ le_top,
    isEVar_coinBet_singleton_iff hA hB, forall_mem_image]

/-- GROW for a mean at most `μ₀`, in terms of the betting parameter. -/
lemma isGROW_coinBet_Iic_iff (hA : A < μ₀) (hB : μ₀ < B) :
    IsGROW (meanLaws A B (Iic μ₀)) 𝒬 (coinBet μ₀ α) ↔ α ∈ Icc 0 (μ₀ - A)⁻¹ ∧
      ∀ β ∈ Icc 0 (μ₀ - A)⁻¹, worstEPower 𝒬 (coinBet μ₀ β) ≤ worstEPower 𝒬 (coinBet μ₀ α) := by
  rw [isGROW_iff_of_isCompleteClass (isCompleteClass_coinBet_Iic hA hB) fun _ _ ↦ le_top,
    isEVar_coinBet_Iic_iff hA hB, forall_mem_image]

/-- REGROW for a mean at most `μ₀`, in terms of the betting parameter. -/
lemma isREGROW_coinBet_Iic_iff (hA : A < μ₀) (hB : μ₀ < B) :
    IsREGROW (meanLaws A B (Iic μ₀)) 𝒬 (coinBet μ₀ α) ↔ α ∈ Icc 0 (μ₀ - A)⁻¹ ∧
      ∀ β ∈ Icc 0 (μ₀ - A)⁻¹, worstRelEPower (meanLaws A B (Iic μ₀)) 𝒬 (coinBet μ₀ β) ≤
        worstRelEPower (meanLaws A B (Iic μ₀)) 𝒬 (coinBet μ₀ α) := by
  rw [isREGROW_iff_of_isCompleteClass (isCompleteClass_coinBet_Iic hA hB) fun _ _ ↦ le_top,
    isEVar_coinBet_Iic_iff hA hB, forall_mem_image]

end Arnold2026Optimal
