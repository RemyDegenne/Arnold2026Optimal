/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The functions `F` and `G` of two betting parameters

For `μ₀ ∈ (A, B)` and two betting parameters `α, β`, `F_{α,β}` is the log-ratio of the bets
`1 + α (x - μ₀)` and `1 + β (x - μ₀)` (`logBetRatio`), and `G_{α,β}` its linear interpolation
between `A` and `B` (`logBetRatioChord`). This file has the properties of `F` and `G` on which the
proof of Theorem 1 of [AC26] relies, and the equations that define the REGROW parameters. The
parameters range over `[α_min, α_max]`, with `α_min = (μ₀ - B)⁻¹` and `α_max = (μ₀ - A)⁻¹`.

## Main results

* `strictMonoOn_logBetRatio`, `strictAntiOn_logBetRatio`: `F_{α,β}` is strictly increasing when
  `β < α`, and strictly decreasing when `α < β`.
* `convexOn_logBetRatio`, `convexOn_logBetRatio_of_nonpos`: `F_{α,β}` is convex for `0 ≤ α ≤ β` and
  for `β ≤ α ≤ 0`.
* `concaveOn_logBetRatio`, `concaveOn_logBetRatio_of_nonpos`: `F_{α,β}` is concave for `0 ≤ β ≤ α`
  and for `α ≤ β ≤ 0`. Then it is above its chord, `logBetRatioChord_le_logBetRatio`.
* `logBetRatioChord_le_growParam_left`, `logBetRatioChord_growParam_right_le`: `α ↦ G_{α,β}(μ₁)` is
  maximal, and `β ↦ G_{α,β}(μ₁)` minimal, at the GROW parameter `α_G`.
* `strictMonoOn_logBetRatioChord_left`, `strictAntiOn_logBetRatioChord_left`: `α ↦ G_{α,β}(μ₁)` is
  strictly increasing up to `α_G`, and strictly decreasing from `α_G`.
* `existsUnique_logBetRatio_eq_logBetRatioChord`: for `c ∈ (μ₀, B]`, a unique `α ∈ (α_G, α_max)`
  solves `F_{α,α_max}(c) = G_{α,α_G}(μ₁)`.
* `existsUnique_logBetRatio_eq_logBetRatioChord_of_lt`: the mirror image, for `μ₁ < μ₀`.

## Implementation notes

The paper's `F_{α,β}` takes the value `-∞` where the first bet vanishes, whereas `Real.log 0 = 0`.
The results on `F` hold on any set where the two bets are positive. The lemmas
`one_add_mul_sub_pos_of_mem_Ioo`, `one_add_mul_sub_pos_of_mem_Ioc`, `one_add_mul_sub_pos_of_mem_Ico`
and `one_add_mul_sub_pos_of_mem_Icc` give this positivity: for parameters in `(α_min, α_max)` it
holds on `[A, B]`, for `α_max` it fails at `A` and for `α_min` at `B`.

The monotonicity of `α ↦ G_{α,β}(μ₁)` is proved without derivatives: every `α ∈ (α_min, α_max)` is
the GROW parameter of some mean (`exists_growParam_eq`), and `log t ≤ t - 1` gives the maximality.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open Set Filter
open scoped Pointwise Topology

namespace Arnold2026Optimal

variable {A B μ₀ μ₁ α β γ x c : ℝ} {s : Set ℝ}

/-! ### Positivity of the bets -/

/-- The bet `1 + α (x - μ₀)` interpolates between its values at `A` and `B`. -/
lemma sub_mul_one_add_mul_sub (A B μ₀ α x : ℝ) :
    (B - A) * (1 + α * (x - μ₀)) =
      (B - x) * (1 + α * (A - μ₀)) + (x - A) * (1 + α * (B - μ₀)) := by
  ring

lemma one_add_mul_sub_left_pos_iff (hA : A < μ₀) :
    0 < 1 + α * (A - μ₀) ↔ α < (μ₀ - A)⁻¹ := by
  rw [← one_div, lt_div_iff₀ (sub_pos.2 hA)]
  constructor <;> intro h <;> linarith

lemma one_add_mul_sub_right_pos_iff (hB : μ₀ < B) :
    0 < 1 + α * (B - μ₀) ↔ (μ₀ - B)⁻¹ < α := by
  rw [← neg_sub B μ₀, inv_neg, neg_lt, ← one_div, lt_div_iff₀ (sub_pos.2 hB)]
  constructor <;> intro h <;> linarith

lemma one_add_mul_sub_left_nonneg_iff (hA : A < μ₀) :
    0 ≤ 1 + α * (A - μ₀) ↔ α ≤ (μ₀ - A)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.2 hA)]
  constructor <;> intro h <;> linarith

lemma one_add_mul_sub_right_nonneg_iff (hB : μ₀ < B) :
    0 ≤ 1 + α * (B - μ₀) ↔ (μ₀ - B)⁻¹ ≤ α := by
  rw [← neg_sub B μ₀, inv_neg, neg_le, ← one_div, le_div_iff₀ (sub_pos.2 hB)]
  constructor <;> intro h <;> linarith

/-- The bets with a parameter in `(α_min, α_max]` are positive on `(A, B]`. -/
lemma one_add_mul_sub_pos_of_mem_Ioc (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hx : x ∈ Ioc A B) : 0 < 1 + α * (x - μ₀) := by
  have h₁ := (one_add_mul_sub_left_nonneg_iff hA).2 hα.2
  have h₂ := (one_add_mul_sub_right_pos_iff hB).2 hα.1
  refine pos_of_mul_pos_right (a := B - A) ?_ (by linarith)
  rw [sub_mul_one_add_mul_sub]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hx.2) h₁) (mul_pos (sub_pos.2 hx.1) h₂)

/-- The bets with a parameter in `[α_min, α_max)` are positive on `[A, B)`. -/
lemma one_add_mul_sub_pos_of_mem_Ico (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ico (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hx : x ∈ Ico A B) : 0 < 1 + α * (x - μ₀) := by
  have h₁ := (one_add_mul_sub_left_pos_iff hA).2 hα.2
  have h₂ := (one_add_mul_sub_right_nonneg_iff hB).2 hα.1
  refine pos_of_mul_pos_right (a := B - A) ?_ (by linarith)
  rw [sub_mul_one_add_mul_sub]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hx.2) h₁) (mul_nonneg (sub_nonneg.2 hx.1) h₂)

/-- The bets with a parameter in `[α_min, α_max]` are positive on `(A, B)`. -/
lemma one_add_mul_sub_pos_of_mem_Icc (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hx : x ∈ Ioo A B) : 0 < 1 + α * (x - μ₀) := by
  rcases hα.2.lt_or_eq with h | rfl
  · exact one_add_mul_sub_pos_of_mem_Ico hA hB ⟨hα.1, h⟩ ⟨hx.1.le, hx.2⟩
  · refine one_add_mul_sub_pos_of_mem_Ioc hA hB ⟨?_, le_rfl⟩ ⟨hx.1, hx.2.le⟩
    exact (inv_lt_zero.2 (sub_neg.2 hB)).trans (inv_pos.2 (sub_pos.2 hA))

/-- The bets with a parameter in `(α_min, α_max)` are positive on `[A, B]`. -/
lemma one_add_mul_sub_pos_of_mem_Ioo (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hx : x ∈ Icc A B) : 0 < 1 + α * (x - μ₀) := by
  rcases hx.1.eq_or_lt with rfl | h
  · exact (one_add_mul_sub_left_pos_iff hA).2 hα.2
  · exact one_add_mul_sub_pos_of_mem_Ioc hA hB ⟨hα.1, hα.2.le⟩ ⟨h, hx.2⟩

/-! ### The function `F` -/

@[simp]
lemma logBetRatio_self (μ₀ α x : ℝ) : logBetRatio μ₀ α α x = 0 := by
  rcases eq_or_ne (1 + α * (x - μ₀)) 0 with h | h <;> simp [logBetRatio, h]

/-- `F_{α,0}` is the logarithm of the bet `E_α`. -/
lemma logBetRatio_zero_right (μ₀ α x : ℝ) :
    logBetRatio μ₀ α 0 x = Real.log (1 + α * (x - μ₀)) := by
  simp [logBetRatio]

lemma neg_logBetRatio (μ₀ α β x : ℝ) : -logBetRatio μ₀ α β x = logBetRatio μ₀ β α x := by
  rw [logBetRatio, logBetRatio, ← Real.log_inv, inv_div]

/-- `F_{α,β} = f_α - f_β`, for the logarithms `f_α` of the bets. -/
lemma logBetRatio_eq_sub (hα : 1 + α * (x - μ₀) ≠ 0) (hβ : 1 + β * (x - μ₀) ≠ 0) :
    logBetRatio μ₀ α β x = Real.log (1 + α * (x - μ₀)) - Real.log (1 + β * (x - μ₀)) :=
  Real.log_div hα hβ

lemma logBetRatio_add (hα : 1 + α * (x - μ₀) ≠ 0) (hβ : 1 + β * (x - μ₀) ≠ 0)
    (hγ : 1 + γ * (x - μ₀) ≠ 0) :
    logBetRatio μ₀ α β x + logBetRatio μ₀ β γ x = logBetRatio μ₀ α γ x := by
  rw [logBetRatio_eq_sub hα hβ, logBetRatio_eq_sub hβ hγ, logBetRatio_eq_sub hα hγ]
  ring

/-- `F` is invariant under the reflection `x ↦ r - x`, with `α ↦ -α`. -/
lemma logBetRatio_sub_neg_neg (r μ₀ α β x : ℝ) :
    logBetRatio (r - μ₀) (-α) (-β) (r - x) = logBetRatio μ₀ α β x := by
  simp only [logBetRatio]
  congr 2 <;> ring

/-- Above `μ₀`, `F_{α,β}(x)` is strictly increasing in `α`. -/
lemma strictMonoOn_logBetRatio_left (hx : μ₀ < x) (hβ : 0 < 1 + β * (x - μ₀))
    (hs : ∀ α ∈ s, 0 < 1 + α * (x - μ₀)) : StrictMonoOn (fun α ↦ logBetRatio μ₀ α β x) s := by
  intro α hα α' hα' h
  have := mul_lt_mul_of_pos_right h (sub_pos.2 hx)
  exact Real.log_lt_log (div_pos (hs α hα) hβ) (by gcongr)

/-- Below `μ₀`, `F_{α,β}(x)` is strictly decreasing in `α`. -/
lemma strictAntiOn_logBetRatio_left (hx : x < μ₀) (hβ : 0 < 1 + β * (x - μ₀))
    (hs : ∀ α ∈ s, 0 < 1 + α * (x - μ₀)) : StrictAntiOn (fun α ↦ logBetRatio μ₀ α β x) s := by
  intro α hα α' hα' h
  have := mul_lt_mul_of_neg_right h (sub_neg.2 hx)
  exact Real.log_lt_log (div_pos (hs α' hα') hβ) (by gcongr)

/-- Above `μ₀`, `F_{α,β}(x)` is strictly decreasing in `β`. -/
lemma strictAntiOn_logBetRatio_right (hx : μ₀ < x) (hα : 0 < 1 + α * (x - μ₀))
    (hs : ∀ β ∈ s, 0 < 1 + β * (x - μ₀)) : StrictAntiOn (fun β ↦ logBetRatio μ₀ α β x) s := by
  simpa only [Pi.neg_def, neg_logBetRatio] using (strictMonoOn_logBetRatio_left hx hα hs).neg

/-- Below `μ₀`, `F_{α,β}(x)` is strictly increasing in `β`. -/
lemma strictMonoOn_logBetRatio_right (hx : x < μ₀) (hα : 0 < 1 + α * (x - μ₀))
    (hs : ∀ β ∈ s, 0 < 1 + β * (x - μ₀)) : StrictMonoOn (fun β ↦ logBetRatio μ₀ α β x) s := by
  simpa only [Pi.neg_def, neg_logBetRatio] using (strictAntiOn_logBetRatio_left hx hα hs).neg

/-- `F_{α,β}` is strictly increasing when `β < α` [AC26, proof of Theorem 1]. -/
lemma strictMonoOn_logBetRatio (h : β < α) (hα : ∀ x ∈ s, 0 < 1 + α * (x - μ₀))
    (hβ : ∀ x ∈ s, 0 < 1 + β * (x - μ₀)) : StrictMonoOn (logBetRatio μ₀ α β) s := by
  intro x hx y hy hxy
  refine Real.log_lt_log (div_pos (hα x hx) (hβ x hx)) ?_
  rw [div_lt_div_iff₀ (hβ x hx) (hβ y hy)]
  linarith [mul_pos (sub_pos.2 h) (sub_pos.2 hxy)]

/-- `F_{α,β}` is nondecreasing when `β ≤ α`. -/
lemma monotoneOn_logBetRatio (h : β ≤ α) (hα : ∀ x ∈ s, 0 < 1 + α * (x - μ₀))
    (hβ : ∀ x ∈ s, 0 < 1 + β * (x - μ₀)) : MonotoneOn (logBetRatio μ₀ α β) s := by
  rcases h.eq_or_lt with rfl | h
  · intro x _ y _ _
    simp
  · exact (strictMonoOn_logBetRatio h hα hβ).monotoneOn

/-- `F_{α,β}` is strictly decreasing when `α < β` [AC26, proof of Theorem 1]. -/
lemma strictAntiOn_logBetRatio (h : α < β) (hα : ∀ x ∈ s, 0 < 1 + α * (x - μ₀))
    (hβ : ∀ x ∈ s, 0 < 1 + β * (x - μ₀)) : StrictAntiOn (logBetRatio μ₀ α β) s := by
  simpa only [Pi.neg_def, neg_logBetRatio] using (strictMonoOn_logBetRatio h hβ hα).neg

/-- `F_{α,β}` is nonincreasing when `α ≤ β`. -/
lemma antitoneOn_logBetRatio (h : α ≤ β) (hα : ∀ x ∈ s, 0 < 1 + α * (x - μ₀))
    (hβ : ∀ x ∈ s, 0 < 1 + β * (x - μ₀)) : AntitoneOn (logBetRatio μ₀ α β) s := by
  simpa only [Pi.neg_def, neg_logBetRatio] using (monotoneOn_logBetRatio h hβ hα).neg

/-- The derivative of `F_{α,β}` at `x` is `(α - β) / ((1 + α (x - μ₀)) (1 + β (x - μ₀)))`. -/
lemma hasDerivAt_logBetRatio (hα : 1 + α * (x - μ₀) ≠ 0) (hβ : 1 + β * (x - μ₀) ≠ 0) :
    HasDerivAt (logBetRatio μ₀ α β)
      ((α - β) / ((1 + α * (x - μ₀)) * (1 + β * (x - μ₀)))) x := by
  have h (a : ℝ) : HasDerivAt (fun x ↦ 1 + a * (x - μ₀)) a x := by
    simpa using (((hasDerivAt_id x).sub_const μ₀).const_mul a).const_add 1
  refine (((h α).div (h β) hβ).log (div_ne_zero hα hβ)).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- `F_{α,β}` is convex for `0 ≤ α ≤ β`, where the bet `1 + β (x - μ₀)` is positive
[AC26, proof of Theorem 1]. -/
lemma convexOn_logBetRatio (hs : Convex ℝ s) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (h : ∀ x ∈ s, 0 < 1 + β * (x - μ₀)) : ConvexOn ℝ s (logBetRatio μ₀ α β) := by
  have h' (x : ℝ) (hx : x ∈ s) : 0 < 1 + α * (x - μ₀) := by
    rcases le_total μ₀ x with hx₀ | hx₀
    · linarith [mul_nonneg hα (sub_nonneg.2 hx₀)]
    · linarith [h x hx, mul_le_mul_of_nonpos_right hαβ (sub_nonpos.2 hx₀)]
  have hd (x : ℝ) (hx : x ∈ s) := hasDerivAt_logBetRatio (h' x hx).ne' (h x hx).ne'
  refine MonotoneOn.convexOn_of_deriv hs (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  have hx := interior_subset hx
  have hy := interior_subset hy
  rw [(hd x hx).deriv, (hd y hy).deriv, ← neg_sub β α, neg_div, neg_div, neg_le_neg_iff]
  have hβ := hα.trans hαβ
  have := h x hx
  have := h' x hx
  have := (h' y hy).le
  have := sub_nonneg.2 hαβ
  gcongr

/-- `F_{α,β}` is concave for `0 ≤ β ≤ α`, where the bet `1 + α (x - μ₀)` is positive
[AC26, proof of Theorem 1]. -/
lemma concaveOn_logBetRatio (hs : Convex ℝ s) (hβ : 0 ≤ β) (hβα : β ≤ α)
    (h : ∀ x ∈ s, 0 < 1 + α * (x - μ₀)) : ConcaveOn ℝ s (logBetRatio μ₀ α β) := by
  simpa only [Pi.neg_def, neg_logBetRatio] using (convexOn_logBetRatio hs hβ hβα h).neg

/-- `F_{α,β}` is convex for `β ≤ α ≤ 0`, where the bet `1 + β (x - μ₀)` is positive
[AC26, proof of Theorem 1]. -/
lemma convexOn_logBetRatio_of_nonpos (hs : Convex ℝ s) (hα : α ≤ 0) (hβα : β ≤ α)
    (h : ∀ x ∈ s, 0 < 1 + β * (x - μ₀)) : ConvexOn ℝ s (logBetRatio μ₀ α β) := by
  have h₁ := (convexOn_logBetRatio (μ₀ := -μ₀) (s := -s) hs.neg (neg_nonneg.2 hα)
    (neg_le_neg hβα) fun x hx ↦ by linarith [h (-x) hx]).comp_linearMap (-LinearMap.id)
  have h₂ : logBetRatio (-μ₀) (-α) (-β) ∘ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = logBetRatio μ₀ α β := by
    ext x
    simpa using logBetRatio_sub_neg_neg 0 μ₀ α β x
  rw [h₂] at h₁
  convert h₁ using 1
  ext x
  simp

/-- `F_{α,β}` is concave for `α ≤ β ≤ 0`, where the bet `1 + α (x - μ₀)` is positive
[AC26, proof of Theorem 1]. -/
lemma concaveOn_logBetRatio_of_nonpos (hs : Convex ℝ s) (hβ : β ≤ 0) (hαβ : α ≤ β)
    (h : ∀ x ∈ s, 0 < 1 + α * (x - μ₀)) : ConcaveOn ℝ s (logBetRatio μ₀ α β) := by
  simpa only [Pi.neg_def, neg_logBetRatio] using (convexOn_logBetRatio_of_nonpos hs hβ hαβ h).neg

/-- The logarithm `F_{α,0}` of the bet `E_α` is concave, for `α` of any sign. -/
lemma concaveOn_logBetRatio_zero_right (hs : Convex ℝ s)
    (h : ∀ x ∈ s, 0 < 1 + α * (x - μ₀)) : ConcaveOn ℝ s (logBetRatio μ₀ α 0) := by
  rcases le_total 0 α with hα | hα
  · exact concaveOn_logBetRatio hs le_rfl hα h
  · exact concaveOn_logBetRatio_of_nonpos hs le_rfl hα h

/-! ### The function `G` -/

/-- `G_{α,β}` interpolates `F_{α,β}` at `A`. -/
lemma logBetRatioChord_left (hAB : A < B) (μ₀ α β : ℝ) :
    logBetRatioChord A B μ₀ α β A = logBetRatio μ₀ α β A := by
  have := (sub_pos.2 hAB).ne'
  rw [logBetRatioChord]
  field_simp
  ring

/-- `G_{α,β}` interpolates `F_{α,β}` at `B`. -/
lemma logBetRatioChord_right (hAB : A < B) (μ₀ α β : ℝ) :
    logBetRatioChord A B μ₀ α β B = logBetRatio μ₀ α β B := by
  have := (sub_pos.2 hAB).ne'
  rw [logBetRatioChord]
  field_simp
  ring

@[simp]
lemma logBetRatioChord_self (A B μ₀ α x : ℝ) : logBetRatioChord A B μ₀ α α x = 0 := by
  simp [logBetRatioChord]

lemma neg_logBetRatioChord (A B μ₀ α β x : ℝ) :
    -logBetRatioChord A B μ₀ α β x = logBetRatioChord A B μ₀ β α x := by
  rw [logBetRatioChord, logBetRatioChord, ← neg_logBetRatio μ₀ α β A, ← neg_logBetRatio μ₀ α β B]
  ring

lemma logBetRatioChord_add (hA : A < μ₀) (hB : μ₀ < B) (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹)
    (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hγ : γ ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (x : ℝ) :
    logBetRatioChord A B μ₀ α β x + logBetRatioChord A B μ₀ β γ x =
      logBetRatioChord A B μ₀ α γ x := by
  have hA' : A ∈ Icc A B := left_mem_Icc.2 (hA.trans hB).le
  have hB' : B ∈ Icc A B := right_mem_Icc.2 (hA.trans hB).le
  have h {x a : ℝ} (hx : x ∈ Icc A B) (ha : a ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :=
    (one_add_mul_sub_pos_of_mem_Ioo hA hB ha hx).ne'
  simp only [logBetRatioChord, ← logBetRatio_add (h hA' hα) (h hA' hβ) (h hA' hγ),
    ← logBetRatio_add (h hB' hα) (h hB' hβ) (h hB' hγ)]
  ring

/-- `G` is invariant under the reflection `x ↦ A + B - x`, with `α ↦ -α`. -/
lemma logBetRatioChord_add_sub_neg_neg (A B μ₀ α β x : ℝ) :
    logBetRatioChord A B (A + B - μ₀) (-α) (-β) (A + B - x) = logBetRatioChord A B μ₀ α β x := by
  have h₁ := logBetRatio_sub_neg_neg (A + B) μ₀ α β A
  have h₂ := logBetRatio_sub_neg_neg (A + B) μ₀ α β B
  rw [add_sub_cancel_left] at h₁
  rw [add_sub_cancel_right] at h₂
  rw [logBetRatioChord, logBetRatioChord, h₁, h₂]
  ring

lemma logBetRatioChord_sub_logBetRatioChord (A B μ₀ α β x y : ℝ) :
    logBetRatioChord A B μ₀ α β y - logBetRatioChord A B μ₀ α β x =
      (y - x) * (logBetRatio μ₀ α β B - logBetRatio μ₀ α β A) / (B - A) := by
  simp only [logBetRatioChord]
  ring

/-- `G_{α,β}` is nondecreasing when `β ≤ α`. -/
lemma monotone_logBetRatioChord (hA : A < μ₀) (hB : μ₀ < B) (h : β ≤ α)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    Monotone (logBetRatioChord A B μ₀ α β) := by
  intro x y hxy
  have hAB := hA.trans hB
  rw [← sub_nonneg, logBetRatioChord_sub_logBetRatioChord]
  refine div_nonneg (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 ?_)) (sub_nonneg.2 hAB.le)
  exact monotoneOn_logBetRatio h (fun x hx ↦ one_add_mul_sub_pos_of_mem_Ioo hA hB hα hx)
    (fun x hx ↦ one_add_mul_sub_pos_of_mem_Ioo hA hB hβ hx) (left_mem_Icc.2 hAB.le)
    (right_mem_Icc.2 hAB.le) hAB.le

/-- `G_{α,β}` is nonincreasing when `α ≤ β`. -/
lemma antitone_logBetRatioChord (hA : A < μ₀) (hB : μ₀ < B) (h : α ≤ β)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    Antitone (logBetRatioChord A B μ₀ α β) := by
  simpa only [Pi.neg_def, neg_logBetRatioChord] using (monotone_logBetRatioChord hA hB h hβ hα).neg

/-- Where `F_{α,β}` is concave, it is above its chord `G_{α,β}`. -/
lemma logBetRatioChord_le_logBetRatio (h : ConcaveOn ℝ (Icc A B) (logBetRatio μ₀ α β))
    (hAB : A < B) (hx : x ∈ Icc A B) : logBetRatioChord A B μ₀ α β x ≤ logBetRatio μ₀ α β x := by
  have hBA := sub_pos.2 hAB
  have key := h.2 (left_mem_Icc.2 hAB.le) (right_mem_Icc.2 hAB.le)
    (div_nonneg (sub_nonneg.2 hx.2) hBA.le) (div_nonneg (sub_nonneg.2 hx.1) hBA.le)
    (by field_simp; ring)
  have hx' : ((B - x) / (B - A)) • A + ((x - A) / (B - A)) • B = x := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hx'] at key
  refine le_of_eq_of_le ?_ key
  simp only [logBetRatioChord, smul_eq_mul]
  ring

/-- Where `F_{α,β}` is convex, it is below its chord `G_{α,β}`. -/
lemma logBetRatio_le_logBetRatioChord (h : ConvexOn ℝ (Icc A B) (logBetRatio μ₀ α β))
    (hAB : A < B) (hx : x ∈ Icc A B) : logBetRatio μ₀ α β x ≤ logBetRatioChord A B μ₀ α β x := by
  have h' : ConcaveOn ℝ (Icc A B) (logBetRatio μ₀ β α) := by
    simpa only [Pi.neg_def, neg_logBetRatio] using h.neg
  rw [← neg_le_neg_iff, neg_logBetRatio, neg_logBetRatioChord]
  exact logBetRatioChord_le_logBetRatio h' hAB hx

/-! ### The GROW parameter -/

@[simp]
lemma growParam_self (A B μ₀ : ℝ) : growParam A B μ₀ μ₀ = 0 := by
  simp [growParam]

/-- The reflection `x ↦ A + B - x` changes the sign of the GROW parameter. -/
lemma growParam_add_sub (A B μ₀ μ₁ : ℝ) :
    growParam A B (A + B - μ₀) (A + B - μ₁) = -growParam A B μ₀ μ₁ := by
  rw [growParam, growParam, ← neg_div]
  congr 1 <;> ring

lemma one_add_growParam_mul_sub_left (hA : A < μ₀) (hB : μ₀ < B) (μ₁ : ℝ) :
    1 + growParam A B μ₀ μ₁ * (A - μ₀) = (B - μ₁) / (B - μ₀) := by
  have := (sub_pos.2 hA).ne'
  have := (sub_pos.2 hB).ne'
  rw [growParam]
  field_simp
  ring

lemma one_add_growParam_mul_sub_right (hA : A < μ₀) (hB : μ₀ < B) (μ₁ : ℝ) :
    1 + growParam A B μ₀ μ₁ * (B - μ₀) = (μ₁ - A) / (μ₀ - A) := by
  have := (sub_pos.2 hA).ne'
  have := (sub_pos.2 hB).ne'
  rw [growParam]
  field_simp
  ring

/-- The GROW parameter lies in `(α_min, α_max)`, for `μ₁` on either side of `μ₀`. -/
lemma growParam_mem_Ioo (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B) :
    growParam A B μ₀ μ₁ ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := by
  rw [mem_Ioo, ← one_add_mul_sub_right_pos_iff hB, ← one_add_mul_sub_left_pos_iff hA,
    one_add_growParam_mul_sub_left hA hB, one_add_growParam_mul_sub_right hA hB]
  exact ⟨div_pos (sub_pos.2 hμ₁.1) (sub_pos.2 hA), div_pos (sub_pos.2 hμ₁.2) (sub_pos.2 hB)⟩

/-- The GROW parameter is increasing in the mean `μ₁`. -/
lemma strictMono_growParam (hA : A < μ₀) (hB : μ₀ < B) : StrictMono (growParam A B μ₀) := by
  intro x y h
  have := mul_pos (sub_pos.2 hA) (sub_pos.2 hB)
  simp only [growParam]
  gcongr

lemma growParam_pos (hA : A < μ₀) (hB : μ₀ < B) (h : μ₀ < μ₁) : 0 < growParam A B μ₀ μ₁ := by
  simpa using strictMono_growParam hA hB h

lemma growParam_neg (hA : A < μ₀) (hB : μ₀ < B) (h : μ₁ < μ₀) : growParam A B μ₀ μ₁ < 0 := by
  simpa using strictMono_growParam hA hB h

/-! ### The GROW parameter maximizes `G` -/

/-- `G_{α,α_G}(μ₁)` is negative for every `α` other than the GROW parameter `α_G`. -/
lemma logBetRatioChord_growParam_neg (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (h : α ≠ growParam A B μ₀ μ₁) :
    logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ < 0 := by
  have hAB := hA.trans hB
  have hμA := sub_pos.2 hμ₁.1
  have hμB := sub_pos.2 hμ₁.2
  have h₀A := sub_pos.2 hA
  have h₀B := sub_pos.2 hB
  have hVA := (one_add_mul_sub_left_pos_iff hA).2 hα.2
  have hVB := (one_add_mul_sub_right_pos_iff hB).2 hα.1
  refine div_neg_of_neg_of_pos ?_ (sub_pos.2 hAB)
  rw [logBetRatio, logBetRatio, one_add_growParam_mul_sub_left hA hB,
    one_add_growParam_mul_sub_right hA hB]
  have hA' := Real.log_le_sub_one_of_pos (div_pos hVA (div_pos hμB h₀B))
  have hB' : Real.log ((1 + α * (B - μ₀)) / ((μ₁ - A) / (μ₀ - A))) <
      (1 + α * (B - μ₀)) / ((μ₁ - A) / (μ₀ - A)) - 1 := by
    refine Real.log_lt_sub_one_of_pos (div_pos hVB (div_pos hμA h₀A)) fun h' ↦ h ?_
    rw [div_eq_one_iff_eq (div_pos hμA h₀A).ne', ← one_add_growParam_mul_sub_right hA hB] at h'
    exact mul_right_cancel₀ h₀B.ne' (add_left_cancel h')
  calc _ < (B - μ₁) * ((1 + α * (A - μ₀)) / ((B - μ₁) / (B - μ₀)) - 1) +
        (μ₁ - A) * ((1 + α * (B - μ₀)) / ((μ₁ - A) / (μ₀ - A)) - 1) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hA' hμB.le) (mul_lt_mul_of_pos_left hB' hμA)
    _ = 0 := by
      field_simp
      ring

lemma logBetRatioChord_growParam_nonpos (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ ≤ 0 := by
  rcases eq_or_ne α (growParam A B μ₀ μ₁) with rfl | h
  · simp
  · exact (logBetRatioChord_growParam_neg hA hB hμ₁ hα h).le

/-- The GROW parameter maximizes `α ↦ G_{α,β}(μ₁)` [AC26, proof of Theorem 1 (a)]. -/
lemma logBetRatioChord_le_growParam_left (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    logBetRatioChord A B μ₀ α β μ₁ ≤ logBetRatioChord A B μ₀ (growParam A B μ₀ μ₁) β μ₁ := by
  rw [← logBetRatioChord_add hA hB hα (growParam_mem_Ioo hA hB hμ₁) hβ]
  linarith [logBetRatioChord_growParam_nonpos hA hB hμ₁ hα]

/-- The GROW parameter minimizes `β ↦ G_{α,β}(μ₁)` [AC26, proof of Theorem 1 (a)]. -/
lemma logBetRatioChord_growParam_right_le (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ ≤ logBetRatioChord A B μ₀ α β μ₁ := by
  rw [← neg_le_neg_iff, neg_logBetRatioChord, neg_logBetRatioChord]
  exact logBetRatioChord_le_growParam_left hA hB hμ₁ hβ hα

/-- Every parameter in `(α_min, α_max)` is the GROW parameter for some mean in `(A, B)`. -/
lemma exists_growParam_eq (hA : A < μ₀) (hB : μ₀ < B) (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    ∃ μ ∈ Ioo A B, growParam A B μ₀ μ = α := by
  have h₀A := sub_pos.2 hA
  have h₀B := sub_pos.2 hB
  have hVA := mul_pos h₀B ((one_add_mul_sub_left_pos_iff hA).2 hα.2)
  have hVB := mul_pos h₀A ((one_add_mul_sub_right_pos_iff hB).2 hα.1)
  refine ⟨μ₀ + α * ((μ₀ - A) * (B - μ₀)), ⟨by linarith, by linarith⟩, ?_⟩
  rw [growParam, add_sub_cancel_left, mul_div_cancel_right₀ _ (mul_pos h₀A h₀B).ne']

/-- Above the GROW parameter, `α ↦ G_{α,β}(μ₁)` is strictly decreasing
[AC26, proof of Theorem 1 (a)]. -/
lemma strictAntiOn_logBetRatioChord_left (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B)
    (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    StrictAntiOn (fun α ↦ logBetRatioChord A B μ₀ α β μ₁)
      (Ico (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹) := by
  intro α hα α' hα' h
  have hG := growParam_mem_Ioo hA hB hμ₁
  have hα₀ : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hG.1.trans_le hα.1, hα.2⟩
  have hα₀' : α' ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hG.1.trans_le hα'.1, hα'.2⟩
  obtain ⟨μ, hμ, rfl⟩ := exists_growParam_eq hA hB hα₀
  have h₁ := monotone_logBetRatioChord hA hB h.le hα₀' hα₀
    ((strictMono_growParam hA hB).le_iff_le.1 hα.1)
  have h₂ := logBetRatioChord_growParam_neg hA hB hμ hα₀' h.ne'
  have h₃ := logBetRatioChord_add hA hB hα₀' hα₀ hβ μ₁
  dsimp only
  linarith

/-- Below the GROW parameter, `α ↦ G_{α,β}(μ₁)` is strictly increasing. -/
lemma strictMonoOn_logBetRatioChord_left (hA : A < μ₀) (hB : μ₀ < B) (hμ₁ : μ₁ ∈ Ioo A B)
    (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :
    StrictMonoOn (fun α ↦ logBetRatioChord A B μ₀ α β μ₁)
      (Ioc (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁)) := by
  intro α hα α' hα' h
  have hG := growParam_mem_Ioo hA hB hμ₁
  have hα₀ : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hα.1, hα.2.trans_lt hG.2⟩
  have hα₀' : α' ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := ⟨hα'.1, hα'.2.trans_lt hG.2⟩
  obtain ⟨μ, hμ, rfl⟩ := exists_growParam_eq hA hB hα₀'
  have h₁ := antitone_logBetRatioChord hA hB h.le hα₀ hα₀'
    ((strictMono_growParam hA hB).le_iff_le.1 hα'.2)
  have h₂ := logBetRatioChord_growParam_neg hA hB hμ hα₀ h.ne
  have h₃ := logBetRatioChord_add hA hB hα₀ hα₀' hβ μ₁
  dsimp only
  linarith

/-! ### The equation of the REGROW parameters -/

lemma continuousOn_logBetRatio_left (hβ : 1 + β * (x - μ₀) ≠ 0)
    (hs : ∀ α ∈ s, 1 + α * (x - μ₀) ≠ 0) :
    ContinuousOn (fun α ↦ logBetRatio μ₀ α β x) s := by
  refine ContinuousOn.log (by fun_prop) fun α hα ↦ div_ne_zero (hs α hα) hβ

lemma continuousOn_logBetRatioChord_left (hA : A < μ₀) (hB : μ₀ < B)
    (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (x : ℝ) :
    ContinuousOn (fun α ↦ logBetRatioChord A B μ₀ α β x) (Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) := by
  have hA' : A ∈ Icc A B := left_mem_Icc.2 (hA.trans hB).le
  have hB' : B ∈ Icc A B := right_mem_Icc.2 (hA.trans hB).le
  have h {x a : ℝ} (hx : x ∈ Icc A B) (ha : a ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) :=
    (one_add_mul_sub_pos_of_mem_Ioo hA hB ha hx).ne'
  have h₁ := continuousOn_logBetRatio_left (h hA' hβ) fun α hα ↦ h hA' hα
  have h₂ := continuousOn_logBetRatio_left (h hB' hβ) fun α hα ↦ h hB' hα
  simp only [logBetRatioChord]
  fun_prop

/-- `F_{α,β}(A)` tends to `-∞` when `α` tends to `α_max`. -/
lemma tendsto_logBetRatio_left_atBot (hA : A < μ₀) (hβ : β < (μ₀ - A)⁻¹) :
    Tendsto (fun α ↦ logBetRatio μ₀ α β A) (𝓝[<] (μ₀ - A)⁻¹) atBot := by
  have hVβ := (one_add_mul_sub_left_pos_iff hA).2 hβ
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : ContinuousAt (fun α ↦ (1 + α * (A - μ₀)) / (1 + β * (A - μ₀))) (μ₀ - A)⁻¹ := by
      fun_prop
    have h₀ : (1 + (μ₀ - A)⁻¹ * (A - μ₀)) / (1 + β * (A - μ₀)) = 0 := by
      have := (sub_pos.2 hA).ne'
      rw [← neg_sub μ₀ A]
      field_simp
      ring
    simpa only [ContinuousAt, h₀] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with α hα
    exact div_pos ((one_add_mul_sub_left_pos_iff hA).2 hα) hVβ

/-- `G_{α,β}(x)` tends to `-∞` when `α` tends to `α_max`, for `x < B`. -/
lemma tendsto_logBetRatioChord_atBot (hA : A < μ₀) (hB : μ₀ < B)
    (hβ : β ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hx : x < B) :
    Tendsto (fun α ↦ logBetRatioChord A B μ₀ α β x) (𝓝[<] (μ₀ - A)⁻¹) atBot := by
  have hAB := hA.trans hB
  have hm : (μ₀ - B)⁻¹ < (μ₀ - A)⁻¹ := hβ.1.trans hβ.2
  have hVβ := (one_add_mul_sub_right_pos_iff hB).2 hβ.1
  have hV := (one_add_mul_sub_right_pos_iff hB).2 hm
  have h₁ := (tendsto_logBetRatio_left_atBot hA hβ.2).const_mul_atBot (sub_pos.2 hx)
  have h₂ : ContinuousAt (fun α ↦ (x - A) * logBetRatio μ₀ α β B) (μ₀ - A)⁻¹ := by
    refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) ?_)
    exact (div_pos hV hVβ).ne'
  exact (h₁.atBot_add (h₂.mono_left nhdsWithin_le_nhds)).atBot_div_const (sub_pos.2 hAB)

/-- **The equation of the REGROW parameters.** For `μ₁ > μ₀` and `c ∈ (μ₀, B]`, there is a unique
`α ∈ (α_G, α_max)` with `F_{α,α_max}(c) = G_{α,α_G}(μ₁)`. For `c = μ₁` this is the parameter `α_R`
of [AC26, Theorem 1 (a)], and for `c = B` the parameter of [AC26, Remark 1]. -/
lemma existsUnique_logBetRatio_eq_logBetRatioChord (hA : A < μ₀) (h₀₁ : μ₀ < μ₁) (hB : μ₁ < B)
    (hc : c ∈ Ioc μ₀ B) :
    ∃! α, α ∈ Ioo (growParam A B μ₀ μ₁) (μ₀ - A)⁻¹ ∧
      logBetRatio μ₀ α (μ₀ - A)⁻¹ c = logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ := by
  have h₀B := h₀₁.trans hB
  have hG := growParam_mem_Ioo hA h₀B (μ₁ := μ₁) ⟨hA.trans h₀₁, hB⟩
  set αG := growParam A B μ₀ μ₁
  have hm : (μ₀ - B)⁻¹ < (μ₀ - A)⁻¹ := hG.1.trans hG.2
  have hpos (α : ℝ) (hα : α ∈ Ico αG (μ₀ - A)⁻¹) : 0 < 1 + α * (c - μ₀) :=
    one_add_mul_sub_pos_of_mem_Ioc hA h₀B ⟨hG.1.trans_le hα.1, hα.2.le⟩ ⟨hA.trans hc.1, hc.2⟩
  have hmax : 0 < 1 + (μ₀ - A)⁻¹ * (c - μ₀) :=
    one_add_mul_sub_pos_of_mem_Ioc hA h₀B ⟨hm, le_rfl⟩ ⟨hA.trans hc.1, hc.2⟩
  have hF := strictMonoOn_logBetRatio_left hc.1 hmax hpos
  -- The difference of the two sides is strictly decreasing.
  set D : ℝ → ℝ := fun α ↦ logBetRatioChord A B μ₀ α αG μ₁ - logBetRatio μ₀ α (μ₀ - A)⁻¹ c
    with hD_def
  have hD : StrictAntiOn D (Ico αG (μ₀ - A)⁻¹) := fun α hα α' hα' h ↦
    sub_lt_sub (strictAntiOn_logBetRatioChord_left hA h₀B ⟨hA.trans h₀₁, hB⟩ hG hα hα' h)
      (hF hα hα' h)
  have hsub : Ico αG (μ₀ - A)⁻¹ ⊆ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := Ico_subset_Ioo_left hG.1
  have hDc : ContinuousOn D (Ico αG (μ₀ - A)⁻¹) :=
    ((continuousOn_logBetRatioChord_left hA h₀B hG μ₁).mono hsub).sub
        (continuousOn_logBetRatio_left hmax.ne' fun α hα ↦ (hpos α hα).ne')
  -- It is positive at `α_G`, and negative near `α_max`.
  have hD₀ : 0 < D αG := by
    have h := strictAntiOn_logBetRatio_right (s := Icc αG (μ₀ - A)⁻¹) hc.1
      (hpos αG (left_mem_Ico.2 hG.2)) (fun β hβ ↦ one_add_mul_sub_pos_of_mem_Ioc hA h₀B
        ⟨hG.1.trans_le hβ.1, hβ.2⟩ ⟨hA.trans hc.1, hc.2⟩)
      (left_mem_Icc.2 hG.2.le) (right_mem_Icc.2 hG.2.le) hG.2
    simpa [hD_def] using h
  obtain ⟨α₁, hα₁, hDα₁⟩ : ∃ α₁ ∈ Ioo αG (μ₀ - A)⁻¹, D α₁ < 0 := by
    have h₁ := (tendsto_logBetRatioChord_atBot hA h₀B hG hB).eventually_lt_atBot
      (logBetRatio μ₀ αG (μ₀ - A)⁻¹ c)
    obtain ⟨α₁, hα₁, h⟩ := (h₁.and (Ioo_mem_nhdsLT hG.2)).exists
    exact ⟨α₁, h, sub_neg.2 (hα₁.trans (hF (left_mem_Ico.2 hG.2) ⟨h.1.le, h.2⟩ h.1))⟩
  obtain ⟨α, hα, hDα⟩ := intermediate_value_Ioo' hα₁.1.le
    (hDc.mono fun α hα ↦ ⟨hα.1, hα.2.trans_lt hα₁.2⟩) ⟨hDα₁, hD₀⟩
  refine ⟨α, ⟨⟨hα.1, hα.2.trans hα₁.2⟩, (sub_eq_zero.1 hDα).symm⟩, fun α' ⟨hα', h'⟩ ↦ ?_⟩
  exact hD.injOn ⟨hα'.1.le, hα'.2⟩ ⟨hα.1.le, hα.2.trans hα₁.2⟩
    ((sub_eq_zero.2 h'.symm).trans hDα.symm)

/-- The mirror image of `existsUnique_logBetRatio_eq_logBetRatioChord`: for `μ₁ < μ₀` and
`c ∈ [A, μ₀)`, there is a unique `α ∈ (α_min, α_G)` with `F_{α,α_min}(c) = G_{α,α_G}(μ₁)`. For
`c = μ₁` this is the parameter of [AC26, Theorem 2 (a)], and for `c = A` that of
[AC26, Theorem 2 (b)]. -/
lemma existsUnique_logBetRatio_eq_logBetRatioChord_of_lt (hA : A < μ₁) (h₁₀ : μ₁ < μ₀) (hB : μ₀ < B)
    (hc : c ∈ Ico A μ₀) :
    ∃! α, α ∈ Ioo (μ₀ - B)⁻¹ (growParam A B μ₀ μ₁) ∧
      logBetRatio μ₀ α (μ₀ - B)⁻¹ c = logBetRatioChord A B μ₀ α (growParam A B μ₀ μ₁) μ₁ := by
  have h := existsUnique_logBetRatio_eq_logBetRatioChord (A := A) (B := B) (μ₀ := A + B - μ₀)
    (μ₁ := A + B - μ₁) (c := A + B - c) (by linarith) (by linarith) (by linarith)
    ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hinv : (A + B - μ₀ - A)⁻¹ = -(μ₀ - B)⁻¹ := by
    rw [← inv_neg]
    congr 1
    ring
  rw [growParam_add_sub, hinv] at h
  rw [← (Equiv.neg ℝ).existsUnique_congr_right] at h
  simpa only [Equiv.neg_apply, logBetRatio_sub_neg_neg, logBetRatioChord_add_sub_neg_neg, mem_Ioo,
    neg_lt_neg_iff, and_comm (a := _ < growParam A B μ₀ μ₁)] using h

/-! ### The two-sided REGROW parameter -/

/-- The two-sided REGROW parameter is the GROW parameter for the middle of `[A, B]`. -/
lemma twoSidedRegrowParam_eq_growParam (A B μ₀ : ℝ) :
    twoSidedRegrowParam A B μ₀ = growParam A B μ₀ ((A + B) / 2) := by
  simp [twoSidedRegrowParam, growParam]

lemma twoSidedRegrowParam_mem_Ioo (hA : A < μ₀) (hB : μ₀ < B) :
    twoSidedRegrowParam A B μ₀ ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹ := by
  rw [twoSidedRegrowParam_eq_growParam]
  exact growParam_mem_Ioo hA hB ⟨by linarith, by linarith⟩

/-- At the two-sided REGROW parameter, `F_{α,α_min}(A) = -log 2`. -/
lemma logBetRatio_twoSidedRegrowParam_left (hA : A < μ₀) (hB : μ₀ < B) :
    logBetRatio μ₀ (twoSidedRegrowParam A B μ₀) (μ₀ - B)⁻¹ A = -Real.log 2 := by
  have h₀B := (sub_pos.2 hB).ne'
  have hAB := (sub_pos.2 (hA.trans hB)).ne'
  have h : 1 + (μ₀ - B)⁻¹ * (A - μ₀) = (B - A) / (B - μ₀) := by
    rw [← neg_sub B μ₀]
    field_simp
    ring
  rw [logBetRatio, twoSidedRegrowParam_eq_growParam, one_add_growParam_mul_sub_left hA hB, h,
    ← Real.log_inv]
  congr 1
  field_simp
  ring

/-- At the two-sided REGROW parameter, `F_{α,α_max}(B) = -log 2`. -/
lemma logBetRatio_twoSidedRegrowParam_right (hA : A < μ₀) (hB : μ₀ < B) :
    logBetRatio μ₀ (twoSidedRegrowParam A B μ₀) (μ₀ - A)⁻¹ B = -Real.log 2 := by
  have h₀A := (sub_pos.2 hA).ne'
  have hAB := (sub_pos.2 (hA.trans hB)).ne'
  have h : 1 + (μ₀ - A)⁻¹ * (B - μ₀) = (B - A) / (μ₀ - A) := by
    field_simp
    ring
  rw [logBetRatio, twoSidedRegrowParam_eq_growParam, one_add_growParam_mul_sub_right hA hB, h,
    ← Real.log_inv]
  congr 1
  field_simp
  ring

end Arnold2026Optimal
