/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.CoinBetting
public import Arnold2026Optimal.ForLMLExplore.Analysis.Convex.Envelope
import LMLExplore.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# The c-envelope

The c-envelope of a Borel function `f` on `[A, B]` is the infimum `f^c (x)` of the means of `f`
under the laws on `[A, B]` with mean `x`, among those under which `f` has a well-defined mean
[AC26, Appendix C]. It is the convex envelope of the extension of `f` by `+∞`, and [AC26, Lemma 1]
follows from the properties of `LMLExplore.convexEnvelope`.

## Main definitions

* `cEnvelope A B f`: the c-envelope of `f` on `[A, B]`, with values in `EReal`.

## Main statements

* `cEnvelope_eq_convexEnvelope`: the c-envelope is the convex envelope.
* `cEnvelope_le`, `monotoneOn_cEnvelope`, `antitoneOn_cEnvelope`, `cEnvelope_eq_self_of_convexOn`,
  `cEnvelope_eq_chord_of_concaveOn`, `cEnvelope_eq_iInf_chord`: the claims of [AC26, Lemma 1].

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory Set LMLExplore

namespace Arnold2026Optimal

variable {A B x : ℝ} {f : ℝ → ℝ}

/-- The **c-envelope** of `f` on `[A, B]` [AC26, (12)]: the infimum of the means of `f` under the
laws on `[A, B]` with mean `x`, among those under which `f` has a well-defined mean in
`[-∞, +∞]`. -/
noncomputable def cEnvelope (A B : ℝ) (f : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨅ (Q : Measure (Icc A B)) (_ : Q ∈ meanLaws A B {x} ∧
    EIntegrable (fun y : Icc A B ↦ (f y : EReal)) Q), ∫ᵉ y, (f y : EReal) ∂Q

open Classical in
/-- The extension by `⊤` of a function on `[A, B]`. -/
private lemma extend_eq_ite (A B : ℝ) (f : ℝ → ℝ) :
    Function.extend (Subtype.val : Icc A B → ℝ) (fun y ↦ (f y : EReal)) ⊤ =
      fun y ↦ if y ∈ Icc A B then (f y : EReal) else ⊤ := by
  ext y
  split_ifs with hy
  · exact Subtype.val_injective.extend_apply _ _ (⟨y, hy⟩ : Icc A B)
  · exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.property)

open Classical in
/-- The c-envelope of a Borel function on `[A, B]` is the convex envelope of its extension by `⊤`
off `[A, B]`. -/
lemma cEnvelope_eq_convexEnvelope (hf : Measurable fun y : Icc A B ↦ f y) (x : ℝ) :
    cEnvelope A B f x =
      convexEnvelope (fun y ↦ if y ∈ Icc A B then (f y : EReal) else ⊤) x := by
  rw [← extend_eq_ite, convexEnvelope_extend_eq_iInf_eintegral Subtype.val_injective
    measurable_subtypeVal hf.coe_real_ereal, cEnvelope]
  refine iInf_congr fun Q ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  rw [mem_meanLaws_iff, mem_singleton_iff]
  exact ⟨fun ⟨⟨h, hx⟩, hfQ⟩ ↦ ⟨h, integrable_coe_Icc Q, hx, hfQ⟩,
    fun ⟨h, _, hx, hfQ⟩ ↦ ⟨⟨h, hx⟩, hfQ⟩⟩

/-- The c-envelope of a function is below the function, a part of [AC26, Lemma 1]. -/
lemma cEnvelope_le (hf : Measurable fun y : Icc A B ↦ f y) (hx : x ∈ Icc A B) :
    cEnvelope A B f x ≤ f x := by
  classical
  rw [cEnvelope_eq_convexEnvelope hf]
  exact (convexEnvelope_le _ x).trans_eq (ite_eq_left hx)

/-- The c-envelope of a function that is nondecreasing on `[A, B]` is nondecreasing on `[A, B]`, a
part of [AC26, Lemma 1]. -/
lemma monotoneOn_cEnvelope (hf : Measurable fun y : Icc A B ↦ f y)
    (hmono : MonotoneOn f (Icc A B)) : MonotoneOn (cEnvelope A B f) (Icc A B) := by
  classical
  simp only [funext (cEnvelope_eq_convexEnvelope hf)]
  refine monotoneOn_convexEnvelope (fun y hy ↦ ite_eq_right hy) fun y hy z hz hyz ↦ ?_
  simpa [hy.1, hy.2, hz.1, hz.2] using hmono hy hz hyz

/-- The c-envelope of a function that is nonincreasing on `[A, B]` is nonincreasing on `[A, B]`, a
part of [AC26, Lemma 1]. -/
lemma antitoneOn_cEnvelope (hf : Measurable fun y : Icc A B ↦ f y)
    (hanti : AntitoneOn f (Icc A B)) : AntitoneOn (cEnvelope A B f) (Icc A B) := by
  classical
  simp only [funext (cEnvelope_eq_convexEnvelope hf)]
  refine antitoneOn_convexEnvelope (fun y hy ↦ ite_eq_right hy) fun y hy z hz hyz ↦ ?_
  simpa [hy.1, hy.2, hz.1, hz.2] using hanti hy hz hyz

/-- A function that is convex on `[A, B]` is equal to its c-envelope on `[A, B]`, a part of
[AC26, Lemma 1]. -/
lemma cEnvelope_eq_self_of_convexOn (hf : Measurable fun y : Icc A B ↦ f y)
    (hconv : ConvexOn ℝ (Icc A B) f) (hx : x ∈ Icc A B) : cEnvelope A B f x = f x := by
  classical
  rw [cEnvelope_eq_convexEnvelope hf,
    convexEnvelope_eq_self_iff.2 (TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv)]
  exact ite_eq_left hx

/-- The c-envelope of a function that is concave on `[A, B]` is its chord between `A` and `B`, a
part of [AC26, Lemma 1]. -/
lemma cEnvelope_eq_chord_of_concaveOn (hAB : A < B) (hf : Measurable fun y : Icc A B ↦ f y)
    (hconc : ConcaveOn ℝ (Icc A B) f) (hx : x ∈ Icc A B) :
    cEnvelope A B f x = ((B - x) / (B - A) * f A + (x - A) / (B - A) * f B : ℝ) := by
  classical
  have hBA := sub_pos.2 hAB
  have hA := left_mem_Icc.2 hAB.le
  have hB := right_mem_Icc.2 hAB.le
  rw [cEnvelope_eq_convexEnvelope hf, convexEnvelope_eq_chord hAB (by simp [hAB.le])
    (by simp [hAB.le]) (fun y hy ↦ ite_eq_right hy) (fun y hy ↦ ?_) hx]
  · simp only [ite_eq_left hA, ite_eq_left hB]
    norm_cast
  · simp only [ite_eq_left hA, ite_eq_left hB, ite_eq_left hy]
    norm_cast
    have h := hconc.2 hA hB (div_nonneg (sub_nonneg.2 hy.2) hBA.le)
      (div_nonneg (sub_nonneg.2 hy.1) hBA.le) (by field_simp; ring)
    refine h.trans_eq (congr_arg f ?_)
    simp only [smul_eq_mul]
    field_simp
    ring

/-- **The c-envelope through pairs of points** [AC26, (13)], the last part of [AC26, Lemma 1]: the
infimum over `x₁ ≤ x ≤ x₂` in `[A, B]` of the value at `x` of the chord of `f` between `x₁` and
`x₂`. For `x₁ = x₂`, the paper's convention `0 / 0 = 1` and Lean's `0 / 0 = 0` both give `f x`. -/
lemma cEnvelope_eq_iInf_chord (hf : Measurable fun y : Icc A B ↦ f y) (x : ℝ) :
    cEnvelope A B f x = ⨅ (x₁ ∈ Icc A B) (x₂ ∈ Icc A B) (_ : x₁ ≤ x ∧ x ≤ x₂),
      (((x₂ - x) / (x₂ - x₁) * f x₁ + (1 - (x₂ - x) / (x₂ - x₁)) * f x₂ : ℝ) : EReal) := by
  classical
  rw [cEnvelope_eq_convexEnvelope hf, convexEnvelope_eq_iInf_add]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun x₁ hx₁ ↦ le_iInf₂ fun x₂ hx₂ ↦ le_iInf fun ⟨h1, h2⟩ ↦ ?_
    have h12 : 0 ≤ x₂ - x₁ := by linarith
    have ht0 : 0 ≤ (x₂ - x) / (x₂ - x₁) := div_nonneg (by linarith) h12
    have ht1 : (x₂ - x) / (x₂ - x₁) ≤ 1 := div_le_one_of_le₀ (by linarith) h12
    have hmean : (1 - (1 - (x₂ - x) / (x₂ - x₁))) * x₁ + (1 - (x₂ - x) / (x₂ - x₁)) * x₂ = x := by
      rcases h12.eq_or_lt with h0 | h0
      · simp only [← h0, div_zero]
        linarith
      · field_simp
        ring
    refine (iInf_le _ (1 - (x₂ - x) / (x₂ - x₁))).trans ((iInf₂_le x₁ x₂).trans
      ((iInf_le _ ⟨⟨by linarith, by linarith⟩, hmean, by simp [hx₁.1, hx₁.2], by
        simp [hx₂.1, hx₂.2]⟩).trans_eq ?_))
    simp only [ite_eq_left hx₁, ite_eq_left hx₂, sub_sub_cancel]
    norm_cast
  · refine le_iInf fun t ↦ le_iInf₂ fun y z ↦ le_iInf fun ⟨ht, hx, hy, hz⟩ ↦ ?_
    have hy' : y ∈ Icc A B := by by_contra h; exact hy (ite_eq_right h)
    have hz' : z ∈ Icc A B := by by_contra h; exact hz (ite_eq_right h)
    simp only [ite_eq_left hy', ite_eq_left hz']
    rcases lt_trichotomy y z with hyz | rfl | hyz
    · have h0 := sub_pos.2 hyz
      have hw : (z - x) / (z - y) = 1 - t := by
        rw [div_eq_iff h0.ne', ← hx]
        ring
      refine (iInf₂_le y hy').trans ((iInf₂_le z hz').trans
        ((iInf_le _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).trans_eq ?_))
      rw [hw, sub_sub_cancel]
      norm_cast
    · obtain rfl : y = x := by linarith
      refine (iInf₂_le y hy').trans ((iInf₂_le y hy').trans
        ((iInf_le _ ⟨le_rfl, le_rfl⟩).trans_eq ?_))
      norm_cast
      simp only [sub_self, div_zero]
      ring
    · have h0 := sub_pos.2 hyz
      have hw : (y - x) / (y - z) = t := by
        rw [div_eq_iff h0.ne', ← hx]
        ring
      refine (iInf₂_le z hz').trans ((iInf₂_le y hy').trans
        ((iInf_le _ ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩).trans_eq ?_))
      rw [hw]
      norm_cast
      ring

end Arnold2026Optimal
