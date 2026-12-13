/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.CoinBetting
import Arnold2026Optimal.ForLMLExplore.Analysis.Convex.Envelope
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Integral.EReal
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# The e-power of the coin-betting e-variables

The e-power of `E_α : x ↦ 1 + α (x - μ₀)` under a law `Q` on `[A, B]` is the mean of
`f_α (x) = log (1 + α (x - μ₀))`, with `log 0 = -∞`. Its worst case over the laws of mean `μ` is the
convex envelope of `f_α` at `μ` [AC26, Appendix C], the chord between `A` and `B` since `f_α` is
concave, and it is attained by the law on `{A, B}` of mean `μ`. The e-power of `E_α` relative to
`GRO(Q)` is the infimum over the parameters `β` of the mean of `F_{α,β} = f_α - f_β`
[AC26, Appendix D]: this file bounds it above by the values at the point masses and at the laws on
`{A, B}`, and below by the affine minorants of the `F_{α,β}`.

## Main definitions

* `endpointLaw h μ`: the law on `{A, B}` of mean `μ`, the worst case of GROW [AC26, §3].

## Main statements

* `eintegral_endpointLaw_le`: the mean of a function above its chord is at least that under the law
  on `{A, B}` with the same mean, a part of [AC26, Lemma 1].
* `worstEPower_coinBet_singleton`: the worst-case e-power of `E_α` over the laws of mean `μ`.
* `add_eintegral_log_coinBet_le`: an affine minorant of `F_{α,β}`, equal to `c` at the mean of `Q`,
  gives `c + 𝔼_Q[f_β] ≤ 𝔼_Q[f_α]`.
* `logBetRatio_add_eintegral_log_coinBet_le`, `logBetRatioChord_add_eintegral_log_coinBet_le`: the
  cases of a convex and of a concave `F_{α,β}`, with `c = F_{α,β}(μ)` and `c = G_{α,β}(μ)`.
* `coe_le_worstRelEPower_coinBet_singleton`, `coe_le_worstRelEPower_coinBet_Iic`: lower bounds on
  the worst-case relative e-power, from affine minorants of the `F_{α,β}`.
* `worstRelEPower_coinBet_le_logBetRatio`, `worstRelEPower_coinBet_le_logBetRatioChord`: upper
  bounds from a point mass and from a law on `{A, B}`.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

variable {A B μ₀ α β μ : ℝ} {M : Set ℝ} {Q : Measure (Icc A B)} {S 𝒬 : Set (Measure (Icc A B))}

/-! ### The logarithm of a coin-betting function -/

lemma log_coinBet_of_pos {x : Icc A B} (h : 0 < 1 + α * ((x : ℝ) - μ₀)) :
    ENNReal.log (coinBet μ₀ α x) = (Real.log (1 + α * ((x : ℝ) - μ₀)) : ℝ) := by
  rw [coinBet_apply, ENNReal.log_ofReal_of_pos h]

lemma log_coinBet_of_nonpos {x : Icc A B} (h : 1 + α * ((x : ℝ) - μ₀) ≤ 0) :
    ENNReal.log (coinBet μ₀ α x) = ⊥ := by
  rw [coinBet_apply, ENNReal.ofReal_of_nonpos h, ENNReal.log_zero]

/-- On a bounded interval, the logarithm of a coin-betting function is bounded above. -/
lemma exists_log_coinBet_le (A B μ₀ α : ℝ) :
    ∃ c : EReal, c ≠ ⊤ ∧ ∀ x : Icc A B, ENNReal.log (coinBet μ₀ α x) ≤ c := by
  refine ⟨ENNReal.log (ENNReal.ofReal (1 + |α| * max |A - μ₀| |B - μ₀|)),
    ENNReal.log_eq_top_iff.not.2 ENNReal.ofReal_ne_top, fun x ↦ ?_⟩
  refine ENNReal.log_le_log (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
  calc α * ((x : ℝ) - μ₀) ≤ |α| * |(x : ℝ) - μ₀| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |α| * max |A - μ₀| |B - μ₀| := by
      gcongr
      exact abs_le_max_abs_abs (by linarith [x.property.1]) (by linarith [x.property.2])

lemma eintegrable_log_coinBet (Q : Measure (Icc A B)) [IsFiniteMeasure Q] (μ₀ α : ℝ) :
    EIntegrable (fun x ↦ ENNReal.log (coinBet μ₀ α x)) Q := by
  obtain ⟨c, hc, h⟩ := exists_log_coinBet_le A B μ₀ α
  exact eintegrable_of_le (ae_of_all _ h) hc

lemma eintegral_log_coinBet_ne_top (Q : Measure (Icc A B)) [IsFiniteMeasure Q] (μ₀ α : ℝ) :
    ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂Q ≠ ⊤ := by
  obtain ⟨c, hc, h⟩ := exists_log_coinBet_le A B μ₀ α
  exact (eintegral_lt_top_of_le (ae_of_all _ h) hc).ne

/-- If `1 + α (x - μ₀)` is positive on `[A, B]`, its logarithm is integrable under every finite
measure. -/
lemma integrable_log_coinBet (hA : A < μ₀) (hB : μ₀ < B) (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹)
    (Q : Measure (Icc A B)) [IsFiniteMeasure Q] :
    Integrable (fun x : Icc A B ↦ Real.log (1 + α * ((x : ℝ) - μ₀))) Q := by
  have hc : Continuous fun x : Icc A B ↦ Real.log (1 + α * ((x : ℝ) - μ₀)) :=
    Continuous.log (by fun_prop) fun x ↦ (one_add_mul_sub_pos_of_mem_Ioo hA hB hα x.property).ne'
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- If `1 + α (x - μ₀)` is positive on `[A, B]`, the e-power of `E_α` is a real integral. -/
lemma eintegral_log_coinBet_eq_integral (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (Q : Measure (Icc A B)) [IsFiniteMeasure Q] :
    ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂Q =
      ((∫ x, Real.log (1 + α * ((x : ℝ) - μ₀)) ∂Q : ℝ) : EReal) := by
  rw [← eintegral_eq_integral (integrable_log_coinBet hA hB hα Q)]
  exact eintegral_congr fun x ↦
    log_coinBet_of_pos (one_add_mul_sub_pos_of_mem_Ioo hA hB hα x.property)

/-! ### Point masses and laws on the endpoints -/

/-- The point mass at `x` has the mean `x`. -/
lemma dirac_mem_meanLaws {x : Icc A B} (hx : (x : ℝ) ∈ M) : Measure.dirac x ∈ meanLaws A B M :=
  mem_meanLaws_iff.2 ⟨inferInstance, by simpa using hx⟩

/-- The law on the endpoints `{A, B}` of `[A, B]` with mean `μ`, that is
`(B - μ) / (B - A) δ_A + (μ - A) / (B - A) δ_B`. It is the worst case of GROW [AC26, §3]. -/
noncomputable def endpointLaw (hAB : A ≤ B) (μ : ℝ) : Measure (Icc A B) :=
  ENNReal.ofReal ((B - μ) / (B - A)) • Measure.dirac ⟨A, left_mem_Icc.2 hAB⟩ +
    ENNReal.ofReal ((μ - A) / (B - A)) • Measure.dirac ⟨B, right_mem_Icc.2 hAB⟩

lemma endpointLaw_mem_meanLaws (hAB : A < B) (hμ : μ ∈ Icc A B) (hM : μ ∈ M) :
    endpointLaw hAB.le μ ∈ meanLaws A B M := by
  have hBA := sub_pos.2 hAB
  have h0 : 0 ≤ (B - μ) / (B - A) := div_nonneg (sub_nonneg.2 hμ.2) hBA.le
  have h1 : 0 ≤ (μ - A) / (B - A) := div_nonneg (sub_nonneg.2 hμ.1) hBA.le
  refine mem_meanLaws_iff.2 ⟨⟨?_⟩, ?_⟩
  · simp only [endpointLaw, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring
  · rw [endpointLaw, integral_add_measure
      ((integrable_coe_Icc _).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_coe_Icc _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal h1]
    convert! hM using 1
    simp only [smul_eq_mul]
    field_simp
    ring

/-- The mean of a function under the law on the endpoints with mean `μ` is the value at `μ` of its
chord. -/
lemma eintegral_endpointLaw (hAB : A < B) (hμ : μ ∈ Icc A B) (f : Icc A B → EReal) :
    ∫ᵉ x, f x ∂(endpointLaw hAB.le μ) =
      (((B - μ) / (B - A) : ℝ) : EReal) * f ⟨A, left_mem_Icc.2 hAB.le⟩ +
        (((μ - A) / (B - A) : ℝ) : EReal) * f ⟨B, right_mem_Icc.2 hAB.le⟩ := by
  have hBA := sub_pos.2 hAB
  rw [endpointLaw, eintegral_add_measure, eintegral_smul_measure ENNReal.ofReal_ne_top,
    eintegral_smul_measure ENNReal.ofReal_ne_top, eintegral_dirac, eintegral_dirac,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (div_nonneg (sub_nonneg.2 hμ.2) hBA.le),
    max_eq_left (div_nonneg (sub_nonneg.2 hμ.1) hBA.le)]

/-- **Among the laws on `[A, B]` with a given mean, the one on the endpoints minimizes the mean of a
concave function**, a part of [AC26, Lemma 1]. Concavity is used as the bound by the chord between
the endpoints, at which the function is not `⊤`. -/
lemma eintegral_endpointLaw_le (hAB : A < B) [IsProbabilityMeasure Q] {f : Icc A B → EReal}
    (hf : Measurable f) (hfQ : EIntegrable f Q) (hfA : f ⟨A, left_mem_Icc.2 hAB.le⟩ ≠ ⊤)
    (hfB : f ⟨B, right_mem_Icc.2 hAB.le⟩ ≠ ⊤)
    (hchord : ∀ y : Icc A B, (((B - y) / (B - A) : ℝ) : EReal) * f ⟨A, left_mem_Icc.2 hAB.le⟩ +
      (((y - A) / (B - A) : ℝ) : EReal) * f ⟨B, right_mem_Icc.2 hAB.le⟩ ≤ f y) :
    ∫ᵉ x, f x ∂(endpointLaw hAB.le (∫ x, (x : ℝ) ∂Q)) ≤ ∫ᵉ x, f x ∂Q := by
  have hmean := integral_coe_mem_Icc Q
  -- the extension of `f` by `⊤`
  set F : ℝ → EReal := Function.extend Subtype.val f ⊤
  have hF (y : Icc A B) : F y = f y := Subtype.val_injective.extend_apply _ _ y
  have hF_off (y : ℝ) (hy : y ∉ Icc A B) : F y = ⊤ :=
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.property)
  have hFA : F A = f ⟨A, left_mem_Icc.2 hAB.le⟩ := hF ⟨A, left_mem_Icc.2 hAB.le⟩
  have hFB : F B = f ⟨B, right_mem_Icc.2 hAB.le⟩ := hF ⟨B, right_mem_Icc.2 hAB.le⟩
  rw [eintegral_endpointLaw hAB hmean, ← hFA, ← hFB,
    ← LMLExplore.convexEnvelope_eq_chord hAB (hFA ▸ hfA) (hFB ▸ hfB) hF_off (fun y hy ↦ ?_) hmean]
  · exact LMLExplore.convexEnvelope_integral_le_eintegral (integrable_coe_Icc Q) hf.aemeasurable hfQ
      (ae_of_all _ fun x ↦ (hF x).le)
  · rw [hFA, hFB, hF ⟨y, hy⟩]
    exact hchord ⟨y, hy⟩

/-! ### The worst-case e-power -/

/-- The logarithm of a coin-betting e-variable is above its chord. -/
lemma chord_le_log_coinBet (hA : A < μ₀) (hB : μ₀ < B) (hα : α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹)
    (y : Icc A B) :
    (((B - y) / (B - A) : ℝ) : EReal) *
        ENNReal.log (coinBet μ₀ α ⟨A, left_mem_Icc.2 (hA.trans hB).le⟩) +
      (((y - A) / (B - A) : ℝ) : EReal) *
        ENNReal.log (coinBet μ₀ α ⟨B, right_mem_Icc.2 (hA.trans hB).le⟩) ≤
      ENNReal.log (coinBet μ₀ α y) := by
  have hBA := sub_pos.2 (hA.trans hB)
  have h0 : 0 ≤ (B - y) / (B - A) := div_nonneg (sub_nonneg.2 y.property.2) hBA.le
  have h1 : 0 ≤ (y - A) / (B - A) := div_nonneg (sub_nonneg.2 y.property.1) hBA.le
  have hsum : (B - y) / (B - A) + (y - A) / (B - A) = 1 := by field_simp; ring
  obtain ⟨hαA, hαB⟩ := (mem_Icc_param_iff hA hB).1 hα
  have h := ENNReal.mul_log_add_mul_log_le_log (s := ((B - y) / (B - A)).toNNReal)
    (t := ((y - A) / (B - A)).toNNReal) (by rw [← Real.toNNReal_add h0 h1, hsum, Real.toNNReal_one])
    (coinBet μ₀ α ⟨A, left_mem_Icc.2 (hA.trans hB).le⟩)
    (coinBet μ₀ α ⟨B, right_mem_Icc.2 (hA.trans hB).le⟩)
  rw [Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h1] at h
  refine h.trans_eq (congr_arg _ ?_)
  have hy : 1 + α * ((y : ℝ) - μ₀) = (B - y) / (B - A) * (1 + α * (A - μ₀)) +
      (y - A) / (B - A) * (1 + α * (B - μ₀)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sub_mul_one_add_mul_sub,
      mul_div_cancel_left₀ _ hBA.ne']
  rw [coinBet_apply _ _ y, hy,
    ENNReal.ofReal_add (mul_nonneg h0 hαA) (mul_nonneg h1 hαB), ENNReal.ofReal_mul h0,
    ENNReal.ofReal_mul h1]
  rfl

/-- Among the laws on `[A, B]` with a given mean, the one on the endpoints minimizes the e-power of
a coin-betting e-variable. -/
lemma eintegral_log_coinBet_endpointLaw_le (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (Q : Measure (Icc A B)) [IsProbabilityMeasure Q] :
    ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂(endpointLaw (hA.trans hB).le (∫ x, (x : ℝ) ∂Q)) ≤
      ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂Q :=
  eintegral_endpointLaw_le (hA.trans hB) (measurable_coinBet μ₀ α).ennreal_log
    (eintegrable_log_coinBet Q μ₀ α) (ENNReal.log_eq_top_iff.not.2 ENNReal.ofReal_ne_top)
    (ENNReal.log_eq_top_iff.not.2 ENNReal.ofReal_ne_top) (chord_le_log_coinBet hA hB hα)

/-- **The worst-case e-power of `E_α` over the laws of mean `μ`** is the value at `μ` of the chord
of `f_α = log (1 + α (· - μ₀))`, its convex envelope [AC26, proof of Theorem 1]. -/
lemma worstEPower_coinBet_singleton (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) (hμ : μ ∈ Icc A B) :
    worstEPower (meanLaws A B {μ}) (coinBet μ₀ α) =
      (((B - μ) / (B - A) : ℝ) : EReal) *
          ENNReal.log (coinBet μ₀ α ⟨A, left_mem_Icc.2 (hA.trans hB).le⟩) +
        (((μ - A) / (B - A) : ℝ) : EReal) *
          ENNReal.log (coinBet μ₀ α ⟨B, right_mem_Icc.2 (hA.trans hB).le⟩) := by
  rw [← eintegral_endpointLaw (hA.trans hB) hμ fun x ↦ ENNReal.log (coinBet μ₀ α x)]
  refine le_antisymm (worstEPower_le (endpointLaw_mem_meanLaws (hA.trans hB) hμ rfl))
    (le_worstEPower_iff.2 fun Q hQ ↦ ?_)
  obtain ⟨_, hQμ⟩ := mem_meanLaws_iff.1 hQ
  exact mem_singleton_iff.1 hQμ ▸ eintegral_log_coinBet_endpointLaw_le hA hB hα Q

/-! ### Lower bounds on the worst-case relative e-power -/

/-- **An affine minorant of `F_{α,β}` bounds the difference of two e-powers.** Let
`α ∈ ((μ₀ - B)⁻¹, (μ₀ - A)⁻¹)`. If an affine function that is equal to `c` at the mean of `Q` is
below `F_{α,β}` where `1 + β (x - μ₀)` is positive, then `c + 𝔼_Q[f_β] ≤ 𝔼_Q[f_α]`. For a convex
`F_{α,β}`, the tangent at the mean gives `c = F_{α,β}(μ)`, and for a concave one, the chord gives
`c = G_{α,β}(μ)` [AC26, proof of Theorem 1]. -/
lemma add_eintegral_log_coinBet_le (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) [IsProbabilityMeasure Q] {c s : ℝ}
    (h : ∀ x ∈ Icc A B, 0 < 1 + β * (x - μ₀) →
      c + s * (x - ∫ y, (y : ℝ) ∂Q) ≤ logBetRatio μ₀ α β x) :
    c + ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q ≤ ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂Q := by
  have hm : AEMeasurable (fun x ↦ ENNReal.log (coinBet μ₀ β x)) Q :=
    (measurable_coinBet μ₀ β).ennreal_log.aemeasurable
  by_cases hbot : ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q = ⊥
  · simp [hbot]
  have htop := eintegral_log_coinBet_ne_top Q μ₀ β
  have hint := integrable_toReal_of_eintegral_ne_bot_of_ne_top hm hbot htop
  have hx := integrable_coe_Icc Q
  -- almost surely, `1 + β (x - μ₀)` is positive
  have hle : ∀ᵐ x : Icc A B ∂Q, c + s * ((x : ℝ) - ∫ y, (y : ℝ) ∂Q) +
      (ENNReal.log (coinBet μ₀ β x)).toReal ≤ Real.log (1 + α * ((x : ℝ) - μ₀)) := by
    filter_upwards [ae_ne_bot_of_eintegral_ne_bot hm hbot] with x hxb
    have hpos : 0 < 1 + β * ((x : ℝ) - μ₀) := by
      by_contra hneg
      exact hxb (log_coinBet_of_nonpos (not_lt.1 hneg))
    have hαx := one_add_mul_sub_pos_of_mem_Ioo hA hB hα x.property
    have := h x x.property hpos
    rw [logBetRatio_eq_sub hαx.ne' hpos.ne'] at this
    rw [log_coinBet_of_pos hpos, EReal.toReal_coe]
    linarith
  have hs : Integrable (fun x : Icc A B ↦ s * ((x : ℝ) - ∫ y, (y : ℝ) ∂Q)) Q :=
    (hx.sub (integrable_const _)).const_mul s
  have hcs : Integrable (fun x : Icc A B ↦ c + s * ((x : ℝ) - ∫ y, (y : ℝ) ∂Q)) Q :=
    (integrable_const c).add hs
  have h_int := integral_mono_ae (hcs.add hint)
    (integrable_log_coinBet hA hB hα Q) hle
  have hs0 : ∫ x : Icc A B, s * ((x : ℝ) - ∫ y, (y : ℝ) ∂Q) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub hx (integrable_const _)]
    simp
  simp only [Pi.add_apply] at h_int
  rw [integral_add hcs hint, integral_add (integrable_const c) hs, hs0,
    integral_const, probReal_univ, one_smul, add_zero] at h_int
  rw [eintegral_log_coinBet_eq_integral hA hB hα, eintegral_eq_integral_toReal hm hbot htop,
    ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.2 h_int

/-- If `F_{α,β}` is convex where `1 + β (x - μ₀)` is positive, then
`F_{α,β}(μ) + 𝔼_Q[f_β] ≤ 𝔼_Q[f_α]` for a law `Q` of mean `μ` under which `𝔼_Q[f_β]` is not `-∞`, for
every `α ∈ ((μ₀ - B)⁻¹, (μ₀ - A)⁻¹)` [AC26, proof of Theorem 1]. Under the other laws, `𝔼_Q[f_β]` is
`-∞` and the bound holds for any value in place of `F_{α,β}(μ)`. -/
lemma logBetRatio_add_eintegral_log_coinBet_le (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) [IsProbabilityMeasure Q]
    (hconv : ConvexOn ℝ {x ∈ Icc A B | 0 < 1 + β * (x - μ₀)} (logBetRatio μ₀ α β)) :
    logBetRatio μ₀ α β (∫ y, (y : ℝ) ∂Q) + ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q ≤
      ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂Q := by
  classical
  have hm : AEMeasurable (fun x ↦ ENNReal.log (coinBet μ₀ β x)) Q :=
    (measurable_coinBet μ₀ β).ennreal_log.aemeasurable
  by_cases hbot : ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q = ⊥
  · simp [hbot]
  have htop := eintegral_log_coinBet_ne_top Q μ₀ β
  have hintβ := integrable_toReal_of_eintegral_ne_bot_of_ne_top hm hbot htop
  have hintα := integrable_log_coinBet hA hB hα Q
  have hint : Integrable (fun x : Icc A B ↦ Real.log (1 + α * ((x : ℝ) - μ₀)) -
      (ENNReal.log (coinBet μ₀ β x)).toReal) Q := hintα.sub hintβ
  -- Jensen's inequality for the extension of `F_{α,β}` by `⊤`
  have hJ := LMLExplore.le_eintegral_of_convex_epigraph
    (f := fun x ↦ if x ∈ {x ∈ Icc A B | 0 < 1 + β * (x - μ₀)} then (logBetRatio μ₀ α β x : EReal)
      else ⊤) (TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv) (integrable_coe_Icc Q)
    (g := fun x : Icc A B ↦ ((Real.log (1 + α * ((x : ℝ) - μ₀)) -
      (ENNReal.log (coinBet μ₀ β x)).toReal : ℝ) : EReal))
    hint.aestronglyMeasurable.aemeasurable.coe_real_ereal ?_ ?_
  · rw [eintegral_eq_integral hint] at hJ
    have hmem : ∫ y, (y : ℝ) ∂Q ∈ {x ∈ Icc A B | 0 < 1 + β * (x - μ₀)} := by
      by_contra h
      rw [ite_eq_right h] at hJ
      exact EReal.coe_ne_top _ (top_le_iff.1 hJ)
    rw [ite_eq_left hmem, EReal.coe_le_coe_iff, integral_sub hintα hintβ] at hJ
    rw [eintegral_log_coinBet_eq_integral hA hB hα, eintegral_eq_integral_toReal hm hbot htop,
      ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · refine eintegrable_of_eintegral_ne_bot ?_
    rw [eintegral_eq_integral hint]
    exact EReal.coe_ne_bot _
  · filter_upwards [ae_ne_bot_of_eintegral_ne_bot hm hbot] with x hxb
    have hpos : 0 < 1 + β * ((x : ℝ) - μ₀) := by
      by_contra hneg
      exact hxb (log_coinBet_of_nonpos (not_lt.1 hneg))
    rw [ite_eq_left ⟨x.property, hpos⟩, log_coinBet_of_pos hpos, EReal.toReal_coe,
      logBetRatio_eq_sub (one_add_mul_sub_pos_of_mem_Ioo hA hB hα x.property).ne' hpos.ne']

/-- If `F_{α,β}` is concave on `[A, B]`, then `G_{α,β}(μ) + 𝔼_Q[f_β] ≤ 𝔼_Q[f_α]` for every law `Q`
of mean `μ` [AC26, proof of Theorem 1]. -/
lemma logBetRatioChord_add_eintegral_log_coinBet_le (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) [IsProbabilityMeasure Q]
    (hconc : ConcaveOn ℝ (Icc A B) (logBetRatio μ₀ α β)) :
    logBetRatioChord A B μ₀ α β (∫ y, (y : ℝ) ∂Q) + ∫ᵉ x, ENNReal.log (coinBet μ₀ β x) ∂Q ≤
      ∫ᵉ x, ENNReal.log (coinBet μ₀ α x) ∂Q := by
  refine add_eintegral_log_coinBet_le hA hB hα
    (s := (logBetRatio μ₀ α β B - logBetRatio μ₀ α β A) / (B - A)) fun x hx _ ↦ ?_
  have h := logBetRatioChord_sub_logBetRatioChord A B μ₀ α β (∫ y, (y : ℝ) ∂Q) x
  have h' := logBetRatioChord_le_logBetRatio hconc (hA.trans hB) hx
  rw [div_mul_eq_mul_div, mul_comm, ← h]
  linarith

/-- **A lower bound on the worst-case relative e-power** of `E_α` for the mean `μ₀` against the laws
of mean in `M`: a real `c` such that each `F_{α,β}`, with `β ∈ [(μ₀ - B)⁻¹, (μ₀ - A)⁻¹]`, has at
each mean `μ ∈ M` an affine minorant with the value `c` at `μ`. -/
lemma coe_le_worstRelEPower_coinBet_singleton (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) {c : ℝ}
    (h : ∀ μ ∈ M, μ ∈ Icc A B → ∀ β ∈ Icc (μ₀ - B)⁻¹ (μ₀ - A)⁻¹, ∃ s : ℝ, ∀ x ∈ Icc A B,
      0 < 1 + β * (x - μ₀) → c + s * (x - μ) ≤ logBetRatio μ₀ α β x) :
    c ≤ worstRelEPower (meanLaws A B {μ₀}) (meanLaws A B M) (coinBet μ₀ α) := by
  rw [coe_le_worstRelEPower_iff_of_isCompleteClass
    (fun _ hP ↦ measure_univ_le_one_of_mem_meanLaws hP) (isCompleteClass_coinBet_singleton hA hB)
    (fun _ _ ↦ le_top) fun Q (hQ : Q ∈ meanLaws A B M) ↦
      have := (mem_meanLaws_iff.1 hQ).1
      eintegral_log_coinBet_ne_top Q μ₀ α]
  rintro Q hQ _ ⟨β, hβ, rfl⟩
  obtain ⟨_, hQM⟩ := mem_meanLaws_iff.1 hQ
  obtain ⟨s, hs⟩ := h _ hQM (integral_coe_mem_Icc Q) β hβ
  exact add_eintegral_log_coinBet_le hA hB hα hs

/-- The same lower bound for the null of a mean at most `μ₀`, with the parameters
`β ∈ [0, (μ₀ - A)⁻¹]`. -/
lemma coe_le_worstRelEPower_coinBet_Iic (hA : A < μ₀) (hB : μ₀ < B)
    (hα : α ∈ Ioo (μ₀ - B)⁻¹ (μ₀ - A)⁻¹) {c : ℝ}
    (h : ∀ μ ∈ M, μ ∈ Icc A B → ∀ β ∈ Icc 0 (μ₀ - A)⁻¹, ∃ s : ℝ, ∀ x ∈ Icc A B,
      0 < 1 + β * (x - μ₀) → c + s * (x - μ) ≤ logBetRatio μ₀ α β x) :
    c ≤ worstRelEPower (meanLaws A B (Iic μ₀)) (meanLaws A B M) (coinBet μ₀ α) := by
  rw [coe_le_worstRelEPower_iff_of_isCompleteClass
    (fun _ hP ↦ measure_univ_le_one_of_mem_meanLaws hP) (isCompleteClass_coinBet_Iic hA hB)
    (fun _ _ ↦ le_top) fun Q (hQ : Q ∈ meanLaws A B M) ↦
      have := (mem_meanLaws_iff.1 hQ).1
      eintegral_log_coinBet_ne_top Q μ₀ α]
  rintro Q hQ _ ⟨β, hβ, rfl⟩
  obtain ⟨_, hQM⟩ := mem_meanLaws_iff.1 hQ
  obtain ⟨s, hs⟩ := h _ hQM (integral_coe_mem_Icc Q) β hβ
  exact add_eintegral_log_coinBet_le hA hB hα hs

/-! ### Upper bounds on the worst-case relative e-power -/

/-- The worst-case relative e-power of `E` is at most its e-power minus that of any e-variable,
under each alternative. -/
lemma worstRelEPower_le_sub {E E' : Icc A B → ℝ≥0∞} (hE' : IsEVar E' S) (hQ : Q ∈ 𝒬) :
    worstRelEPower S 𝒬 E ≤
      ∫ᵉ x, ENNReal.log (E x) ∂Q - ∫ᵉ x, ENNReal.log (E' x) ∂Q :=
  (worstRelEPower_le hQ).trans (EReal.sub_le_sub le_rfl (hE'.eintegral_log_le_maxEPower Q))

/-- If a point mass `δ_x` is an alternative, the worst-case relative e-power of `E_α` is at most
`F_{α,β}(x)`, for every e-variable `E_β`. -/
lemma worstRelEPower_coinBet_le_logBetRatio (hβ : IsEVar (coinBet μ₀ β) S) {x : Icc A B}
    (hx : Measure.dirac x ∈ 𝒬) (hαx : 0 < 1 + α * ((x : ℝ) - μ₀))
    (hβx : 0 < 1 + β * ((x : ℝ) - μ₀)) :
    worstRelEPower S 𝒬 (coinBet μ₀ α) ≤ logBetRatio μ₀ α β x := by
  refine (worstRelEPower_le_sub hβ hx).trans_eq ?_
  rw [eintegral_dirac, eintegral_dirac, log_coinBet_of_pos hαx, log_coinBet_of_pos hβx,
    ← EReal.coe_sub, logBetRatio_eq_sub hαx.ne' hβx.ne']

/-- If the law on the endpoints with mean `μ` is an alternative, the worst-case relative e-power of
`E_α` is at most `G_{α,β}(μ)`, for every e-variable `E_β`. -/
lemma worstRelEPower_coinBet_le_logBetRatioChord (hAB : A < B) (hβ : IsEVar (coinBet μ₀ β) S)
    (hμ : μ ∈ Icc A B) (hQ : endpointLaw hAB.le μ ∈ 𝒬) (hαA : 0 < 1 + α * (A - μ₀))
    (hαB : 0 < 1 + α * (B - μ₀)) (hβA : 0 < 1 + β * (A - μ₀)) (hβB : 0 < 1 + β * (B - μ₀)) :
    worstRelEPower S 𝒬 (coinBet μ₀ α) ≤ logBetRatioChord A B μ₀ α β μ := by
  refine (worstRelEPower_le_sub hβ hQ).trans_eq ?_
  rw [eintegral_endpointLaw hAB hμ, eintegral_endpointLaw hAB hμ, log_coinBet_of_pos hαA,
    log_coinBet_of_pos hαB, log_coinBet_of_pos hβA, log_coinBet_of_pos hβB]
  norm_cast
  rw [logBetRatioChord, logBetRatio_eq_sub hαA.ne' hβA.ne',
    logBetRatio_eq_sub hαB.ne' hβB.ne']
  ring

/-- If `1 + α (x - μ₀) ≤ 0` at a point `x` charged by `Q`, the e-power of `E_α` under `Q` is `⊥`. -/
lemma eintegral_log_coinBet_eq_bot {x : Icc A B} (hQx : Q {x} ≠ 0)
    (hαx : 1 + α * ((x : ℝ) - μ₀) ≤ 0) : ∫ᵉ y, ENNReal.log (coinBet μ₀ α y) ∂Q = ⊥ := by
  by_contra h
  have := ae_ne_bot_of_eintegral_ne_bot (measurable_coinBet μ₀ α).ennreal_log.aemeasurable h
  exact hQx (measure_mono_null (singleton_subset_iff.2 (by simpa using log_coinBet_of_nonpos hαx))
    (ae_iff.1 this))

/-- If `1 + α (x - μ₀) ≤ 0` at a point `x` charged by an alternative, the worst-case e-power of
`E_α` is `⊥`. -/
lemma worstEPower_coinBet_eq_bot {x : Icc A B} (hQ : Q ∈ 𝒬) (hQx : Q {x} ≠ 0)
    (hαx : 1 + α * ((x : ℝ) - μ₀) ≤ 0) : worstEPower 𝒬 (coinBet μ₀ α) = ⊥ :=
  le_bot_iff.1 ((worstEPower_le hQ).trans_eq (eintegral_log_coinBet_eq_bot hQx hαx))

/-- If `1 + α (x - μ₀) ≤ 0` at a point `x` charged by an alternative, the worst-case relative
e-power of `E_α` is `⊥`. -/
lemma worstRelEPower_coinBet_eq_bot {x : Icc A B} (hQ : Q ∈ 𝒬) (hQx : Q {x} ≠ 0)
    (hαx : 1 + α * ((x : ℝ) - μ₀) ≤ 0) : worstRelEPower S 𝒬 (coinBet μ₀ α) = ⊥ :=
  le_bot_iff.1 ((worstRelEPower_le hQ).trans_eq
    (by rw [eintegral_log_coinBet_eq_bot hQx hαx, EReal.bot_sub]))

end Arnold2026Optimal
