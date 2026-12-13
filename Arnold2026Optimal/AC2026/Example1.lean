/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import Statlib.EValues.Bernoulli

/-!
# Example 1: testing a Bernoulli

The null is the Bernoulli law `Ber(μ₀)` on `{0, 1}`, here `Bool` with `true` for `1`, and the
alternatives are the Bernoulli laws `Ber(μ)` with `μ > μ₀` (one-sided, `Q₁`) or `μ ≠ μ₀`
(two-sided, `Q₂`) [AC26, Example 1]. The e-variables are the functions below some
`Z_ε = (ε / μ₀, (1 - ε) / (1 - μ₀))`, `ε ∈ [0, 1]`; `Z_μ` is the GRO e-variable under `Ber(μ)`,
with e-power `kl(μ, μ₀)`; the GROW e-variable against both alternatives is the constant `1`, with
worst-case e-power `0`; and the REGROW e-variables are `Z_{ε₁}`, with
`ε₁ = (1 + (1 - μ₀) μ₀ ^ (μ₀ / (1 - μ₀)))⁻¹ > μ₀`, and `Z_{1/2}`, each the only REGROW one among
the `Z_ε`.

Both alternatives are of the form `Ber(μ)`, `μ ∈ T`, for a set `T` of means. The relative e-power of
`Z_ε` under `Ber(μ)` is `-kl(μ, ε)`. Let `T ⊆ [a, 1]` contain `1` and have `a` in its
closure. Then `Z_ε'` is REGROW when `kl(a, ε') = kl(1, ε')` (`isREGROW_bernoulliBet`). This is
used with `a = μ₀` for `Q₁` and `a = 0` for `Q₂`.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

/-- The e-variable `Z_ε` of [AC26, Example 1]: `ε / μ₀` at `1` (`true`) and `(1 - ε) / (1 - μ₀)` at
`0` (`false`). -/
noncomputable def bernoulliBet (μ₀ ε : ℝ) (b : Bool) : ℝ≥0∞ :=
  cond b (ENNReal.ofReal (ε / μ₀)) (ENNReal.ofReal ((1 - ε) / (1 - μ₀)))

@[simp]
lemma bernoulliBet_true (μ₀ ε : ℝ) : bernoulliBet μ₀ ε true = ENNReal.ofReal (ε / μ₀) := (rfl)

@[simp]
lemma bernoulliBet_false (μ₀ ε : ℝ) :
    bernoulliBet μ₀ ε false = ENNReal.ofReal ((1 - ε) / (1 - μ₀)) := (rfl)

section Lemmas

open InformationTheory LMLExplore unitInterval
open scoped NNReal

variable {μ₀ : I} {ε : ℝ}

/-! ### The e-variables and their e-powers -/

/-- The e-variables for `Ber(μ₀)` are the functions below some `Z_ε` with `ε ∈ [0, 1]`
[AC26, Example 1]. -/
lemma isEVar_singleton_bernoulliMeasure_iff (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1)
    {E : Bool → ℝ≥0∞} :
    IsEVar E {Ber(true, false, μ₀)} ↔ ∃ ε ∈ Icc (0 : ℝ) 1, E ≤ bernoulliBet μ₀ ε := by
  have h₁' : 0 < 1 - (μ₀ : ℝ) := sub_pos.2 h₁
  have h_iff : IsEVar E {Ber(true, false, μ₀)} ↔
      ENNReal.ofReal μ₀ * E true + ENNReal.ofReal (1 - μ₀) * E false ≤ 1 := by
    refine ⟨fun hE ↦ ?_, fun h ↦ ⟨.of_discrete, ?_⟩⟩
    · simpa [lintegral_bernoulliMeasure] using hE.lintegral_le_one (mem_singleton _)
    · rintro _ rfl
      simpa [lintegral_bernoulliMeasure] using h
  rw [h_iff]
  constructor
  · intro h
    -- both values of `E` are finite, and `ε = μ₀ E(1)`
    have ht : E true ≠ ∞ := fun ht ↦ by simp [ht, ENNReal.mul_top, h₀] at h
    have hf : E false ≠ ∞ := fun hf ↦ by simp [hf, ENNReal.mul_top, h₁] at h
    lift E true to ℝ≥0 using ht with x hx
    lift E false to ℝ≥0 using hf with y hy
    have h' : (μ₀ : ℝ) * x + (1 - μ₀) * y ≤ 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul h₀.le, ← ENNReal.ofReal_mul h₁'.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_one] at h
      exact h
    have hy0 : 0 ≤ (1 - (μ₀ : ℝ)) * y := by positivity
    refine ⟨μ₀ * x, ⟨by positivity, by linarith⟩, ?_⟩
    rintro (_ | _)
    · rw [← hy, bernoulliBet_false, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h₁').2 (by linarith))
    · rw [← hx, bernoulliBet_true, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h₀).2 (by linarith))
  · rintro ⟨ε, hε, hE⟩
    calc ENNReal.ofReal μ₀ * E true + ENNReal.ofReal (1 - μ₀) * E false
      _ ≤ ENNReal.ofReal μ₀ * ENNReal.ofReal (ε / μ₀)
          + ENNReal.ofReal (1 - μ₀) * ENNReal.ofReal ((1 - ε) / (1 - μ₀)) := by
        gcongr
        exacts [hE true, hE false]
      _ = 1 := by
        rw [← ENNReal.ofReal_mul h₀.le, ← ENNReal.ofReal_mul h₁'.le,
          mul_div_cancel₀ _ h₀.ne', mul_div_cancel₀ _ h₁'.ne',
          ← ENNReal.ofReal_add hε.1 (sub_nonneg.2 hε.2), add_sub_cancel, ENNReal.ofReal_one]

/-- `Z_ε` is an e-variable for `Ber(μ₀)` when `ε ∈ [0, 1]` [AC26, Example 1]. -/
lemma isEVar_bernoulliBet (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1) (hε : ε ∈ Icc (0 : ℝ) 1) :
    IsEVar (bernoulliBet μ₀ ε) {Ber(true, false, μ₀)} :=
  (isEVar_singleton_bernoulliMeasure_iff h₀ h₁).2 ⟨ε, hε, le_rfl⟩

/-- The largest e-power under `Ber(μ)` for the null `Ber(μ₀)` is `kl(μ, μ₀)` [AC26, Example 1]. -/
lemma maxEPower_singleton_bernoulliMeasure (μ₀ μ : I) :
    maxEPower Ber(true, false, μ) {Ber(true, false, μ₀)} = (klBer μ μ₀ : EReal) := by
  rw [maxEPower_singleton_eq_klDiv, klDiv_bernoulliMeasure (by simp)]

/-- The e-power of `Z_ε` under `Ber(μ)` is `kl(μ, μ₀) - kl(μ, ε)` [AC26, Example 1]. It is `-∞` when
`Z_ε` vanishes at a point that `Ber(μ)` charges. -/
lemma eintegral_log_bernoulliBet (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1)
    (hε : ε ∈ Icc (0 : ℝ) 1) (μ : I) :
    ∫ᵉ b, ENNReal.log (bernoulliBet μ₀ ε b) ∂Ber(true, false, μ) =
      (klBer μ μ₀ : EReal) - klBer μ ε := by
  have h₁' : 0 < 1 - (μ₀ : ℝ) := sub_pos.2 h₁
  have hμ₀ : klBer μ μ₀ ≠ ∞ := klBer_ne_top ⟨h₀, h₁⟩
  rw [eintegral_bernoulliMeasure, bernoulliBet_true, bernoulliBet_false,
    coe_klBer_eq_klBerReal μ.property μ₀.property hμ₀]
  by_cases h_top : klBer μ ε = ∞
  · rw [h_top, EReal.coe_ennreal_top, EReal.sub_top]
    rcases (klBer_eq_top_iff μ.property hε).1 h_top with ⟨rfl, hμ⟩ | ⟨rfl, hμ⟩
    · have hμ' : 0 < (μ : ℝ) := lt_of_le_of_ne μ.property.1 (Ne.symm hμ)
      simp [EReal.coe_mul_bot_of_pos, hμ', EReal.coe_ennreal_ofReal, max_eq_left hμ'.le]
    · have hμ' : 0 < 1 - (μ : ℝ) := sub_pos.2 (lt_of_le_of_ne μ.property.2 hμ)
      rw [sub_self, zero_div, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.coe_ennreal_ofReal,
        EReal.coe_ennreal_ofReal, max_eq_left hμ'.le, EReal.coe_mul_bot_of_pos hμ', EReal.add_bot]
  obtain ⟨hε0, hε1⟩ := (klBer_ne_top_iff μ.property hε).1 h_top
  rw [coe_klBer_eq_klBerReal μ.property hε h_top, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left μ.property.1, max_eq_left (sub_nonneg.2 μ.property.2),
    klBerReal_apply, klBerReal_apply]
  -- each of the two terms, where a factor `0` hides the value of the logarithm
  have key {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hab : b = 0 → a = 0) :
      (a : EReal) * ENNReal.log (ENNReal.ofReal (b / c)) =
        ((a * Real.log (a / c) - a * Real.log (a / b) : ℝ) : EReal) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    have hb' : 0 < b := lt_of_le_of_ne hb fun h ↦ ha.ne' (hab h.symm)
    rw [ENNReal.log_ofReal_of_pos (div_pos hb' hc), ← EReal.coe_mul,
      Real.log_div hb'.ne' hc.ne', Real.log_div ha.ne' hc.ne', Real.log_div ha.ne' hb'.ne']
    congr 1
    ring
  rw [key μ.property.1 hε.1 h₀ hε0,
    key (sub_nonneg.2 μ.property.2) (sub_nonneg.2 hε.2) h₁' fun h ↦ by
      rw [hε1 (by linarith), sub_self],
    ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  ring

/-- The e-power of `Z_ε` under `Ber(μ)`, relative to the largest one, is `-kl(μ, ε)`
[AC26, Example 1]. -/
lemma eintegral_log_bernoulliBet_sub_maxEPower (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1)
    (hε : ε ∈ Icc (0 : ℝ) 1) (μ : I) :
    ∫ᵉ b, ENNReal.log (bernoulliBet μ₀ ε b) ∂Ber(true, false, μ) -
      maxEPower Ber(true, false, μ) {Ber(true, false, μ₀)} = -(klBer μ ε : EReal) := by
  have hμ₀ : klBer μ μ₀ ≠ ∞ := klBer_ne_top ⟨h₀, h₁⟩
  rw [eintegral_log_bernoulliBet h₀ h₁ hε, maxEPower_singleton_bernoulliMeasure,
    coe_klBer_eq_klBerReal μ.property μ₀.property hμ₀]
  by_cases h_top : klBer μ ε = ∞
  · simp [h_top]
  rw [coe_klBer_eq_klBerReal μ.property hε h_top, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg]
  congr 1
  ring

/-! ### GROW and REGROW for a set of Bernoulli alternatives -/

/-- If the null mean `μ₀` is a limit of the means `T` of the alternatives, no e-variable has a
positive worst-case e-power [AC26, Example 1]. -/
lemma worstEPower_bernoulliMeasure_nonpos (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1) {T : Set I}
    (hT : μ₀ ∈ closure T) {E : Bool → ℝ≥0∞} (hE : IsEVar E {Ber(true, false, μ₀)}) :
    worstEPower {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} E ≤ 0 := by
  have hc : Continuous fun μ : I ↦ (klBer μ μ₀ : EReal) :=
    continuous_coe_ennreal_ereal.comp
      ((continuous_klBer_left ⟨h₀, h₁⟩).comp continuous_subtypeVal)
  have h : closure T ⊆
      {μ : I | worstEPower {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} E ≤ klBer μ μ₀} := by
    refine closure_minimal (fun μ hμ ↦ ?_) (isClosed_le continuous_const hc)
    calc worstEPower {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} E
      _ ≤ ∫ᵉ b, ENNReal.log (E b) ∂Ber(true, false, μ) := worstEPower_le ⟨μ, hμ, rfl⟩
      _ ≤ maxEPower Ber(true, false, μ) {Ber(true, false, μ₀)} := hE.eintegral_log_le_maxEPower _
      _ = klBer μ μ₀ := maxEPower_singleton_bernoulliMeasure μ₀ μ
  simpa using h hT

/-- The worst-case e-power of the constant `1` is `0`. -/
lemma worstEPower_one_bernoulliMeasure {T : Set I} (hT : T.Nonempty) :
    worstEPower {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} (fun _ ↦ 1) = 0 := by
  obtain ⟨μ, hμ⟩ := hT
  simp only [worstEPower_def, ENNReal.log_one, eintegral_zero]
  exact biInf_const ⟨_, μ, hμ, rfl⟩

/-- If the null mean `μ₀` is a limit of the means `T` of the alternatives, the constant `1` is a
GROW e-variable [AC26, Example 1]. -/
lemma isGROW_one_bernoulliMeasure (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1) {T : Set I}
    (hT : μ₀ ∈ closure T) :
    IsGROW {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} (fun _ ↦ 1) := by
  refine ⟨⟨measurable_const, ?_⟩, fun E hE ↦ ?_⟩
  · rintro _ rfl
    simp
  · rw [worstEPower_one_bernoulliMeasure (closure_nonempty_iff.1 ⟨μ₀, hT⟩)]
    exact worstEPower_bernoulliMeasure_nonpos h₀ h₁ hT hE

/-- The balanced parameter beats every other one [AC26, Example 1]: let the means `T` of the
alternatives lie in `[a, 1]`, with `1 ∈ T` and `a` in the closure of `T`. If
`kl(a, ε') = kl(1, ε')` for `ε' ∈ (a, 1)`, then the worst-case relative e-power of `Z_ε` is smaller
than that of `Z_ε'` for all `ε ≠ ε'` in `[0, 1]`. -/
lemma worstRelEPower_bernoulliBet_lt (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1) {T : Set I} {a : I}
    (hTa : ∀ μ ∈ T, a ≤ μ) (haT : a ∈ closure T) (h1T : 1 ∈ T) {ε' : ℝ}
    (hε' : ε' ∈ Ioo (a : ℝ) 1) (h_eq : klBer a ε' = klBer 1 ε')
    (hε : ε ∈ Icc (0 : ℝ) 1) (hne : ε ≠ ε') :
    worstRelEPower {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)}
        (bernoulliBet μ₀ ε) <
      worstRelEPower {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)}
        (bernoulliBet μ₀ ε') := by
  have hε'0 : ε' ∈ Ioo (0 : ℝ) 1 := ⟨a.property.1.trans_lt hε'.1, hε'.2⟩
  have hε'I : ε' ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hε'0
  -- for `ε'`, the worst relative e-power is at least `-kl(1, ε')`, by convexity of `kl(·, ε')`
  have h_lower : -(klBer 1 ε' : EReal) ≤ worstRelEPower {Ber(true, false, μ₀)}
      {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} (bernoulliBet μ₀ ε') := by
    refine le_iInf₂ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rw [eintegral_log_bernoulliBet_sub_maxEPower h₀ h₁ hε'I, EReal.neg_le_neg_iff,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h_max := (strictConvexOn_klBerReal_left hε'0).convexOn.le_max_of_mem_Icc a.property h1
      (show (μ : ℝ) ∈ Icc (a : ℝ) 1 from ⟨hTa μ hμ, μ.property.2⟩)
    have h_eq' : klBerReal a ε' = klBerReal 1 ε' := by
      rw [← toReal_klBer a.property hε'I (klBer_ne_top hε'0), h_eq,
        toReal_klBer h1 hε'I (klBer_ne_top hε'0)]
    rw [klBer_eq_ofReal_klBerReal μ.property hε'I (klBer_ne_top hε'0),
      klBer_eq_ofReal_klBerReal h1 hε'I (klBer_ne_top hε'0)]
    exact ENNReal.ofReal_le_ofReal (by simpa [h_eq'] using h_max)
  -- for `ε ≠ ε'`, some alternative has a larger divergence
  obtain ⟨μ, hμ, h_lt⟩ : ∃ μ ∈ T, klBer 1 ε' < klBer μ ε := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨1, h1T, strictAntiOn_klBer ⟨zero_le_one, le_rfl⟩ hε hε'I h⟩
    rcases hε.2.eq_or_lt with rfl | hε1
    · obtain ⟨μ, hμ1, hμ⟩ := mem_closure_iff.1 haT (Iio 1) isOpen_Iio
        (Subtype.coe_lt_coe.1 (hε'.1.trans hε'.2))
      refine ⟨μ, hμ, ?_⟩
      rw [(klBer_eq_top_iff μ.property hε).2 (.inr ⟨rfl, (Subtype.coe_lt_coe.2 hμ1).ne⟩)]
      exact (klBer_ne_top hε'0).lt_top
    · have hc : Continuous fun μ : I ↦ klBer μ ε :=
        (continuous_klBer_left ⟨hε'0.1.trans h, hε1⟩).comp continuous_subtypeVal
      obtain ⟨μ, hμ1, hμ⟩ := mem_closure_iff.1 haT {μ : I | klBer 1 ε' < klBer μ ε}
        (isOpen_lt continuous_const hc) (by
          rw [mem_ofPred_eq, ← h_eq]
          exact strictMonoOn_klBer a.property ⟨hε'.1.le, hε'.2.le⟩ ⟨(hε'.1.trans h).le, hε.2⟩ h)
      exact ⟨μ, hμ, hμ1⟩
  calc worstRelEPower {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)}
        (bernoulliBet μ₀ ε)
    _ ≤ -(klBer μ ε : EReal) := by
      rw [← eintegral_log_bernoulliBet_sub_maxEPower h₀ h₁ hε]
      exact worstRelEPower_le ⟨μ, hμ, rfl⟩
    _ < -(klBer 1 ε' : EReal) := by
      rwa [EReal.neg_lt_neg_iff, EReal.coe_ennreal_lt_coe_ennreal_iff]
    _ ≤ _ := h_lower

/-- Under the conditions of `worstRelEPower_bernoulliBet_lt`, `Z_ε'` is a REGROW e-variable, and no
other `Z_ε` is [AC26, Example 1]. -/
lemma isREGROW_bernoulliBet (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1) {T : Set I} {a : I}
    (hTa : ∀ μ ∈ T, a ≤ μ) (haT : a ∈ closure T) (h1T : 1 ∈ T) {ε' : ℝ}
    (hε' : ε' ∈ Ioo (a : ℝ) 1) (h_eq : klBer a ε' = klBer 1 ε') :
    IsREGROW {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} (bernoulliBet μ₀ ε') ∧
    ∀ ε ∈ Icc (0 : ℝ) 1, IsREGROW {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)}
      (bernoulliBet μ₀ ε) → ε = ε' := by
  have hε'E := isEVar_bernoulliBet h₀ h₁ (ε := ε') ⟨a.property.1.trans hε'.1.le, hε'.2.le⟩
  refine ⟨⟨hε'E, fun E hE ↦ ?_⟩, fun ε hε h ↦ ?_⟩
  · obtain ⟨ε, hε, hEε⟩ := (isEVar_singleton_bernoulliMeasure_iff h₀ h₁).1 hE
    calc worstRelEPower {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)} E
      _ ≤ worstRelEPower {Ber(true, false, μ₀)} {Q | ∃ μ ∈ T, Q = Ber(true, false, μ)}
          (bernoulliBet μ₀ ε) :=
        iInf₂_mono fun Q _ ↦ EReal.sub_le_sub
          (eintegral_mono fun b ↦ ENNReal.log_monotone (hEε b)) le_rfl
      _ ≤ _ := by
        rcases eq_or_ne ε ε' with rfl | hne
        · exact le_rfl
        · exact (worstRelEPower_bernoulliBet_lt h₀ h₁ hTa haT h1T hε' h_eq hε hne).le
  · by_contra hne
    exact (h.2 _ hε'E).not_gt
      (worstRelEPower_bernoulliBet_lt h₀ h₁ hTa haT h1T hε' h_eq hε hne)

/-! ### The balanced parameters -/

/-- The one-sided REGROW parameter lies in `(m, 1)` [AC26, Example 1]. -/
lemma oneSidedBernoulliParam_mem_Ioo {m : ℝ} (h₀ : 0 < m) (h₁ : m < 1) :
    (1 + (1 - m) * m ^ (m / (1 - m)))⁻¹ ∈ Ioo m 1 := by
  have h₁' : 0 < 1 - m := sub_pos.2 h₁
  have hr0 : 0 < m ^ (m / (1 - m)) := Real.rpow_pos_of_pos h₀ _
  have hr1 : m ^ (m / (1 - m)) < 1 := Real.rpow_lt_one h₀.le h₁ (div_pos h₀ h₁')
  have hpos : 0 < (1 - m) * m ^ (m / (1 - m)) := mul_pos h₁' hr0
  refine ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩
  rw [lt_inv_comm₀ h₀ (by linarith), ← one_div, lt_div_iff₀ h₀]
  nlinarith [mul_lt_mul_of_pos_left hr1 h₁', mul_pos h₀ h₁']

/-- The one-sided REGROW parameter balances the divergences from `Ber(m)` and from `Ber(1)`
[AC26, Example 1]. -/
lemma klBer_oneSidedBernoulliParam {m : ℝ} (h₀ : 0 < m) (h₁ : m < 1) :
    klBer m (1 + (1 - m) * m ^ (m / (1 - m)))⁻¹ =
      klBer 1 (1 + (1 - m) * m ^ (m / (1 - m)))⁻¹ := by
  have h_mem := oneSidedBernoulliParam_mem_Ioo h₀ h₁
  have h₁' : 0 < 1 - m := sub_pos.2 h₁
  have hr0 : 0 < m ^ (m / (1 - m)) := Real.rpow_pos_of_pos h₀ _
  have hlog : Real.log (m ^ (m / (1 - m))) = m / (1 - m) * Real.log m := Real.log_rpow h₀ _
  set r := m ^ (m / (1 - m))
  have hd : 0 < 1 + (1 - m) * r := by positivity
  have h1ε : 1 - (1 + (1 - m) * r)⁻¹ = (1 - m) * (r * (1 + (1 - m) * r)⁻¹) := by
    field_simp
    ring
  set ε := (1 + (1 - m) * r)⁻¹
  have hε0 : 0 < ε := inv_pos.2 hd
  have hεI : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, h_mem.2⟩
  rw [klBer_eq_ofReal_klBerReal ⟨h₀.le, h₁.le⟩ (Ioo_subset_Icc_self hεI) (klBer_ne_top hεI),
    klBer_eq_ofReal_klBerReal ⟨zero_le_one, le_rfl⟩ (Ioo_subset_Icc_self hεI) (klBer_ne_top hεI),
    klBerReal_one_left, klBerReal_apply, h1ε, div_mul_cancel_left₀ h₁'.ne', Real.log_inv,
    Real.log_mul hr0.ne' hε0.ne', hlog, Real.log_div h₀.ne' hε0.ne']
  congr 1
  field_simp
  ring

/-- `1 / 2` balances the divergences from `Ber(0)` and from `Ber(1)` [AC26, Example 1]. -/
lemma klBer_zero_one_half : klBer 0 (1 / 2) = klBer 1 (1 / 2) := by
  rw [← klBer_one_sub_one_sub]
  norm_num

end Lemmas

open unitInterval in
/-- **Testing a Bernoulli** [AC26, Example 1]. -/
theorem example_1 {μ₀ : I} (h₀ : 0 < (μ₀ : ℝ)) (h₁ : (μ₀ : ℝ) < 1) :
    (∀ E : Bool → ℝ≥0∞,
      IsEVar E {Ber(true, false, μ₀)} ↔ ∃ ε ∈ Icc (0 : ℝ) 1, E ≤ bernoulliBet μ₀ ε) ∧
    (∀ μ : I, maxEPower Ber(true, false, μ) {Ber(true, false, μ₀)} =
        ∫ᵉ b, ENNReal.log (bernoulliBet μ₀ μ b) ∂Ber(true, false, μ) ∧
      maxEPower Ber(true, false, μ) {Ber(true, false, μ₀)} = (LMLExplore.klBer μ μ₀ : EReal)) ∧
    IsGROW {Ber(true, false, μ₀)} {Q | ∃ μ : I, μ₀ < μ ∧ Q = Ber(true, false, μ)} (fun _ ↦ 1) ∧
    worstEPower {Q | ∃ μ : I, μ₀ < μ ∧ Q = Ber(true, false, μ)} (fun _ ↦ 1) = 0 ∧
    IsGROW {Ber(true, false, μ₀)} {Q | ∃ μ : I, μ ≠ μ₀ ∧ Q = Ber(true, false, μ)} (fun _ ↦ 1) ∧
    worstEPower {Q | ∃ μ : I, μ ≠ μ₀ ∧ Q = Ber(true, false, μ)} (fun _ ↦ 1) = 0 ∧
    (μ₀ : ℝ) < (1 + (1 - μ₀) * (μ₀ : ℝ) ^ ((μ₀ : ℝ) / (1 - μ₀)))⁻¹ ∧
    IsREGROW {Ber(true, false, μ₀)} {Q | ∃ μ : I, μ₀ < μ ∧ Q = Ber(true, false, μ)}
      (bernoulliBet μ₀ (1 + (1 - μ₀) * (μ₀ : ℝ) ^ ((μ₀ : ℝ) / (1 - μ₀)))⁻¹) ∧
    (∀ ε ∈ Icc (0 : ℝ) 1, IsREGROW {Ber(true, false, μ₀)}
      {Q | ∃ μ : I, μ₀ < μ ∧ Q = Ber(true, false, μ)} (bernoulliBet μ₀ ε) →
        ε = (1 + (1 - μ₀) * (μ₀ : ℝ) ^ ((μ₀ : ℝ) / (1 - μ₀)))⁻¹) ∧
    IsREGROW {Ber(true, false, μ₀)} {Q | ∃ μ : I, μ ≠ μ₀ ∧ Q = Ber(true, false, μ)}
      (bernoulliBet μ₀ (1 / 2)) ∧
    ∀ ε ∈ Icc (0 : ℝ) 1, IsREGROW {Ber(true, false, μ₀)}
      {Q | ∃ μ : I, μ ≠ μ₀ ∧ Q = Ber(true, false, μ)} (bernoulliBet μ₀ ε) → ε = 1 / 2 := by
  have h₁' : μ₀ < 1 := Subtype.coe_lt_coe.1 h₁
  have h₀' : 0 < μ₀ := Subtype.coe_lt_coe.1 h₀
  -- the null mean is a limit of the means of both alternatives
  have hcl₁ : μ₀ ∈ closure (Ioi μ₀) := by
    rw [closure_Ioi' (⟨1, h₁'⟩ : (Ioi μ₀).Nonempty)]
    exact self_mem_Ici
  have hcl₂ : μ₀ ∈ closure {μ₀}ᶜ := closure_mono (fun μ hμ ↦ (mem_Ioi.1 hμ).ne') hcl₁
  have h_one := isREGROW_bernoulliBet h₀ h₁ (T := Ioi μ₀) (fun μ hμ ↦ (mem_Ioi.1 hμ).le) hcl₁ h₁'
    (oneSidedBernoulliParam_mem_Ioo h₀ h₁) (klBer_oneSidedBernoulliParam h₀ h₁)
  have h_two := isREGROW_bernoulliBet h₀ h₁ (T := {μ₀}ᶜ) (a := 0) (fun μ _ ↦ μ.property.1)
    (subset_closure h₀'.ne) h₁'.ne' (ε' := 1 / 2) (by norm_num) (by simpa using klBer_zero_one_half)
  refine ⟨fun E ↦ isEVar_singleton_bernoulliMeasure_iff h₀ h₁, fun μ ↦ ?_,
    isGROW_one_bernoulliMeasure h₀ h₁ hcl₁,
    worstEPower_one_bernoulliMeasure (T := Ioi μ₀) ⟨1, h₁'⟩,
    isGROW_one_bernoulliMeasure h₀ h₁ hcl₂,
    worstEPower_one_bernoulliMeasure (T := {μ₀}ᶜ) ⟨1, h₁'.ne'⟩,
    (oneSidedBernoulliParam_mem_Ioo h₀ h₁).1, h_one.1, h_one.2, h_two.1, h_two.2⟩
  refine ⟨?_, maxEPower_singleton_bernoulliMeasure μ₀ μ⟩
  rw [maxEPower_singleton_bernoulliMeasure, eintegral_log_bernoulliBet h₀ h₁ μ.property,
    LMLExplore.klBer_self, EReal.coe_ennreal_zero, sub_zero]

end Arnold2026Optimal
