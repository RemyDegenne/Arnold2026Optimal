/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire.Grow
public import LMLExplore.Order.Filter.CompleteClass
import Arnold2026Optimal.ForLMLExplore.MeasureTheory.Integral.EReal
import Mathlib.Data.EReal.BigOperators

/-!
# GROW and REGROW e-variables for a set of alternatives

For a null `S` and a set `𝒬` of alternatives, the worst-case e-power of a statistic `E` is
`⨅ Q ∈ 𝒬, ∫ᵉ x, log (E x) ∂Q`, and its worst-case relative e-power is
`⨅ Q ∈ 𝒬, (∫ᵉ x, log (E x) ∂Q - maxEPower Q S)`: the e-power under `Q` minus the largest e-power of
an e-variable for `S` under `Q`. An e-variable for `S` is **GROW** (growth-rate optimal in the
worst case) when it maximizes the first among the e-variables for `S`, and **REGROW** (relatively
GROW) when it maximizes the second [GdHK24, §4], [AC26, (1), (2)].

## Main definitions

* `ProbabilityTheory.worstEPower 𝒬 E`: the worst-case e-power of `E` over `𝒬`.
* `ProbabilityTheory.worstRelEPower S 𝒬 E`: the worst-case e-power of `E` relative to the largest
  e-power of `S`, over `𝒬`.
* `ProbabilityTheory.IsGROW S 𝒬 E`, `ProbabilityTheory.IsREGROW S 𝒬 E`: `E` is a GROW, a REGROW
  e-variable for the null `S` against the alternatives `𝒬`.

## Main statements

* `ProbabilityTheory.worstEPower_mono`, `ProbabilityTheory.worstRelEPower_mono`,
  `ProbabilityTheory.worstEPower_anti`, `ProbabilityTheory.worstRelEPower_anti`: both criteria are
  monotone in the statistic and antitone in the set of alternatives.
* `ProbabilityTheory.IsEVar.worstEPower_le_iInf_maxEPower`,
  `ProbabilityTheory.IsEVar.worstRelEPower_nonpos`: upper bounds for the e-variables.
* `ProbabilityTheory.worstEPower_image_kernel`, `ProbabilityTheory.worstRelEPower_image_kernel`: for
  the alternatives `κ θ`, `θ ∈ T`, of a Markov kernel, both criteria are LMLExplore's
  `ProbabilityTheory.worstCaseGrowth` over the Dirac priors at the points of `T`.
* `ProbabilityTheory.maxEPower_eq_iSup_of_isCompleteClass`,
  `ProbabilityTheory.isGROW_iff_of_isCompleteClass`,
  `ProbabilityTheory.isREGROW_iff_of_isCompleteClass`: the largest e-power, GROW and REGROW reduce
  to a complete class of e-variables.
* `ProbabilityTheory.coe_le_worstRelEPower_iff_of_isCompleteClass`: the real lower bounds on the
  worst-case relative e-power, without the largest e-power.
* `ProbabilityTheory.IsEVar.isGROW_of_eintegral_log_eq_maxEPower`,
  `ProbabilityTheory.IsEVar.isREGROW_of_eintegral_log_sum_smul_eq_maxEPower`: criteria for an
  e-variable to be GROW, respectively REGROW, with no condition on the relative entropies.
* `ProbabilityTheory.isGROW_mapNull_iff`, `ProbabilityTheory.isREGROW_mapNull_iff`: transport by a
  measurable equivalence.

## Implementation notes

`ProbabilityTheory.worstCaseGrowth` of `LMLExplore.EValues.Numeraire.Grow` takes the worst case over
the Bayes marginals of a set of priors, with a real offset. The worst case here is over a set of
alternatives, with the offset `maxEPower Q S` in `EReal`, as in [AC26].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S 𝒬 𝒬' : Set (Measure 𝓧)}
  {E E' : 𝓧 → ℝ≥0∞}

/-- The **worst-case e-power** of `E` over the alternatives `𝒬`: the infimum over `Q ∈ 𝒬` of
`∫ᵉ x, log (E x) ∂Q` [AC26, (1)]. -/
noncomputable def worstEPower (𝒬 : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) : EReal :=
  ⨅ Q ∈ 𝒬, ∫ᵉ x, ENNReal.log (E x) ∂Q

/-- The **worst-case relative e-power** of `E` over the alternatives `𝒬`, for the null `S`: the
infimum over `Q ∈ 𝒬` of `∫ᵉ x, log (E x) ∂Q - maxEPower Q S` [AC26, (2)]. -/
noncomputable def worstRelEPower (S 𝒬 : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) : EReal :=
  ⨅ Q ∈ 𝒬, (∫ᵉ x, ENNReal.log (E x) ∂Q - maxEPower Q S)

/-- `E` is a **GROW e-variable** for the null `S` against the alternatives `𝒬`: an e-variable for
`S` whose worst-case e-power over `𝒬` is the largest among the e-variables for `S` [AC26, (1)]. -/
def IsGROW (S 𝒬 : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) : Prop :=
  IsEVar E S ∧ ∀ E', IsEVar E' S → worstEPower 𝒬 E' ≤ worstEPower 𝒬 E

/-- `E` is a **REGROW e-variable** for the null `S` against the alternatives `𝒬`: an e-variable for
`S` whose worst-case relative e-power over `𝒬` is the largest among the e-variables for `S`
[AC26, (2)]. -/
def IsREGROW (S 𝒬 : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) : Prop :=
  IsEVar E S ∧ ∀ E', IsEVar E' S → worstRelEPower S 𝒬 E' ≤ worstRelEPower S 𝒬 E

lemma worstEPower_def (𝒬 : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) :
    worstEPower 𝒬 E = ⨅ Q ∈ 𝒬, ∫ᵉ x, ENNReal.log (E x) ∂Q :=
  (rfl)

lemma worstRelEPower_def (S 𝒬 : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) :
    worstRelEPower S 𝒬 E = ⨅ Q ∈ 𝒬, (∫ᵉ x, ENNReal.log (E x) ∂Q - maxEPower Q S) :=
  (rfl)

lemma isGROW_iff : IsGROW S 𝒬 E ↔
    IsEVar E S ∧ ∀ E', IsEVar E' S → worstEPower 𝒬 E' ≤ worstEPower 𝒬 E :=
  Iff.rfl

lemma isREGROW_iff : IsREGROW S 𝒬 E ↔
    IsEVar E S ∧ ∀ E', IsEVar E' S → worstRelEPower S 𝒬 E' ≤ worstRelEPower S 𝒬 E :=
  Iff.rfl

/-- The worst-case e-power is at most the e-power under each alternative. -/
lemma worstEPower_le {Q : Measure 𝓧} (hQ : Q ∈ 𝒬) :
    worstEPower 𝒬 E ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q :=
  iInf₂_le Q hQ

/-- The worst-case relative e-power is at most the relative e-power under each alternative. -/
lemma worstRelEPower_le {Q : Measure 𝓧} (hQ : Q ∈ 𝒬) :
    worstRelEPower S 𝒬 E ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q - maxEPower Q S :=
  iInf₂_le Q hQ

/-- A lower bound on the worst-case e-power is a lower bound on the e-power under every
alternative. -/
lemma le_worstEPower_iff {c : EReal} :
    c ≤ worstEPower 𝒬 E ↔ ∀ Q ∈ 𝒬, c ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q :=
  le_iInf₂_iff

/-- A lower bound on the worst-case relative e-power is a lower bound on the relative e-power under
every alternative. -/
lemma le_worstRelEPower_iff {c : EReal} :
    c ≤ worstRelEPower S 𝒬 E ↔ ∀ Q ∈ 𝒬, c ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q - maxEPower Q S :=
  le_iInf₂_iff

@[simp]
lemma worstEPower_empty (E : 𝓧 → ℝ≥0∞) : worstEPower (∅ : Set (Measure 𝓧)) E = ⊤ := by
  simp [worstEPower_def]

@[simp]
lemma worstRelEPower_empty (S : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) : worstRelEPower S ∅ E = ⊤ := by
  simp [worstRelEPower_def]

@[simp]
lemma worstEPower_singleton (Q : Measure 𝓧) (E : 𝓧 → ℝ≥0∞) :
    worstEPower {Q} E = ∫ᵉ x, ENNReal.log (E x) ∂Q := by
  simp [worstEPower_def]

@[simp]
lemma worstRelEPower_singleton (S : Set (Measure 𝓧)) (Q : Measure 𝓧) (E : 𝓧 → ℝ≥0∞) :
    worstRelEPower S {Q} E = ∫ᵉ x, ENNReal.log (E x) ∂Q - maxEPower Q S := by
  simp [worstRelEPower_def]

/-! ### Monotonicity -/

/-- If almost everywhere statements under the alternatives hold along a filter `l`, a bound between
two statistics along `l` is a bound between their e-powers under every alternative. -/
private lemma eintegral_log_mono_of_eventuallyLE {Q : Measure 𝓧} {l : Filter 𝓧} (hl : ae Q ≤ l)
    (h : E ≤ᶠ[l] E') : ∫ᵉ x, ENNReal.log (E x) ∂Q ≤ ∫ᵉ x, ENNReal.log (E' x) ∂Q :=
  eintegral_mono_ae <| (h.filter_mono hl).mono fun _ hx ↦ ENNReal.log_le_log hx

/-- The worst-case e-power is monotone in the statistic, for the order along a filter coarser than
almost everywhere under every alternative. -/
lemma worstEPower_mono_of_eventuallyLE {l : Filter 𝓧} (hl : ∀ Q ∈ 𝒬, ae Q ≤ l)
    (h : E ≤ᶠ[l] E') : worstEPower 𝒬 E ≤ worstEPower 𝒬 E' :=
  iInf₂_mono fun Q hQ ↦ eintegral_log_mono_of_eventuallyLE (hl Q hQ) h

/-- The worst-case relative e-power is monotone in the statistic, for the order along a filter
coarser than almost everywhere under every alternative. -/
lemma worstRelEPower_mono_of_eventuallyLE {l : Filter 𝓧} (hl : ∀ Q ∈ 𝒬, ae Q ≤ l)
    (h : E ≤ᶠ[l] E') : worstRelEPower S 𝒬 E ≤ worstRelEPower S 𝒬 E' :=
  iInf₂_mono fun Q hQ ↦
    EReal.sub_le_sub (eintegral_log_mono_of_eventuallyLE (hl Q hQ) h) le_rfl

/-- The worst-case e-power is monotone in the statistic. -/
@[gcongr]
lemma worstEPower_mono (h : E ≤ E') : worstEPower 𝒬 E ≤ worstEPower 𝒬 E' :=
  worstEPower_mono_of_eventuallyLE (l := ⊤) (fun _ _ ↦ le_top) (Filter.eventually_top.2 h)

/-- The worst-case relative e-power is monotone in the statistic. -/
@[gcongr]
lemma worstRelEPower_mono (h : E ≤ E') : worstRelEPower S 𝒬 E ≤ worstRelEPower S 𝒬 E' :=
  worstRelEPower_mono_of_eventuallyLE (l := ⊤) (fun _ _ ↦ le_top) (Filter.eventually_top.2 h)

/-- The worst-case e-power is antitone in the set of alternatives. -/
@[gcongr]
lemma worstEPower_anti (h : 𝒬 ⊆ 𝒬') : worstEPower 𝒬' E ≤ worstEPower 𝒬 E :=
  biInf_mono h

/-- The worst-case relative e-power is antitone in the set of alternatives. -/
@[gcongr]
lemma worstRelEPower_anti (h : 𝒬 ⊆ 𝒬') : worstRelEPower S 𝒬' E ≤ worstRelEPower S 𝒬 E :=
  biInf_mono h

/-! ### Upper bounds for the e-variables -/

/-- The worst-case e-power of an e-variable is at most the largest e-power under each
alternative. -/
lemma IsEVar.worstEPower_le_maxEPower (hE : IsEVar E S) {Q : Measure 𝓧} (hQ : Q ∈ 𝒬) :
    worstEPower 𝒬 E ≤ maxEPower Q S :=
  (worstEPower_le hQ).trans (hE.eintegral_log_le_maxEPower Q)

/-- The worst-case e-power of an e-variable is at most the infimum over the alternatives of the
largest e-power. -/
lemma IsEVar.worstEPower_le_iInf_maxEPower (hE : IsEVar E S) :
    worstEPower 𝒬 E ≤ ⨅ Q ∈ 𝒬, maxEPower Q S :=
  le_iInf₂ fun _ hQ ↦ hE.worstEPower_le_maxEPower hQ

/-- The worst-case relative e-power of an e-variable over a nonempty set of alternatives is
nonpositive. -/
lemma IsEVar.worstRelEPower_nonpos (hE : IsEVar E S) (h𝒬 : 𝒬.Nonempty) :
    worstRelEPower S 𝒬 E ≤ 0 := by
  obtain ⟨Q, hQ⟩ := h𝒬
  exact (worstRelEPower_le hQ).trans (EReal.sub_nonpos.2 (hE.eintegral_log_le_maxEPower Q))

/-! ### Relation to priors -/

/-- The worst-case e-power over the alternatives `κ θ`, `θ ∈ T`, of a Markov kernel `κ` is the
worst-case growth over the Dirac priors at the points of `T`, with offset `0`. -/
lemma worstEPower_image_kernel {Θ : Type*} {mΘ : MeasurableSpace Θ} (κ : Kernel Θ 𝓧) (T : Set Θ)
    (E : 𝓧 → ℝ≥0∞) :
    worstEPower (κ '' T) E = worstCaseGrowth κ (Measure.dirac '' T) 0 E := by
  simp only [worstEPower_def, worstCaseGrowth_zero, iInf_image, Measure.dirac_bind κ.measurable]

/-- The worst-case relative e-power over the alternatives `κ θ`, `θ ∈ T`, of a Markov kernel `κ` is
the worst-case growth over the Dirac priors at the points of `T`, with offset the largest e-power
at `κ θ`, when this largest e-power is finite and measurable in `θ`. -/
lemma worstRelEPower_image_kernel {Θ : Type*} {mΘ : MeasurableSpace Θ} (κ : Kernel Θ 𝓧)
    {T : Set Θ} (E : 𝓧 → ℝ≥0∞) {f : Θ → ℝ} (hf : Measurable f)
    (hfT : ∀ θ ∈ T, maxEPower (κ θ) S = f θ) :
    worstRelEPower S (κ '' T) E = worstCaseGrowth κ (Measure.dirac '' T) f E := by
  simp only [worstRelEPower_def, worstCaseGrowth_def, iInf_image, Measure.dirac_bind κ.measurable,
    integral_dirac' f _ hf.stronglyMeasurable]
  exact iInf_congr fun θ ↦ iInf_congr fun hθ ↦ by rw [hfT θ hθ]

/-! ### Reduction to a complete class -/

section CompleteClass

variable {l : Filter 𝓧} {𝓒 : Set (𝓧 → ℝ≥0∞)}

/-- **The largest e-power is the supremum over a complete class** of e-variables, for the order
along a filter coarser than almost everywhere under the alternative. -/
lemma maxEPower_eq_iSup_of_isCompleteClass (h𝓒 : l.IsCompleteClass {E | IsEVar E S} 𝓒)
    {Q : Measure 𝓧} (hl : ae Q ≤ l) :
    maxEPower Q S = ⨆ E ∈ 𝓒, ∫ᵉ x, ENNReal.log (E x) ∂Q := by
  refine le_antisymm (maxEPower_le_iff.2 fun E hE ↦ ?_)
    (iSup₂_le fun E hE ↦ (h𝓒.subset hE).eintegral_log_le_maxEPower Q)
  obtain ⟨E', hE', hle⟩ := h𝓒.exists_eventuallyLE E hE
  exact (eintegral_log_mono_of_eventuallyLE hl hle).trans
    (le_iSup₂ (f := fun E (_ : E ∈ 𝓒) ↦ ∫ᵉ x, ENNReal.log (E x) ∂Q) E' hE')

/-- **GROW reduces to a complete class**: an e-variable is GROW exactly when its worst-case e-power
is the largest among the members of a complete class of e-variables. -/
lemma isGROW_iff_of_isCompleteClass (h𝓒 : l.IsCompleteClass {E | IsEVar E S} 𝓒)
    (hl : ∀ Q ∈ 𝒬, ae Q ≤ l) :
    IsGROW S 𝒬 E ↔ IsEVar E S ∧ ∀ E' ∈ 𝓒, worstEPower 𝒬 E' ≤ worstEPower 𝒬 E := by
  refine and_congr_right fun _ ↦ ⟨fun h E' hE' ↦ h E' (h𝓒.subset hE'), fun h E' hE' ↦ ?_⟩
  obtain ⟨E'', hE'', hle⟩ := h𝓒.exists_eventuallyLE E' hE'
  exact (worstEPower_mono_of_eventuallyLE hl hle).trans (h E'' hE'')

/-- **REGROW reduces to a complete class**: an e-variable is REGROW exactly when its worst-case
relative e-power is the largest among the members of a complete class of e-variables. -/
lemma isREGROW_iff_of_isCompleteClass (h𝓒 : l.IsCompleteClass {E | IsEVar E S} 𝓒)
    (hl : ∀ Q ∈ 𝒬, ae Q ≤ l) :
    IsREGROW S 𝒬 E ↔
      IsEVar E S ∧ ∀ E' ∈ 𝓒, worstRelEPower S 𝒬 E' ≤ worstRelEPower S 𝒬 E := by
  refine and_congr_right fun _ ↦ ⟨fun h E' hE' ↦ h E' (h𝓒.subset hE'), fun h E' hE' ↦ ?_⟩
  obtain ⟨E'', hE'', hle⟩ := h𝓒.exists_eventuallyLE E' hE'
  exact (worstRelEPower_mono_of_eventuallyLE hl hle).trans (h E'' hE'')

/-- **Real lower bounds on the worst-case relative e-power**: for a null of measures of mass at most
one and a statistic `E` with no infinite e-power, `c ≤ worstRelEPower S 𝒬 E` exactly when the
e-power of `E` exceeds by `c` that of every member of a complete class of e-variables, under every
alternative. -/
lemma coe_le_worstRelEPower_iff_of_isCompleteClass (hS : ∀ P ∈ S, P Set.univ ≤ 1)
    (h𝓒 : l.IsCompleteClass {E | IsEVar E S} 𝓒) (hl : ∀ Q ∈ 𝒬, ae Q ≤ l)
    (hE : ∀ Q ∈ 𝒬, ∫ᵉ x, ENNReal.log (E x) ∂Q ≠ ⊤) {c : ℝ} :
    c ≤ worstRelEPower S 𝒬 E ↔ ∀ Q ∈ 𝒬, ∀ E' ∈ 𝓒,
      c + ∫ᵉ x, ENNReal.log (E' x) ∂Q ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q := by
  rw [le_worstRelEPower_iff]
  refine forall₂_congr fun Q hQ ↦ ?_
  have hbot : maxEPower Q S ≠ ⊥ := EReal.ne_bot_of_nonneg (maxEPower_nonneg Q hS)
  rw [EReal.le_sub_iff_add_le (.inl hbot) (.inr (hE Q hQ)), add_comm,
    ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
    maxEPower_eq_iSup_of_isCompleteClass h𝓒 (hl Q hQ), iSup₂_le_iff]
  refine forall₂_congr fun E' _ ↦ ?_
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)), add_comm]

end CompleteClass

/-! ### Optimality criteria -/

/-- **A criterion for GROW.** If an e-variable `E` attains the largest e-power under an alternative
`Q` that minimizes the e-power of `E`, then `E` is GROW. No relative entropy has to be finite. -/
lemma IsEVar.isGROW_of_eintegral_log_eq_maxEPower (hE : IsEVar E S) {Q : Measure 𝓧} (hQ : Q ∈ 𝒬)
    (hEQ : ∫ᵉ x, ENNReal.log (E x) ∂Q = maxEPower Q S)
    (hmin : ∀ Q' ∈ 𝒬, ∫ᵉ x, ENNReal.log (E x) ∂Q ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q') :
    IsGROW S 𝒬 E :=
  ⟨hE, fun _ hE' ↦ (hE'.worstEPower_le_maxEPower hQ).trans
    (hEQ.symm.trans_le (le_worstEPower_iff.2 hmin))⟩

/-- If an e-variable `E` attains the largest e-power under an alternative `Q` that minimizes the
e-power of `E`, then its worst-case e-power is `maxEPower Q S`. -/
lemma worstEPower_eq_maxEPower {Q : Measure 𝓧} (hQ : Q ∈ 𝒬)
    (hEQ : ∫ᵉ x, ENNReal.log (E x) ∂Q = maxEPower Q S)
    (hmin : ∀ Q' ∈ 𝒬, ∫ᵉ x, ENNReal.log (E x) ∂Q ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q') :
    worstEPower 𝒬 E = maxEPower Q S :=
  ((worstEPower_le hQ).trans_eq hEQ).antisymm (hEQ.symm.trans_le (le_worstEPower_iff.2 hmin))

/-- **A criterion for REGROW.** Let `Q i`, for `i` in a finite set `s`, be alternatives with a
finite largest e-power, and `w i ≥ 0` weights with sum `1`. If an e-variable `E` attains the largest
e-power under the mixture `∑ i ∈ s, w i • Q i`, and its relative e-power under each `Q i` with
`w i ≠ 0` is at most its worst-case relative e-power, then `E` is REGROW. No relative entropy has to
be finite. -/
lemma IsEVar.isREGROW_of_eintegral_log_sum_smul_eq_maxEPower (hE : IsEVar E S) {ι : Type*}
    {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {Q : ι → Measure 𝓧} (hQ : ∀ i ∈ s, Q i ∈ 𝒬) (hQtop : ∀ i ∈ s, maxEPower (Q i) S ≠ ⊤)
    (hQbot : ∀ i ∈ s, maxEPower (Q i) S ≠ ⊥)
    (hmix : ∫ᵉ x, ENNReal.log (E x) ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Q i) =
      maxEPower (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) S)
    (hworst : ∀ i ∈ s, w i ≠ 0 →
      ∫ᵉ x, ENNReal.log (E x) ∂(Q i) - maxEPower (Q i) S ≤ worstRelEPower S 𝒬 E) :
    IsREGROW S 𝒬 E := by
  refine ⟨hE, fun E' hE' ↦ le_of_not_gt fun hlt ↦ ?_⟩
  -- two reals `d < r` strictly between the worst-case relative e-powers of `E` and `E'`
  obtain ⟨r, hEr, hrE'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨d, hEd, hdr⟩ := EReal.lt_iff_exists_real_btwn.1 hEr
  have hm (i : ι) (hi : i ∈ s) : ((maxEPower (Q i) S).toReal : EReal) = maxEPower (Q i) S :=
    EReal.coe_toReal (hQtop i hi) (hQbot i hi)
  set m : ι → ℝ := fun i ↦ (maxEPower (Q i) S).toReal
  -- the e-power of `E'` under the mixture is at least `r + ∑ i, w i * m i`
  have hlow : ((r + ∑ i ∈ s, w i * m i : ℝ) : EReal) ≤
      ∫ᵉ x, ENNReal.log (E' x) ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Q i) := by
    rw [eintegral_sum_ofReal_smul_measure s hw, ← one_mul r, ← hw1, Finset.sum_mul,
      ← Finset.sum_add_distrib, EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← mul_add, EReal.coe_mul]
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 (hw i hi))
    rw [EReal.coe_add, hm i hi,
      ← EReal.le_sub_iff_add_le (.inl (hQbot i hi)) (.inl (hQtop i hi))]
    exact hrE'.le.trans (worstRelEPower_le (hQ i hi))
  -- the e-power of `E` under the mixture is at most `d + ∑ i, w i * m i`
  have hupp : ∫ᵉ x, ENNReal.log (E x) ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Q i) ≤
      ((d + ∑ i ∈ s, w i * m i : ℝ) : EReal) := by
    rw [eintegral_sum_ofReal_smul_measure s hw, ← one_mul d, ← hw1, Finset.sum_mul,
      ← Finset.sum_add_distrib, EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← mul_add, EReal.coe_mul]
    rcases eq_or_ne (w i) 0 with h0 | h0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 (hw i hi))
    rw [EReal.coe_add, hm i hi, ← EReal.sub_le_iff_le_add (.inl (hQbot i hi)) (.inl (hQtop i hi))]
    exact (hworst i hi h0).trans hEd.le
  have := (hlow.trans (hE'.eintegral_log_le_maxEPower _)).trans (hmix.symm.trans_le hupp)
  rw [EReal.coe_le_coe_iff] at this
  linarith [EReal.coe_lt_coe_iff.1 hdr]

/-! ### Transport by a measurable equivalence -/

section Map

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {F : 𝓨 → ℝ≥0∞}

/-- The worst-case e-power over the images of the alternatives by a measurable equivalence. -/
lemma worstEPower_mapNull (e : 𝓧 ≃ᵐ 𝓨) (𝒬 : Set (Measure 𝓧)) (F : 𝓨 → ℝ≥0∞) :
    worstEPower (mapNull e 𝒬) F = worstEPower 𝒬 (F ∘ e) := by
  have h : mapNull e 𝒬 = (fun P ↦ P.map e) '' 𝒬 := mapNull_def e 𝒬
  simp only [worstEPower_def, h, iInf_image, eintegral_map_equiv, Function.comp_apply]

/-- The worst-case relative e-power for the images of the null and of the alternatives by a
measurable equivalence. -/
lemma worstRelEPower_mapNull (e : 𝓧 ≃ᵐ 𝓨) (S 𝒬 : Set (Measure 𝓧)) (F : 𝓨 → ℝ≥0∞) :
    worstRelEPower (mapNull e S) (mapNull e 𝒬) F = worstRelEPower S 𝒬 (F ∘ e) := by
  have h : mapNull e 𝒬 = (fun P ↦ P.map e) '' 𝒬 := mapNull_def e 𝒬
  simp only [worstRelEPower_def, h, iInf_image, eintegral_map_equiv,
    MeasurableEquiv.maxEPower_map_eq, Function.comp_apply]

/-- The e-variables for the image of a null by a measurable equivalence `e` are the functions `F`
such that `F ∘ e` is an e-variable for the null. -/
lemma isEVar_mapNull_equiv_iff (e : 𝓧 ≃ᵐ 𝓨) : IsEVar F (mapNull e S) ↔ IsEVar (F ∘ e) S :=
  ⟨fun h ↦ (isEVar_mapNull_iff e.measurable h.measurable).1 h,
    fun h ↦ (isEVar_mapNull_iff e.measurable (e.measurable_comp_iff.1 h.measurable)).2 h⟩

/-- **GROW e-variables are transported by measurable equivalences.** -/
lemma isGROW_mapNull_iff (e : 𝓧 ≃ᵐ 𝓨) :
    IsGROW (mapNull e S) (mapNull e 𝒬) F ↔ IsGROW S 𝒬 (F ∘ e) := by
  simp only [isGROW_iff, isEVar_mapNull_equiv_iff, worstEPower_mapNull]
  refine and_congr_right fun _ ↦ ⟨fun h E hE ↦ ?_, fun h E hE ↦ h _ hE⟩
  have hEe : (E ∘ e.symm) ∘ e = E := by ext; simp
  simpa only [hEe] using h (E ∘ e.symm) (by rwa [hEe])

/-- **REGROW e-variables are transported by measurable equivalences.** -/
lemma isREGROW_mapNull_iff (e : 𝓧 ≃ᵐ 𝓨) :
    IsREGROW (mapNull e S) (mapNull e 𝒬) F ↔ IsREGROW S 𝒬 (F ∘ e) := by
  simp only [isREGROW_iff, isEVar_mapNull_equiv_iff, worstRelEPower_mapNull]
  refine and_congr_right fun _ ↦ ⟨fun h E hE ↦ ?_, fun h E hE ↦ h _ hE⟩
  have hEe : (E ∘ e.symm) ∘ e = E := by ext; simp
  simpa only [hEe] using h (E ∘ e.symm) (by rwa [hEe])

end Map

end ProbabilityTheory
