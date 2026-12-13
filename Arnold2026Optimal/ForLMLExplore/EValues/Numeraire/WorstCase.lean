/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf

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

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S 𝒬 : Set (Measure 𝓧)} {E : 𝓧 → ℝ≥0∞}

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

end ProbabilityTheory
