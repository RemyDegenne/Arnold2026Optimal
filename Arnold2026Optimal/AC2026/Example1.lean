/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.AC2026.Defs
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli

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
  sorry

end Arnold2026Optimal
