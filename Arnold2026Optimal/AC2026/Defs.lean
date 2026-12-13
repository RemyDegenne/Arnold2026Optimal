/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Arnold2026Optimal.ForLMLExplore.EValues.Numeraire.WorstCase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounded mean testing

The objects of [AC26]. Observations lie in an interval `[A, B]`, the subtype `Icc A B`. The nulls
and alternatives are the laws on `[A, B]` whose mean lies in a set `M` (`meanLaws A B M`), and the
coin-betting e-variables are `E_α (x) = 1 + α (x - μ₀)` for `α ∈ [(μ₀ - B)⁻¹, (μ₀ - A)⁻¹]`
[AC26, (5), (6)].

## Main definitions

* `meanLaws A B M`: the probability measures on `[A, B]` with mean in `M`.
* `coinBet μ₀ α`: the coin-betting e-variable `x ↦ 1 + α (x - μ₀)` [AC26, (5)], with values in
  `[0, ∞]`, truncated at `0`.
* `growParam A B μ₀ μ₁`: the GROW betting parameter `(μ₁ - μ₀) / ((μ₀ - A) (B - μ₀))`
  [AC26, (7)].
* `logBetRatio μ₀ α β x`: `F_{α,β}(x) = log ((1 + α (x - μ₀)) / (1 + β (x - μ₀)))` [AC26, §3].
* `logBetRatioChord A B μ₀ α β x`: `G_{α,β}(x)`, the linear interpolation of `F_{α,β}` between `A`
  and `B` [AC26, §3].
* `oneSidedRegrowParam A B μ₀ μ₁`: the REGROW parameter of the one-sided problem [AC26, (8)].
* `twoSidedRegrowParam A B μ₀`: the REGROW parameter of the two-sided problem [AC26, (9)].

## Implementation notes

The paper's `F_{α,β}` and `G_{α,β}` take values in `[-∞, ∞)`, with `log 0 = -∞`. They appear in the
statements only where their arguments are positive, so `Real.log` is used.

## References

* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Arnold2026Optimal

/-- The probability measures on `[A, B]` whose mean lies in `M` [AC26, §2]. -/
def meanLaws (A B : ℝ) (M : Set ℝ) : Set (Measure (Icc A B)) :=
  {P | IsProbabilityMeasure P ∧ ∫ x, (x : ℝ) ∂P ∈ M}

/-- The **coin-betting e-variable** `E_α : x ↦ 1 + α (x - μ₀)` on `[A, B]` [AC26, (5)], with values
in `[0, ∞]`; it is truncated at `0`, which does not happen for `α ∈ [(μ₀ - B)⁻¹, (μ₀ - A)⁻¹]`. -/
noncomputable def coinBet {A B : ℝ} (μ₀ α : ℝ) (x : Icc A B) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + α * ((x : ℝ) - μ₀))

/-- The **GROW betting parameter** `(μ₁ - μ₀) / ((μ₀ - A) (B - μ₀))` [AC26, (7)]. -/
noncomputable def growParam (A B μ₀ μ₁ : ℝ) : ℝ :=
  (μ₁ - μ₀) / ((μ₀ - A) * (B - μ₀))

/-- `F_{α,β}(x) = log ((1 + α (x - μ₀)) / (1 + β (x - μ₀)))` [AC26, §3]. -/
noncomputable def logBetRatio (μ₀ α β x : ℝ) : ℝ :=
  Real.log ((1 + α * (x - μ₀)) / (1 + β * (x - μ₀)))

/-- `G_{α,β}(x)`, the linear interpolation of `F_{α,β}` between `A` and `B` [AC26, §3]. -/
noncomputable def logBetRatioChord (A B μ₀ α β x : ℝ) : ℝ :=
  ((B - x) * logBetRatio μ₀ α β A + (x - A) * logBetRatio μ₀ α β B) / (B - A)

/-- The REGROW betting parameter of the one-sided problem [AC26, (8)]: with
`r = ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁))`, it is
`((B - μ₀) - (μ₀ - A) (B - μ₁) / (B - A) r) / ((μ₀ - A) (B - μ₀) (1 + (B - μ₁) / (B - A) r))`. -/
noncomputable def oneSidedRegrowParam (A B μ₀ μ₁ : ℝ) : ℝ :=
  ((B - μ₀) - (μ₀ - A) * (B - μ₁) / (B - A) * ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁))) /
    ((μ₀ - A) * (B - μ₀) * (1 + (B - μ₁) / (B - A) * ((μ₁ - A) / (B - A)) ^ ((μ₁ - A) / (B - μ₁))))

/-- The REGROW betting parameter of the two-sided problem,
`((A + B) / 2 - μ₀) / ((μ₀ - A) (B - μ₀))` [AC26, (9)]. -/
noncomputable def twoSidedRegrowParam (A B μ₀ : ℝ) : ℝ :=
  ((A + B) / ((2 : ℕ) : ℝ) - μ₀) / ((μ₀ - A) * (B - μ₀))

end Arnold2026Optimal
