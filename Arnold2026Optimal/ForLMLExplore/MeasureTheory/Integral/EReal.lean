/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral

/-!
# The extended integral against a finite sum of measures

Statlib's extended integral `∫ᵉ x, f x ∂μ` is additive in the measure `μ`, with no integrability
condition on `f`. It follows that the integral against a finite sum of measures is the sum of the
integrals, and that the integral against a finite sum `∑ i, w i • δ_{x i}` of weighted Dirac
measures is the weighted sum of the values `f (x i)`.

## Main statements

* `MeasureTheory.eintegral_finsetSum_measure`: the extended integral against a finite sum of
  measures is the sum of the extended integrals.
* `MeasureTheory.eintegral_sum_ofReal_smul_measure`: the same for a finite sum of measures with
  nonnegative real weights.
* `MeasureTheory.eintegral_sum_smul_dirac`: the extended integral against
  `∑ i, w i • δ_{x i}`, in a space with measurable singletons.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- The extended integral against a finite sum of measures is the sum of the extended integrals. -/
lemma eintegral_finsetSum_measure (s : Finset ι) (μ : ι → Measure Ω) (f : Ω → EReal) :
    ∫ᵉ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ᵉ x, f x ∂μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eintegral_add_measure, ih]

/-- The extended integral against a finite sum of measures with nonnegative real weights is the
weighted sum of the extended integrals. -/
lemma eintegral_sum_ofReal_smul_measure (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (μ : ι → Measure Ω) (f : Ω → EReal) :
    ∫ᵉ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • μ i) =
      ∑ i ∈ s, (w i : EReal) * ∫ᵉ x, f x ∂μ i := by
  rw [eintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eintegral_smul_measure ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal, max_eq_left (hw i hi)]

/-- In a space with measurable singletons, the extended integral against a finite sum of Dirac
measures with nonnegative real weights is the weighted sum of the values. -/
lemma eintegral_sum_smul_dirac [MeasurableSingletonClass Ω] (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → Ω) (f : Ω → EReal) :
    ∫ᵉ y, f y ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ s, (w i : EReal) * f (x i) := by
  simp [eintegral_sum_ofReal_smul_measure s hw]

end MeasureTheory
