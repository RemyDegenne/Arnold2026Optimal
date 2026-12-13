/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.EReal.BigOperators

/-!
# Weighted sums in the extended reals

Let `w i` be real weights and `a i ≠ ⊤` extended reals. The weighted sum `∑ i, w i * a i` may be
`⊥`. Every real number above it is above a weighted sum `∑ i, w i * r i` of real numbers
`r i ≥ a i`.

## Main statements

* `EReal.exists_forall_le_coe_and_sum_mul_lt`: the real numbers `r i`.
-/

public section

namespace EReal

/-- If a weighted sum `∑ i ∈ s, w i * a i` in `EReal`, with real weights `w i` and `a i ≠ ⊤`, is
smaller than a real `b`, then so is `∑ i ∈ s, w i * r i` for some real numbers `r i ≥ a i`. -/
lemma exists_forall_le_coe_and_sum_mul_lt {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {a : ι → EReal} (ha : ∀ i ∈ s, a i ≠ ⊤) {b : ℝ}
    (h : ∑ i ∈ s, (w i : EReal) * a i < b) :
    ∃ r : ι → ℝ, (∀ i ∈ s, a i ≤ r i) ∧ ∑ i ∈ s, w i * r i < b := by
  classical
  by_cases hbot : ∃ i ∈ s, w i ≠ 0 ∧ a i = ⊥
  · -- a term of positive weight equal to `⊥` is replaced by a small enough real number
    obtain ⟨j, hj, hwj, haj⟩ := hbot
    set c := ∑ i ∈ s.erase j, w i * (a i).toReal
    refine ⟨Function.update (fun i ↦ (a i).toReal) j ((b - 1 - c) / w j), fun i hi ↦ ?_, ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp [haj]
      · simpa [hij] using EReal.le_coe_toReal (ha i hi)
    · rw [← Finset.add_sum_erase s _ hj]
      have : ∑ i ∈ s.erase j, w i * Function.update (fun i ↦ (a i).toReal) j
          ((b - 1 - c) / w j) i = c :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [this, Function.update_self, mul_div_cancel₀ _ hwj]
      linarith
  · -- otherwise the terms of positive weight are real
    push Not at hbot
    refine ⟨fun i ↦ (a i).toReal, fun i hi ↦ EReal.le_coe_toReal (ha i hi), ?_⟩
    rw [← EReal.coe_lt_coe_iff, coe_finsetSum]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi ↦ ?_) h
    rcases eq_or_ne (w i) 0 with h0 | h0
    · simp [h0]
    · rw [EReal.coe_mul, EReal.coe_toReal (ha i hi) (hbot i hi h0)]

end EReal
