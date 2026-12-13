/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Carathéodory's theorem with a linear cost

A convex combination `∑ i, w i • z i` whose point `z i` costs `c i` has the cost `∑ i, w i * c i`.
Carathéodory's theorem replaces it by a convex combination of the same value, of affinely
independent points among the `z i`. This reduction can be made without increasing the cost. In
dimension `d`, it gives `d + 1` points [Roc70, Corollary 17.1.5].

## Main statements

* `LMLExplore.exists_affineIndependent_sum_smul_eq_sum_mul_le`: weights of the same combination,
  charging affinely independent points, with at most the same cost.
* `LMLExplore.exists_fin_sum_smul_eq_sum_mul_le`: in a finite-dimensional space, the same for
  exactly `n` points, for any `n > finrank`, with repetitions and zero weights allowed.

## Implementation notes

Among the weights of the combination with at most the given cost, take some with the fewest nonzero
weights. If the charged points were affinely dependent, moving the weights along an affine relation,
in the direction that does not increase the cost, until one of them vanishes, would give fewer.

## References

* [Roc70] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
-/

public section

open Finset

namespace LMLExplore

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Fintype ι]

/-- If the points charged by a convex combination are affinely dependent, there are weights of the
same combination with at most the same cost that charge strictly fewer points. -/
private lemma exists_card_lt_of_not_affineIndependent (z : ι → E) (c : ι → 𝕜) {w : ι → 𝕜}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (h : ¬ AffineIndependent 𝕜 fun i : {i // w i ≠ 0} ↦ z i) :
    ∃ w' : ι → 𝕜, (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧ #{i | w' i ≠ 0} < #{i | w i ≠ 0} ∧
      ∑ i, w' i • z i = ∑ i, w i • z i ∧ ∑ i, w' i * c i ≤ ∑ i, w i * c i := by
  classical
  -- an affine relation `g` between the charged points, extended by zero
  obtain ⟨g, hg1, hgz, hgw, hg0⟩ : ∃ g : ι → 𝕜, ∑ i, g i = 0 ∧ ∑ i, g i • z i = 0 ∧
      (∀ i, w i = 0 → g i = 0) ∧ ∃ i, g i ≠ 0 := by
    rw [affineIndependent_iff] at h
    push Not at h
    obtain ⟨s, g, hg1, hgz, i, hi, hgi⟩ := h
    refine ⟨fun i ↦ ∑ j ∈ s, if (j : ι) = i then g j else 0, ?_, ?_, fun i hi ↦ ?_, i, ?_⟩
    · rw [sum_comm]
      simpa using hg1
    · simp_rw [sum_smul]
      rw [sum_comm]
      simpa using hgz
    · refine sum_eq_zero fun j _ ↦ ite_eq_right fun hj ↦ j.property ?_
      rw [hj, hi]
    · dsimp only
      rw [sum_eq_single_of_mem i hi fun j _ hj ↦ ite_eq_right fun hji ↦ hj (Subtype.ext hji)]
      simpa using hgi
  -- up to a change of sign, the relation has a nonnegative cost
  wlog hgc : 0 ≤ ∑ i, g i * c i generalizing g
  · obtain ⟨i, hi⟩ := hg0
    exact this (-g) (by simp [hg1]) (by simp [hgz]) (fun i hi ↦ by simp [hgw i hi])
      ⟨i, by simpa using hi⟩ (by simpa using (not_le.1 hgc).le)
  -- the index `i₀` at which the weights `w - t * g` vanish first
  obtain ⟨i₁, -, hi₁⟩ : ∃ i ∈ univ, 0 < g i :=
    exists_pos_of_sum_zero_of_exists_nonzero g hg1 (by simpa using hg0)
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image {i | 0 < g i} (fun i ↦ w i / g i) ⟨i₁, by simpa⟩
  simp only [mem_filter, mem_univ, true_and] at hi₀ hmin
  set t := w i₀ / g i₀
  have ht : 0 ≤ t := div_nonneg (hw0 i₀) hi₀.le
  have ht₀ : w i₀ - t * g i₀ = 0 := by simp [t, hi₀.ne']
  refine ⟨fun i ↦ w i - t * g i, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge 0 (g i) with hi | hi
    · exact sub_nonneg.2 ((le_div_iff₀ hi).1 (hmin i hi))
    · exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos ht hi).trans (hw0 i))
  · rw [sum_sub_distrib, ← mul_sum, hg1, hw1, mul_zero, sub_zero]
  · refine card_lt_card ((ssubset_iff_of_subset fun i hi ↦ ?_).2 ⟨i₀, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact fun h0 ↦ hi (by simp [h0, hgw i h0])
    · simp only [mem_filter, mem_univ, true_and]
      exact fun h0 ↦ hi₀.ne' (hgw i₀ h0)
    · simp [ht₀]
  · simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hgz, smul_zero, sub_zero]
  · simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ht hgc)

/-- **Carathéodory's theorem with a linear cost**: a convex combination `∑ i, w i • z i` is a convex
combination of affinely independent points among the `z i`, with weights `w'` whose cost
`∑ i, w' i * c i` is at most `∑ i, w i * c i`. -/
lemma exists_affineIndependent_sum_smul_eq_sum_mul_le (z : ι → E) (c : ι → 𝕜) {w : ι → 𝕜}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ w' : ι → 𝕜, (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧
      AffineIndependent 𝕜 (fun i : {i // w' i ≠ 0} ↦ z i) ∧
      ∑ i, w' i • z i = ∑ i, w i • z i ∧ ∑ i, w' i * c i ≤ ∑ i, w i * c i := by
  induction hn : #{i | w i ≠ 0} using Nat.strong_induction_on generalizing w with | _ n ih
  by_cases h : AffineIndependent 𝕜 fun i : {i // w i ≠ 0} ↦ z i
  · exact ⟨w, hw0, hw1, h, rfl, le_rfl⟩
  obtain ⟨v, hv0, hv1, hcard, hvz, hvc⟩ := exists_card_lt_of_not_affineIndependent z c hw0 hw1 h
  obtain ⟨w', hw'0, hw'1, hw', hw'z, hw'c⟩ := ih _ (hn ▸ hcard) hv0 hv1 rfl
  exact ⟨w', hw'0, hw'1, hw', hw'z.trans hvz, hw'c.trans hvc⟩

omit [IsStrictOrderedRing 𝕜] in
/-- Let `e` send the indices of the nonzero weights `w` into a finite type. Extend the weights by
zero and the indices by a constant along `e`: the sums over the two types are equal. -/
private lemma sum_extend_weights {κ M : Type*} [Fintype κ] [AddCommMonoid M] {w : ι → 𝕜}
    (e : {i // w i ≠ 0} ↪ κ) (i₀ : ι) (f : 𝕜 → ι → M) (hf : ∀ i, f 0 i = 0) :
    ∑ j, f (Function.extend e (fun i ↦ w i) 0 j) (Function.extend e (fun i ↦ i) (fun _ ↦ i₀) j) =
      ∑ i, f (w i) i := by
  rw [← Fintype.sum_of_injective e e.injective (fun i ↦ f (w i) i) _
    (fun j hj ↦ by simp [Function.extend_apply' _ _ _ hj, hf])
    fun i ↦ by simp [e.injective.extend_apply]]
  exact Fintype.sum_of_injective _ Subtype.val_injective _ _
    (fun i hi ↦ by rw [show w i = 0 by simpa using hi, hf]) fun _ ↦ rfl

/-- **Carathéodory's theorem with a linear cost and `finrank + 1` points** [Roc70,
Corollary 17.1.5]: for `n > finrank`, a convex combination `∑ i, w i • z i` in a finite-dimensional
space is a convex combination of `n` points among the `z i`, possibly repeated, whose cost is at
most `∑ i, w i * c i`. -/
theorem exists_fin_sum_smul_eq_sum_mul_le [FiniteDimensional 𝕜 E] {n : ℕ}
    (hn : Module.finrank 𝕜 E < n) (z : ι → E) (c : ι → 𝕜) {w : ι → 𝕜} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    ∃ (v : Fin n → 𝕜) (φ : Fin n → ι), (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧
      ∑ j, v j • z (φ j) = ∑ i, w i • z i ∧ ∑ j, v j * c (φ j) ≤ ∑ i, w i * c i := by
  classical
  obtain ⟨w', hw'0, hw'1, hind, hw'z, hw'c⟩ :=
    exists_affineIndependent_sum_smul_eq_sum_mul_le z c hw0 hw1
  -- at most `n` points are charged, and the other positions get the weight zero
  have hcard : Fintype.card {i // w' i ≠ 0} ≤ Fintype.card (Fin n) :=
    hind.card_le_finrank_succ.trans
      (by rw [Fintype.card_fin]; exact (Nat.succ_le_succ (Submodule.finrank_le _)).trans hn)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨i₀, -⟩ : ∃ i, w' i ≠ 0 := by
    by_contra! h
    simp [h] at hw'1
  refine ⟨Function.extend e (fun i ↦ w' i) 0, Function.extend e (fun i ↦ i) fun _ ↦ i₀, fun j ↦ ?_,
    (sum_extend_weights e i₀ (fun a _ ↦ a) fun _ ↦ rfl).trans hw'1,
    (sum_extend_weights e i₀ (fun a i ↦ a • z i) fun _ ↦ zero_smul _ _).trans hw'z,
    (sum_extend_weights e i₀ (fun a i ↦ a * c i) fun _ ↦ zero_mul _).trans_le hw'c⟩
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simpa [e.injective.extend_apply] using hw'0 i
  · simp [Function.extend_apply' _ _ _ hj]

end LMLExplore
