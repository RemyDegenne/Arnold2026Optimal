/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import Arnold2026Optimal.ForLMLExplore.Analysis.Convex.Caratheodory
import Arnold2026Optimal.ForLMLExplore.Data.EReal.BigOperators
import Arnold2026Optimal.ForLMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Measure.Weighted
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner

/-!
# The convex envelope of an extended real function

The convex envelope of `f : V → EReal` is the function whose value at `x` is the infimum of the
real numbers `r` such that `(x, r)` is in the convex hull of the real epigraph `{(y, r) | f y ≤ r}`
of `f` [Roc70, §5]. A function that is only defined on a subset of `V` is extended by `⊤`, as for
Tau Ceti's `TauCeti.fenchelConjugate`, and convexity means convexity of the real epigraph. The
envelope is the greatest convex minorant of `f`, and it has two descriptions as an infimum:

* over the convex combinations `x = ∑ i, w i • y i`, of `∑ i, w i * f (y i)`, where `d + 1` points
  are enough in dimension `d`;
* in finite dimension and for a Borel `f`, over the probability measures of mean `x`, of the mean of
  `f`.

The second one makes it the worst-case mean of `f` over the laws of given mean.

## Main definitions

* `LMLExplore.convexEnvelope f`: the convex envelope of `f`.

## Main statements

* `LMLExplore.convex_epigraph_convexEnvelope`, `LMLExplore.convexEnvelope_le`,
  `LMLExplore.le_convexEnvelope_iff`: the envelope is the greatest convex minorant, and
  `LMLExplore.convexEnvelope_eq_self_iff`: it is equal to `f` exactly when `f` is convex.
* `LMLExplore.convexEnvelope_eq_iInf_sum`: the envelope as an infimum over the convex combinations
  of `n` points, for any `n` larger than the dimension [Roc70, Corollary 17.1.5], and
  `LMLExplore.convexEnvelope_eq_iInf_add`, the case of the real line, with two points.
* `LMLExplore.convexEnvelope_sum_smul_eq_of_affineIndependent`: for a concave function on a simplex,
  the envelope is the affine interpolation of the values at the vertices, and
  `LMLExplore.convexEnvelope_eq_chord`: on `[A, B]`, it is the chord between `A` and `B`.
* `LMLExplore.monotoneOn_convexEnvelope`, `LMLExplore.antitoneOn_convexEnvelope`: the envelope of a
  monotone function on an interval is monotone there.
* `LMLExplore.convexEnvelope_integral_le_eintegral`: Jensen's inequality for the envelope, and
  `LMLExplore.le_eintegral_of_convex_epigraph`: Jensen's inequality for a convex function with
  values in `EReal`, without continuity.
* `LMLExplore.convexEnvelope_extend_eq_iInf_eintegral`,
  `LMLExplore.convexEnvelope_eq_iInf_eintegral`: the envelope as an infimum over the laws of given
  mean.

## Implementation notes

Appendix C of [AC26] defines the envelope of a Borel function on `[A, B]` by the laws of given
mean, and proves the formula with two points by a double integral over the two sides of the mean.
Here the mean of `(X, f X)` is in the convex hull of the epigraph, since finite-dimensional convex
sets contain the means of their laws (`Convex.integral_mem_of_finiteDimensional`), and the number of
points is reduced by Carathéodory's theorem with a linear cost.

## References

* [Roc70] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
* [AC26] S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace LMLExplore

/-! ### The greatest convex minorant -/

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : V → EReal} {x : V} {r : ℝ}

/-- The **convex envelope** of an extended real function `f` on a real vector space: its value at
`x` is the infimum of the real numbers `r` such that `(x, r)` is in the convex hull of the real
epigraph `{(y, r) | f y ≤ r}` of `f` [Roc70, §5]. -/
noncomputable def convexEnvelope (f : V → EReal) (x : V) : EReal :=
  ⨅ (r : ℝ) (_ : (x, r) ∈ convexHull ℝ {p : V × ℝ | f p.1 ≤ p.2}), (r : EReal)

lemma convexEnvelope_def (f : V → EReal) (x : V) : convexEnvelope f x =
    ⨅ (r : ℝ) (_ : (x, r) ∈ convexHull ℝ {p : V × ℝ | f p.1 ≤ p.2}), (r : EReal) :=
  (rfl)

lemma convexEnvelope_le_coe (h : (x, r) ∈ convexHull ℝ {p : V × ℝ | f p.1 ≤ p.2}) :
    convexEnvelope f x ≤ r :=
  iInf₂_le r h

lemma convexEnvelope_lt_iff {a : EReal} : convexEnvelope f x < a ↔
    ∃ r : ℝ, (x, r) ∈ convexHull ℝ {p : V × ℝ | f p.1 ≤ p.2} ∧ (r : EReal) < a := by
  simp [convexEnvelope_def, iInf_lt_iff]

/-- The convex envelope is convex: its real epigraph is. -/
lemma convex_epigraph_convexEnvelope (f : V → EReal) :
    Convex ℝ {p : V × ℝ | convexEnvelope f p.1 ≤ p.2} := by
  rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hz' := EReal.coe_lt_coe_iff.1 hz
  obtain ⟨r', hr', hrr'⟩ := convexEnvelope_lt_iff.1
    (hx.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith : r < r + (z - (a * r + b * s)))))
  obtain ⟨s', hs', hss'⟩ := convexEnvelope_lt_iff.1
    (hy.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith : s < s + (z - (a * r + b * s)))))
  refine (convexEnvelope_le_coe ((convex_convexHull ℝ _) hr' hs' ha hb hab)).trans
    (EReal.coe_le_coe_iff.2 ?_)
  have h1 := mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.1 hrr').le ha
  have h2 := mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.1 hss').le hb
  calc a * r' + b * s' ≤ a * r + b * s + (a + b) * (z - (a * r + b * s)) := by linarith
    _ = z := by rw [hab]; ring

/-- The convex envelope of a function is below the function. -/
lemma convexEnvelope_le (f : V → EReal) : convexEnvelope f ≤ f := fun _ ↦
  EReal.le_of_forall_lt_iff_le.1 fun _ hz ↦ convexEnvelope_le_coe (subset_convexHull ℝ _ hz.le)

/-- **The convex envelope is the greatest convex minorant**: a function with a convex real epigraph
is below the convex envelope of `f` exactly when it is below `f`. -/
lemma le_convexEnvelope_iff (hg : Convex ℝ {p : V × ℝ | g p.1 ≤ p.2}) :
    g ≤ convexEnvelope f ↔ g ≤ f :=
  ⟨fun h ↦ h.trans (convexEnvelope_le f), fun h _ ↦ le_iInf₂ fun _ hr ↦
    convexHull_min (fun p hp ↦ (h p.1).trans hp) hg hr⟩

/-- The convex envelope is monotone in the function. -/
@[gcongr]
lemma convexEnvelope_mono (h : f ≤ g) : convexEnvelope f ≤ convexEnvelope g :=
  (le_convexEnvelope_iff (convex_epigraph_convexEnvelope f)).2 ((convexEnvelope_le f).trans h)

/-- A function is equal to its convex envelope exactly when it is convex, in the sense that its real
epigraph is. -/
lemma convexEnvelope_eq_self_iff :
    convexEnvelope f = f ↔ Convex ℝ {p : V × ℝ | f p.1 ≤ p.2} :=
  ⟨fun h ↦ h ▸ convex_epigraph_convexEnvelope f,
    fun h ↦ (convexEnvelope_le f).antisymm ((le_convexEnvelope_iff h).2 le_rfl)⟩

@[simp]
lemma convexEnvelope_convexEnvelope (f : V → EReal) :
    convexEnvelope (convexEnvelope f) = convexEnvelope f :=
  convexEnvelope_eq_self_iff.2 (convex_epigraph_convexEnvelope f)

/-- If an affine map `T` does not increase `f`, it does not increase its convex envelope. -/
lemma convexEnvelope_comp_affineMap_le (T : V →ᵃ[ℝ] V) (hT : ∀ y, f (T y) ≤ f y) (x : V) :
    convexEnvelope f (T x) ≤ convexEnvelope f x := by
  have hconv : Convex ℝ {p : V × ℝ | convexEnvelope f (T p.1) ≤ p.2} :=
    (convex_epigraph_convexEnvelope f).affine_preimage (T.prodMap (AffineMap.id ℝ ℝ))
  exact (le_convexEnvelope_iff hconv).2 (fun y ↦ (convexEnvelope_le f _).trans (hT y)) x

/-! ### Convex combinations -/

/-- **Jensen's inequality for the convex envelope and finite convex combinations.** -/
lemma convexEnvelope_sum_smul_le {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) {y : ι → V} (hy : ∀ i ∈ s, f (y i) ≠ ⊤) :
    convexEnvelope f (∑ i ∈ s, w i • y i) ≤ ∑ i ∈ s, (w i : EReal) * f (y i) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  obtain ⟨r, hr, hrz⟩ := EReal.exists_forall_le_coe_and_sum_mul_lt hy hz
  refine (convexEnvelope_le_coe (r := ∑ i ∈ s, w i * r i) ?_).trans (EReal.coe_le_coe_iff.2 hrz.le)
  have := (convex_convexHull ℝ {p : V × ℝ | f p.1 ≤ p.2}).sum_mem hw0 hw1
    fun i hi ↦ subset_convexHull ℝ _ (show (y i, r i) ∈ {p : V × ℝ | f p.1 ≤ p.2} from hr i hi)
  convert! this using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- The convex envelope of `f` is smaller than `a` at `x` exactly when a finite convex combination
of values of `f`, at points other than `⊤` with the barycenter `x`, is. -/
lemma convexEnvelope_lt_iff_exists_sum {a : EReal} : convexEnvelope f x < a ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (y : ι → V), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • y i = x ∧ (∀ i, f (y i) ≠ ⊤) ∧ ∑ i, (w i : EReal) * f (y i) < a := by
  constructor
  · intro h
    obtain ⟨r, hr, hra⟩ := convexEnvelope_lt_iff.1 h
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hzx⟩ := mem_convexHull_iff_exists_fintype.1 hr
    refine ⟨ι, _, w, fun i ↦ (z i).1, hw0, hw1, ?_,
      fun i ↦ ((hz i).trans_lt (EReal.coe_lt_top _)).ne, lt_of_le_of_lt ?_ hra⟩
    · simpa [Prod.fst_sum] using congr_arg Prod.fst hzx
    · have : r = ∑ i, w i * (z i).2 := by simpa [Prod.snd_sum] using (congr_arg Prod.snd hzx).symm
      rw [this, EReal.coe_finsetSum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hz i) (EReal.coe_nonneg.2 (hw0 i))
  · rintro ⟨ι, _, w, y, hw0, hw1, rfl, hy, h⟩
    exact (convexEnvelope_sum_smul_le (fun i _ ↦ hw0 i) hw1 fun i _ ↦ hy i).trans_lt h

/-- **The convex envelope through convex combinations of `n` points** [Roc70, Corollary 17.1.5]: in
a space of dimension smaller than `n`, the convex envelope of `f` at `x` is the infimum of
`∑ i, w i * f (y i)` over the convex combinations `x = ∑ i, w i • y i` of `n` points at which `f` is
not `⊤`. -/
theorem convexEnvelope_eq_iInf_sum [FiniteDimensional ℝ V] {n : ℕ} (hn : Module.finrank ℝ V < n)
    (f : V → EReal) (x : V) : convexEnvelope f x =
      ⨅ (w : Fin n → ℝ) (y : Fin n → V) (_ : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∑ i, w i • y i = x ∧ ∀ i, f (y i) ≠ ⊤), ∑ i, (w i : EReal) * f (y i) := by
  refine le_antisymm (le_iInf fun w ↦ le_iInf fun y ↦ le_iInf fun ⟨hw0, hw1, hyx, hy⟩ ↦ ?_) ?_
  · exact hyx ▸ convexEnvelope_sum_smul_le (fun i _ ↦ hw0 i) hw1 fun i _ ↦ hy i
  · refine le_of_forall_gt fun a ha ↦ ?_
    obtain ⟨ι, _, w, y, hw0, hw1, hyx, hy, hlt⟩ := convexEnvelope_lt_iff_exists_sum.1 ha
    obtain ⟨b, hb, hba⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    obtain ⟨r, hr, hrb⟩ := EReal.exists_forall_le_coe_and_sum_mul_lt (fun i _ ↦ hy i) hb
    obtain ⟨v, φ, hv0, hv1, hvy, hvr⟩ := exists_fin_sum_smul_eq_sum_mul_le hn y r hw0 hw1
    simp only [iInf_lt_iff]
    refine ⟨v, fun j ↦ y (φ j), ⟨hv0, hv1, hvy.trans hyx, fun j ↦ hy _⟩, lt_of_le_of_lt ?_ hba⟩
    calc ∑ j, (v j : EReal) * f (y (φ j)) ≤ ∑ j, (v j : EReal) * (r (φ j) : EReal) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hr _ (Finset.mem_univ _)) (EReal.coe_nonneg.2 (hv0 j))
      _ = ((∑ j, v j * r (φ j) : ℝ) : EReal) := by simp
      _ ≤ b := EReal.coe_le_coe_iff.2 (hvr.trans hrb.le)

/-- **The convex envelope of a concave function on a simplex** is the affine interpolation of its
values at the vertices. The points `p i` are the vertices, `f` is `⊤` off their convex hull and not
`⊤` at the vertices, and concavity enters through Jensen's inequality for the convex combinations of
the vertices. -/
lemma convexEnvelope_sum_smul_eq_of_affineIndependent {ι : Type*} [Fintype ι] {p : ι → V}
    (hp : AffineIndependent ℝ p) (hf_top : ∀ i, f (p i) ≠ ⊤)
    (hf_off : ∀ y ∉ convexHull ℝ (range p), f y = ⊤)
    (hf : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∑ i, (w i : EReal) * f (p i) ≤ f (∑ i, w i • p i))
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    convexEnvelope f (∑ i, w i • p i) = ∑ i, (w i : EReal) * f (p i) := by
  refine le_antisymm (convexEnvelope_sum_smul_le (fun i _ ↦ hw0 i) hw1 fun i _ ↦ hf_top i)
    (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨κ, _, v, y, hv0, hv1, hvy, hy, hlt⟩ := convexEnvelope_lt_iff_exists_sum.1 hlt
  -- each point `y k` at which `f` is not `⊤` is a convex combination of the vertices
  have hyk (k : κ) : ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ ∑ i, u i • p i = y k := by
    have hk : y k ∈ convexHull ℝ (range p) := by
      by_contra h
      exact hy k (hf_off _ h)
    rw [convexHull_range_eq_exists_affineCombination] at hk
    obtain ⟨s, u, hu0, hu1, hu⟩ := hk
    rw [s.affineCombination_eq_linear_combination _ _ hu1] at hu
    refine ⟨(s : Set ι).indicator u, indicator_nonneg hu0, ?_, ?_⟩
    · rw [← hu1, Finset.sum_indicator_subset _ s.subset_univ]
    · rw [← hu, ← Finset.sum_indicator_subset_of_eq_zero u (fun i a ↦ a • p i) s.subset_univ
        fun i ↦ zero_smul _ _]
  choose u hu0 hu1 hu using hyk
  -- by affine independence, the weights `w` are the mixtures of those of the points `y k`
  have hvu1 : ∑ i, ∑ k, v k * u k i = 1 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hu1, hv1]
  have hwu (i : ι) : w i = ∑ k, v k * u k i := by
    refine (hp.affineCombination_eq_iff_eq hw1 hvu1).1 ?_ i (Finset.mem_univ i)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ hvu1, ← hvy]
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hu]
  refine hlt.not_ge ?_
  calc ∑ i, (w i : EReal) * f (p i) = ∑ i, ∑ k, (v k : EReal) * ((u k i : EReal) * f (p i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hwu i, EReal.coe_finsetSum, EReal.sum_mul_of_nonneg fun k _ ↦
          EReal.coe_nonneg.2 (mul_nonneg (hv0 k) (hu0 k i))]
        simp only [EReal.coe_mul, mul_assoc]
    _ = ∑ k, (v k : EReal) * ∑ i, (u k i : EReal) * f (p i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (hv0 k)) (EReal.coe_ne_top _)]
    _ ≤ ∑ k, (v k : EReal) * f (y k) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hu k ▸ hf _ (hu0 k) (hu1 k)) (EReal.coe_nonneg.2 (hv0 k))

end Basic

/-! ### Functions on an interval -/

section Interval

variable {f : ℝ → EReal} {A B x : ℝ}

/-- **The convex envelope on the real line through pairs of points**: the infimum of
`(1 - t) * f y + t * f z` over the convex combinations `x = (1 - t) * y + t * z` of two points at
which `f` is not `⊤`. -/
lemma convexEnvelope_eq_iInf_add (f : ℝ → EReal) (x : ℝ) : convexEnvelope f x =
    ⨅ (t : ℝ) (y : ℝ) (z : ℝ) (_ : t ∈ Icc (0 : ℝ) 1 ∧ (1 - t) * y + t * z = x ∧ f y ≠ ⊤ ∧
      f z ≠ ⊤), (((1 - t : ℝ) : EReal) * f y + (t : EReal) * f z) := by
  rw [convexEnvelope_eq_iInf_sum (n := 2) (by simp)]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ le_iInf fun y ↦ le_iInf fun z ↦ le_iInf fun ⟨ht, hx, hy, hz⟩ ↦ ?_
    refine (iInf₂_le ![1 - t, t] ![y, z]).trans ((iInf_le _ ?_).trans ?_)
    · simp [Fin.forall_fin_two, ht.1, ht.2, hx, hy, hz]
    · simp
  · refine le_iInf fun w ↦ le_iInf fun y ↦ le_iInf fun ⟨hw0, hw1, hx, hy⟩ ↦ ?_
    simp only [Fin.sum_univ_two, smul_eq_mul] at hw1 hx ⊢
    have h0 : 1 - w 1 = w 0 := by linarith
    refine (iInf_le _ (w 1)).trans ((iInf₂_le (y 0) (y 1)).trans ((iInf_le _ ?_).trans ?_))
    · exact ⟨⟨hw0 1, by linarith [hw0 0]⟩, by rw [h0, hx], hy 0, hy 1⟩
    · rw [h0]

/-- **The convex envelope of a concave function on an interval** is the chord between the endpoints:
if `f` is `⊤` off `[A, B]`, not `⊤` at `A` and `B`, and above its chord on `[A, B]`, its convex
envelope is the chord. -/
lemma convexEnvelope_eq_chord (hAB : A < B) (hA : f A ≠ ⊤) (hB : f B ≠ ⊤)
    (hf_off : ∀ y ∉ Icc A B, f y = ⊤)
    (hf : ∀ y ∈ Icc A B, (((B - y) / (B - A) : ℝ) : EReal) * f A +
      (((y - A) / (B - A) : ℝ) : EReal) * f B ≤ f y) (hx : x ∈ Icc A B) :
    convexEnvelope f x = (((B - x) / (B - A) : ℝ) : EReal) * f A +
      (((x - A) / (B - A) : ℝ) : EReal) * f B := by
  have hBA : 0 < B - A := sub_pos.2 hAB
  have hp : AffineIndependent ℝ ![A, B] := affineIndependent_of_ne ℝ hAB.ne
  have hrange : convexHull ℝ (range ![A, B]) = Icc A B := by
    rw [Matrix.range_cons_cons_empty, convexHull_pair, segment_eq_Icc hAB.le]
  have hx' : ∑ i, ![(B - x) / (B - A), (x - A) / (B - A)] i • ![A, B] i = x := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp
    ring
  have h := convexEnvelope_sum_smul_eq_of_affineIndependent (f := f) hp
    (Fin.forall_fin_two.2 ⟨hA, hB⟩) (by rwa [hrange]) (fun w hw0 hw1 ↦ ?_)
    (w := ![(B - x) / (B - A), (x - A) / (B - A)])
    (Fin.forall_fin_two.2 ⟨div_nonneg (sub_nonneg.2 hx.2) hBA.le,
      div_nonneg (sub_nonneg.2 hx.1) hBA.le⟩) ?_
  · rw [hx'] at h
    simpa using h
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hw1 ⊢
    have hy : w 0 * A + w 1 * B ∈ Icc A B :=
      convex_Icc A B (left_mem_Icc.2 hAB.le) (right_mem_Icc.2 hAB.le) (hw0 0) (hw0 1) hw1
    have h0 : (B - (w 0 * A + w 1 * B)) / (B - A) = w 0 := by
      rw [div_eq_iff hBA.ne']; linear_combination (-B) * hw1
    have h1 : (w 0 * A + w 1 * B - A) / (B - A) = w 1 := by
      rw [div_eq_iff hBA.ne']; linear_combination A * hw1
    simpa [h0, h1] using hf _ hy
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- The convex envelope of a function that is nondecreasing on `[A, B]`, and `⊤` off `[A, B]`, is
nondecreasing on `[A, B]`. -/
lemma monotoneOn_convexEnvelope (hf_off : ∀ y ∉ Icc A B, f y = ⊤) (hf : MonotoneOn f (Icc A B)) :
    MonotoneOn (convexEnvelope f) (Icc A B) := by
  intro x hx y hy hxy
  rcases hy.1.eq_or_lt with rfl | hAy
  · rw [le_antisymm hxy hx.1]
  -- the contraction towards `A` that maps `y` to `x`
  have hl : (x - A) / (y - A) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hAy).le,
      div_le_one_of_le₀ (by linarith) (sub_pos.2 hAy).le⟩
  have h := convexEnvelope_comp_affineMap_le (f := f)
    (AffineMap.homothety A ((x - A) / (y - A))) (fun z ↦ ?_) y
  · rwa [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul,
      div_mul_cancel₀ _ (sub_pos.2 hAy).ne', sub_add_cancel] at h
  · by_cases hz : z ∈ Icc A B
    · have hz0 := sub_nonneg.2 hz.1
      have hle : (x - A) / (y - A) * (z - A) + A ≤ z := by nlinarith [hl.2]
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      exact hf ⟨by nlinarith [hl.1], hle.trans hz.2⟩ hz hle
    · rw [hf_off z hz]
      exact le_top

/-- The convex envelope of a function that is nonincreasing on `[A, B]`, and `⊤` off `[A, B]`, is
nonincreasing on `[A, B]`. -/
lemma antitoneOn_convexEnvelope (hf_off : ∀ y ∉ Icc A B, f y = ⊤) (hf : AntitoneOn f (Icc A B)) :
    AntitoneOn (convexEnvelope f) (Icc A B) := by
  intro x hx y hy hxy
  rcases hx.2.eq_or_lt with rfl | hxB
  · rw [le_antisymm hy.2 hxy]
  -- the contraction towards `B` that maps `x` to `y`
  have hl : (B - y) / (B - x) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hy.2) (sub_pos.2 hxB).le,
      div_le_one_of_le₀ (by linarith) (sub_pos.2 hxB).le⟩
  have h := convexEnvelope_comp_affineMap_le (f := f)
    (AffineMap.homothety B ((B - y) / (B - x))) (fun z ↦ ?_) x
  · have hBx : (B - y) / (B - x) * (x - B) + B = y := by
      have := (sub_pos.2 hxB).ne'
      field_simp
      ring
    rwa [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, hBx] at h
  · by_cases hz : z ∈ Icc A B
    · have hz0 := sub_nonneg.2 hz.2
      have hle : z ≤ (B - y) / (B - x) * (z - B) + B := by nlinarith [hl.2]
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      exact hf hz ⟨hz.1.trans hle, by nlinarith [hl.1]⟩ hle
    · rw [hf_off z hz]
      exact le_top

end Interval

/-! ### Laws of given mean -/

section Integral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : V → EReal} {α : Type*} {mα : MeasurableSpace α} {Q : Measure α} {X : α → V} {g : α → EReal}

/-- The case of `convexEnvelope_integral_le_eintegral` where the positive part of `g` has a finite
integral and `g` is truncated below. -/
private lemma convexEnvelope_integral_le_eintegral_max [IsProbabilityMeasure Q]
    (hX : Integrable X Q) (hg : AEMeasurable g Q) (hg_top : ∫⁻ a, (g a).toENNReal ∂Q ≠ ∞)
    (hfg : ∀ᵐ a ∂Q, f (X a) ≤ g a) (n : ℕ) :
    convexEnvelope f (∫ a, X a ∂Q) ≤ ∫ᵉ a, max (g a) ((-n : ℝ) : EReal) ∂Q := by
  have hgm : AEMeasurable (fun a ↦ max (g a) ((-n : ℝ) : EReal)) Q := hg.max aemeasurable_const
  have hbot : ∫ᵉ a, max (g a) ((-n : ℝ) : EReal) ∂Q ≠ ⊥ :=
    (bot_lt_eintegral_of_le (ae_of_all _ fun a ↦ le_max_right _ _) (EReal.coe_ne_bot _)).ne'
  have htop : ∫ᵉ a, max (g a) ((-n : ℝ) : EReal) ∂Q ≠ ⊤ := by
    -- the positive part of the truncation is that of `g`
    have hle : ∫ᵉ a, max (g a) ((-n : ℝ) : EReal) ∂Q ≤ ∫ᵉ a, ((g a).toENNReal : EReal) ∂Q :=
      eintegral_mono fun a ↦ max_le (EReal.coe_toENNReal_eq_max ▸ le_max_right _ _)
        ((EReal.coe_nonpos.2 (by simp)).trans (EReal.coe_ennreal_nonneg _))
    rw [eintegral_coe_ennreal] at hle
    exact ne_top_of_le_ne_top (EReal.coe_ennreal_eq_top_iff.not.2 hg_top) hle
  rw [eintegral_eq_integral_toReal hgm hbot htop]
  have hint := integrable_toReal_of_eintegral_ne_bot_of_ne_top hgm hbot htop
  refine convexEnvelope_le_coe ?_
  -- the mean of the points `(X a, max (g a) (-n))` is in the convex hull of the epigraph
  have hmem : ∀ᵐ a ∂Q, (X a, (max (g a) ((-n : ℝ) : EReal)).toReal) ∈
      convexHull ℝ {p : V × ℝ | f p.1 ≤ p.2} := by
    filter_upwards [hfg, ae_ne_top_of_eintegral_ne_top hgm (eintegrable_of_eintegral_ne_bot hbot)
      htop] with a ha ha_top
    refine subset_convexHull ℝ _ ?_
    rw [mem_ofPred_eq]
    exact (ha.trans (le_max_left _ _)).trans (EReal.le_coe_toReal ha_top)
  have hmean := (convex_convexHull ℝ _).integral_mem_of_finiteDimensional hmem (hX.prodMk hint)
  rwa [integral_pair hX hint] at hmean

/-- **Jensen's inequality for the convex envelope.** Let `Q` be a probability measure, `X` an
integrable random vector in a finite-dimensional space and `g` an extended real random variable with
a well-defined mean, almost surely at least `f ∘ X`. The convex envelope of `f` at the mean of `X`
is at most the mean of `g`. Neither measurability nor integrability of `f ∘ X` is needed. -/
theorem convexEnvelope_integral_le_eintegral [IsProbabilityMeasure Q] (hX : Integrable X Q)
    (hg : AEMeasurable g Q) (hgQ : EIntegrable g Q) (hfg : ∀ᵐ a ∂Q, f (X a) ≤ g a) :
    convexEnvelope f (∫ a, X a ∂Q) ≤ ∫ᵉ a, g a ∂Q := by
  by_cases hg_top : ∫⁻ a, (g a).toENNReal ∂Q = ∞
  · -- an infinite positive part gives the mean `⊤`
    have hneg : ∫⁻ a, (-g a).toENNReal ∂Q ≠ ∞ := hgQ.resolve_left (not_not.2 hg_top)
    rw [eintegral, hg_top, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hneg)]
    exact le_top
  -- monotone convergence for the truncations of `-g`
  obtain ⟨h, hhm, hgh⟩ := hg
  have hneg : ∫ᵉ a, -g a ∂Q ≤ -convexEnvelope f (∫ a, X a ∂Q) := by
    rw [eintegral_congr_ae (g := fun a ↦ -h a) (hgh.mono fun a ha ↦ by rw [ha])]
    refine eintegral_le_of_forall_min_le (f := fun a ↦ -h a) hhm.neg fun k ↦ ?_
    have hk := convexEnvelope_integral_le_eintegral_max hX ⟨h, hhm, hgh⟩ hg_top hfg k
    have htrunc (a : α) : min (-h a) (k : EReal) = -max (h a) ((-k : ℝ) : EReal) := by
      rw [← EReal.min_neg_neg, ← EReal.coe_neg, neg_neg]
      rfl
    rw [eintegral_congr htrunc, eintegral_neg, EReal.neg_le_neg_iff]
    · rwa [eintegral_congr_ae (g := fun a ↦ max (h a) ((-k : ℝ) : EReal))
        (hgh.mono fun a ha ↦ by rw [ha])] at hk
    · exact eintegrable_of_eintegral_ne_bot (bot_lt_eintegral_of_le
        (ae_of_all _ fun a ↦ le_max_right _ _) (EReal.coe_ne_bot _)).ne'
  rwa [eintegral_neg hgQ, EReal.neg_le_neg_iff] at hneg

/-- **Jensen's inequality for extended real convex functions**, without continuity: for `f` with a
convex real epigraph on a finite-dimensional space, an integrable random vector `X` and a random
variable `g` with a well-defined mean, almost surely at least `f ∘ X`, the value of `f` at the mean
of `X` is at most the mean of `g`. -/
lemma le_eintegral_of_convex_epigraph [IsProbabilityMeasure Q]
    (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2}) (hX : Integrable X Q) (hg : AEMeasurable g Q)
    (hgQ : EIntegrable g Q) (hfg : ∀ᵐ a ∂Q, f (X a) ≤ g a) : f (∫ a, X a ∂Q) ≤ ∫ᵉ a, g a ∂Q := by
  simpa only [convexEnvelope_eq_self_iff.2 hf] using
    convexEnvelope_integral_le_eintegral hX hg hgQ hfg

/-- **The convex envelope through the laws of given mean.** Let `X : α → V` be injective and
measurable, for instance the inclusion of a measurable subset of `V` or the identity, and extend a
measurable `f : α → EReal` to `V` by `⊤`. Its convex envelope at `x` is the infimum of the means of
`f` over the probability measures on `α` for which `X` has the mean `x` and `f` has a well-defined
mean. -/
theorem convexEnvelope_extend_eq_iInf_eintegral [MeasurableSpace V] [BorelSpace V]
    (hX : Function.Injective X) (hXm : Measurable X) {f : α → EReal} (hf : Measurable f) (x : V) :
    convexEnvelope (Function.extend X f ⊤) x =
      ⨅ (Q : Measure α) (_ : IsProbabilityMeasure Q ∧ Integrable X Q ∧ ∫ a, X a ∂Q = x ∧
        EIntegrable f Q), ∫ᵉ a, f a ∂Q := by
  refine le_antisymm (le_iInf₂ fun Q ⟨_, hXQ, hx, hfQ⟩ ↦ hx ▸
    convexEnvelope_integral_le_eintegral hXQ hf.aemeasurable hfQ
      (ae_of_all _ fun a ↦ (hX.extend_apply _ _ a).le)) (le_of_forall_gt fun b hb ↦ ?_)
  obtain ⟨ι, _, w, y, hw0, hw1, hyx, hy, hlt⟩ := convexEnvelope_lt_iff_exists_sum.1 hb
  -- the points of the convex combination are values of `X`
  have hya (i : ι) : ∃ a, X a = y i := by
    by_contra h
    exact hy i (Function.extend_apply' _ _ _ h)
  choose a ha using hya
  have hfa (i : ι) : Function.extend X f ⊤ (y i) = f (a i) := by rw [← ha, hX.extend_apply]
  simp only [hfa] at hy hlt
  have : MeasurableSingletonClass α := ⟨fun c ↦ by
    simpa [← image_singleton, hX.preimage_image] using hXm (measurableSet_singleton (X c))⟩
  simp only [iInf_lt_iff]
  refine ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i),
    ⟨isProbabilityMeasure_sum_smul_dirac hw0 hw1 a, ?_, ?_, .inl ?_⟩, ?_⟩
  · exact integrable_finsetSum_measure.2 fun i _ ↦
      (integrable_dirac' hXm.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_sum_smul_dirac hw0 hXm.stronglyMeasurable, ← hyx]
    simp [ha]
  · rw [lintegral_sum_smul_dirac]
    exact ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by simpa using hy i)
  · rwa [eintegral_sum_smul_dirac _ fun i _ ↦ hw0 i]

/-- The convex envelope of a Borel function `f` on a finite-dimensional space is the infimum of the
means of `f` over the probability measures of mean `x` under which `f` has a well-defined mean. -/
lemma convexEnvelope_eq_iInf_eintegral [MeasurableSpace V] [BorelSpace V] (hf : Measurable f)
    (x : V) : convexEnvelope f x =
      ⨅ (Q : Measure V) (_ : IsProbabilityMeasure Q ∧ Integrable id Q ∧ ∫ y, id y ∂Q = x ∧
        EIntegrable f Q), ∫ᵉ y, f y ∂Q := by
  have h := convexEnvelope_extend_eq_iInf_eintegral Function.injective_id measurable_id hf x
  rwa [show Function.extend id f ⊤ = f from
    funext fun y ↦ Function.injective_id.extend_apply f ⊤ y] at h

end Integral

end LMLExplore
