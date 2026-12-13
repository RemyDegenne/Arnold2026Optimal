# Blueprint outline

Written 2026-12-13, on LMLExplore `fa6a0a4`.

## Source and scope

- **[AC26]** S. Arnold and E. Clerico, *Optimal e-values for testing the mean of a bounded random
  variable against a composite alternative*, arXiv:2601.11347v2, CC BY 4.0, TeX source in
  `source/`. Separate counters: Example 1, Theorem 1 (a)–(c), Remarks 1–2 in the main text;
  Proposition 1, Corollary 1, Lemma 1, Theorem 2 (a)–(b) in the supplement.
- **Scope.** Example 1, Theorem 1 (a)–(c), Remark 1, and Theorem 2, the mirror case `μ₁ < μ₀` that
  Remark 2 states. Proposition 1 (Clerico's admissibility), Corollary 1 and Lemma 1 enter as
  blueprint lemmas used by the proofs. Not formalized: the prose identification of the worst-case
  distributions after Theorem 1 and Figures 1–3.

## Modelling

- **Sample space** `Icc A B` (subtype of `ℝ`). `meanLaws A B M`: the probability measures with mean
  in `M`; the paper's nulls and alternatives are `meanLaws A B {μ₀}`, `Iic μ₀`, `{μ₁}`, `Ioi μ₁`,
  `{μ₀}ᶜ`, `{μ | δ < |μ - μ₀|}`, and for Theorem 2 `Ici μ₀`, `Iio μ₁`.
- **E-variables** are Statlib's `IsEVar E S` with `E : 𝓧 → ℝ≥0∞`; the e-power is
  `∫ᵉ x, ENNReal.log (E x) ∂Q` (Statlib's extended integral, `-∞` when the negative part has
  infinite mean, as in the paper); `GRO(Q)` is LMLExplore's `maxEPower Q S`.
- **GROW and REGROW** for a set of alternatives: `worstEPower`, `worstRelEPower`, `IsGROW`,
  `IsREGROW` in `ForLMLExplore/EValues/Numeraire/WorstCase.lean`. LMLExplore's `worstCaseGrowth`
  (`EValues/Numeraire/Grow.lean`) is the prior-based version with a real offset; the paper's
  offset `maxEPower Q S` is in `EReal`.
- **"The GROW e-variable is `E_α`"** is stated as: `E_α` is GROW, and no other coin-betting
  e-variable is (the paper's proofs reduce to the coin-betting class through Proposition 1 and
  identify the parameter). GROW maximizers are not unique as functions (an e-variable below `E_α`
  away from the support of the worst cases has the same worst case).
- `coinBet μ₀ α x = ofReal (1 + α (x - μ₀))`; `F_{α,β}` and `G_{α,β}` are `logBetRatio` and
  `logBetRatioChord` with `Real.log`, used only where the arguments are positive: the equations
  defining `α_R` are stated on the open intervals, where `α = α_max` (resp. `α_min`) is excluded,
  which is not a solution under the paper's `log 0 = -∞`.
- **Example 1** on `Bool` with Mathlib's `Ber(true, false, μ)`, `μ : unitInterval`; `kl` is
  LMLExplore's `klBer`; `Z_ε` is `bernoulliBet μ₀ ε`.

## What exists

- **Statlib/LMLExplore**: `IsEVar`, `∫ᵉ`, `maxEPower`, `maxEPower_le_iff`,
  `IsEVar.eintegral_log_le_maxEPower`; the constraint nulls (`EValues/ConstraintNull/`), with
  `isEVar_constraintNull_iff` (e-variables below a bet, [LRR26, Theorem 3.1]); on `[0, 1]`,
  `meanEqNull`, `meanLeNull`, `isEVar_meanEqNull_iff`, `isEVar_meanLeNull_iff`,
  `isAdmissibleEVar_meanEqNull_iff` ([Cle25, Theorem 1] = [AC26, Proposition 1] on `[0, 1]`);
  `klBer` and its Bernoulli lemmas (`InformationTheory/KullbackLeibler/Bernoulli.lean`).
- **Mathlib**: `bernoulliMeasure`, `ConvexOn`/`ConcaveOn`, `Real.log`, `Real.rpow`, strict
  monotonicity and intermediate value theorems.

## Chapters and areas

| Chapter | Area | Results |
|---|---|---|
| `reduction.tex` | A | Proposition 1 and Corollary 1 on `[A, B]`, Lemma 1 (c-envelopes), the reduction of GROW and REGROW to the coin-betting parameters |
| `logbetratio.tex` | C–F | The functions `F` and `G`: positivity of the bets, monotonicity, convexity, the maximum of `G` at `α_G`, the equations of the REGROW parameters (added 2026-12-13) |
| `bernoulli.tex` | B | Example 1 |
| `point.tex` | C | Theorem 1 (a) |
| `onesided.tex` | D | Theorem 1 (b), Remark 1 |
| `twosided.tex` | E | Theorem 1 (c) |
| `mirror.tex` | F | Theorem 2 (a), (b) |

## Proof routes

- **A.** Proposition 1 on `[A, B]` from LMLExplore's constraint-null theory (or by the affine map
  onto `[0, 1]` and `isEVar_meanEqNull_iff`); Corollary 1 as in the paper; Lemma 1 as in Appendix C
  (two-point laws). Reduction: `GRO(Q) = sup_β E_Q[f_β]`, and for an e-variable `E ≤ E_α`, the
  worst-case (relative) e-power of `E` is at most that of `E_α`.
- **B.** Direct computation on `Bool`; concavity of `μ ↦ -kl(μ, ε)` and monotonicity in `ε`.
- **C.** As in the paper's proof of (a): `GROW = sup_α f_α^c(μ₁)` with `f_α^c` linear; for REGROW
  the bounds `φ(α) ≤ F_{α,α_max}(μ₁)` and `φ(α) ≤ G_{α,α_G}(μ₁)`, and the three cases of `β`.
- **D.** As (a) with the infimum over `μ > μ₁`; Remark 1 by direct calculation.
- **E.** `GROW = sup_α min (f_α(A), f_α(B)) = 0`; `REGROW = sup_α min (F_{α,α_min}(A), F_{α,α_max}(B))`.
  Done for the laws with mean in any set `M` that contains `A` and `B` (`AC2026/TwoSided.lean`), since
  only the point masses at `A` and `B` matter. The paper's condition on `δ` does not ensure
  `A, B ∈ M` (E2 in `notes/paper-errata.md`), so the headline statement assumes
  `[μ₀ - δ, μ₀ + δ] ⊆ (A, B)` instead (decided on 2026-12-13).
- **F.** The reflection `x ↦ A + B - x` maps Theorem 2 onto Theorem 1 and Remark 1, with
  `α ↦ -α`; `F` and `G` are invariant.

## Dependencies

A, B and the chapter on `F` and `G` start in parallel; C, D and E need A and the chapter on `F` and
`G`, and are independent of each other; F needs C and D. Remark 1 needs only the chapter on `F` and
`G`.

## Using the results on `F` and `G`

`AC2026/LogBetRatio.lean` is real analysis, with no measure:

- The results on `x ↦ F_{α,β}(x)` hold on any set where the bets are positive. For `β = α_max` this
  excludes `A`, where the bet `E_{α_max}` vanishes: take `s = Ioc A B` and treat the laws that charge
  `A` separately, since their e-power is `-∞` for `E_{α_max}`. The same holds for `α_min` at `B`.
- The results on `G_{α,β}` need `α, β` in the open interval `(α_min, α_max)`.
- `existsUnique_logBetRatio_eq_logBetRatioChord` gives the REGROW parameters of Theorem 1 (a), with
  `c = μ₁`, and of Theorem 1 (b), with `c = B`; its mirror image gives those of Theorem 2.
- The values of REGROW are `-log (1 + q r)` in Theorem 1 (b) (`logBetRatio_oneSidedRegrowParam`) and
  `-log 2` in Theorem 1 (c) (`logBetRatio_twoSidedRegrowParam_left`, `_right`).

## Using the reduction to coin betting

`AC2026/CoinBetting.lean` and `AC2026/EPower.lean` turn Theorems 1 (a)-(c) into real analysis on `F`
and `G`. With `S` the null of mean `μ₀` (the `_Iic` variants are for a mean at most `μ₀`):

- `isGROW_coinBet_singleton_iff` and `isREGROW_coinBet_singleton_iff` reduce GROW and REGROW to
  comparing `E_β` with `E_α`, for `β ∈ [α_min, α_max]`. They include that `E_α` is an e-variable only
  for such `α`, which the uniqueness claims need, since these quantify over every real `α`.
- **GROW.** `worstEPower_coinBet_singleton` is the worst-case e-power over the laws of mean `μ`, the
  chord of `f_α`; `worstEPower_coinBet_eq_bot` is the case where `E_α` vanishes at a charged point.
- **REGROW, lower bound at `α_R`.** `coe_le_worstRelEPower_iff_of_isCompleteClass`, then for each `β`
  `logBetRatio_add_eintegral_log_coinBet_le` when `F_{α,β}` is convex,
  `logBetRatioChord_add_eintegral_log_coinBet_le` when it is concave on `[A, B]`, or
  `add_eintegral_log_coinBet_le` with any affine minorant. For `β ≤ 0` in Theorem 1 (a), add the chord
  of `f_α` and the tangent of `-f_β` at `μ₁` (note R8 of `PAPER_ROADMAP.md`). For Theorem 1 (c), a
  constant minorant (`s = 0`) is enough, and `coe_le_worstRelEPower_coinBet_singleton` applies at once.
- **REGROW, upper bound at the other `α`.** `worstRelEPower_coinBet_le_logBetRatio` at a point mass,
  `worstRelEPower_coinBet_le_logBetRatioChord` at a law on `{A, B}`, and
  `worstRelEPower_coinBet_eq_bot` at `α_min` and `α_max`.
- **Theorem 1 (a)** follows these steps in `AC2026/Theorem1A.lean`. For `β ≤ 0`, Jensen's inequality
  for the convex `F_{0,β}` gives `𝔼_Q[f_β] ≤ 𝔼_Q[f_0]` (`eintegral_log_coinBet_le_of_nonpos`), and the
  case `β = 0` concludes, with no chord or tangent.
- **One-sided testing** (`AC2026/Theorem1B.lean`). The mean `μ₁` is not an alternative:
  `le_logBetRatioChord_of_forall_Ioo` passes the bounds at the means `μ > μ₁` to the limit. The lower
  bound at `α̃` uses the constant minorant `F_{α̃,β}(B)` for `β ≥ α̃`, so it does not need that
  `F_{α̃,β}` is convex.
- **Theorem 2.** `isGROW_coinBet_reflect_iff` and `isREGROW_coinBet_reflect_iff`
  (`AC2026/Reflection.lean`), for any two sets of means. They come from `isGROW_mapNull_iff` and
  `isREGROW_mapNull_iff`, for the reflection `x ↦ A + B - x` of `[A, B]`.
  `existsUnique_logBetRatio_eq_logBetRatioChord_of_lt` gives the uniqueness of the REGROW parameters.

## Equation numbers

The equation numbers of [AC26] are those of the compiled `source/arXiv.tex`: (1) GROW, (2) REGROW,
(5) `E_α`, (6) `α_min` and `α_max`, (7) `α_G`, (8) `α̃`, (9) `α̂`, (12) the c-envelope, (13) its formula
with two points. Phase 1 had cited (5)-(9) as (3)-(7); the docstrings are corrected (2026-12-13), but
the frozen comparator challenges keep the old numbers in theirs, which comparator does not read.
