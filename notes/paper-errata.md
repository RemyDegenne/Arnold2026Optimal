# Errata of *Optimal e-values for testing the mean of a bounded random variable against a composite alternative*

Errors found in the paper while formalizing it, with their corrections. Each entry gives where the
error is (the revision of the paper, the result, the page or equation), the error, the correction,
the declarations that state the corrected form, the kind of error and when it was found. Entries
are numbered `E1`, `E2`, … and never renumbered.

## E1. Proof of Theorem 1 (a): a GROW e-variable need not be a coin-betting one

- **Where:** arXiv:2601.11347v2, Appendix D, page 10, second sentence of the proof of Theorem 1 (a):
  "Proposition 1 implies that `E_Q^GW` can only be of the form `x ↦ 1 + α⋆ (x - μ₀)`, for some
  `α⋆ ∈ I_{μ₀}`".
- **Error:** Proposition 1 says that every e-variable is below a coin-betting one at every point. So
  some maximizer of the GROW criterion is a coin-betting e-variable, but there are others. Let `ℓ` be
  the chord of `f_{α_GW}` between `A` and `B`, and let `E` be `E_{α_GW}` except at the point `μ₁`,
  where `E(μ₁) = exp(ℓ(μ₁))`. Since `f_{α_GW}` is strictly concave, `E(μ₁) < E_{α_GW}(μ₁)`, so `E` is
  an e-variable, and not a coin-betting one. Since `log E ≥ ℓ`, every `Q` of mean `μ₁` has
  `𝔼_Q[log E] ≥ ℓ(μ₁) = GROW(𝒬)`, so `E` also attains the supremum in (1). The two e-variables
  differ with positive probability under the alternative `δ_{μ₁}`, so uniqueness also fails up to
  null sets.
- **Correction:** "the GROW e-variable" of Section 2 is not unique here, and the theorem gives the one
  among the coin-betting e-variables, where it is unique: "By Proposition 1, we can look for
  `E_Q^GW` among the functions `x ↦ 1 + α⋆ (x - μ₀)`, for `α⋆ ∈ I_{μ₀}`." The values of GROW and
  REGROW, the parameters and the rest of the proof are not affected.
- **Lean:** `Arnold2026Optimal.theorem_1_a` states that `E_{α_GW}` is GROW and that no other
  coin-betting e-variable is. `Arnold2026Optimal.exists_isGROW_forall_ne_coinBet` is the
  counterexample.
- **Kind:** false statement in a proof, with no effect on the result.
- **Found:** round of 2026-12-13, on Theorem 1 (a).

## E2. Theorem 1 (c): the case `δ = min(μ₀ - A, B - μ₀)` has to be excluded

- **Where:** arXiv:2601.11347v2, Theorem 1 (c), page 4, last sentence, and Appendix D, page 13, last
  paragraph of the proof of Theorem 1 (c).
- **Error:** the claim for the alternatives `Q̂_δ = {Q : |E_Q[X] - μ₀| > δ}` is stated for every
  `δ > 0` with `(μ₀ - δ, μ₀ + δ) ⊆ (A, B)`. Both intervals are open, so `δ = min(μ₀ - A, B - μ₀)` is
  allowed. For this `δ`, an endpoint is at distance exactly `δ` from `μ₀`, so that no law in `Q̂_δ`
  has its mean there, and the claim is false:
  - If `μ₀ = (A + B)/2` and `δ = μ₀ - A = B - μ₀`, then `Q̂_δ` is empty. Every e-variable is then GROW
    and REGROW, with the infimum over the empty set equal to `+∞`, and neither is determined.
  - If `δ = μ₀ - A < B - μ₀`, then `Q̂_δ` is the one-sided alternative `E_Q[X] > μ₁` with
    `μ₁ = μ₀ + δ = 2μ₀ - A`. The e-variable `E_α` with `α = (μ₁ - μ₀)/((μ₀ - A)(B - μ₀)) > 0` has a
    positive worst-case e-power, at least its e-power under the law on `{A, B}` of mean `μ₁`. The
    e-power of the constant `1` is `0`, so that it is not GROW. The case `δ = B - μ₀ < μ₀ - A` is
    symmetric.

  In the proof, the step `inf_{|μ - μ₀| > δ} f_α^c(μ) = min{f_α(A), f_α(B)}`, and the corresponding
  one for `F_{α,β}^c`, need both `A` and `B` at distance more than `δ` from `μ₀`.
- **Correction:** assume `[μ₀ - δ, μ₀ + δ] ⊆ (A, B)`, that is `δ < min(μ₀ - A, B - μ₀)`. Then `δ_A`
  and `δ_B` are in `Q̂_δ` and the paper's proof applies. Alternatively, keep the condition on `δ` and
  take the alternatives `|E_Q[X] - μ₀| ≥ δ`. The first part of the theorem, for the alternatives
  `E_Q[X] ≠ μ₀`, is correct.
- **Lean:** `Arnold2026Optimal.isGROW_isREGROW_abs_sub` is the corrected form, and
  `Arnold2026Optimal.isGROW_isREGROW_compl_singleton` the first part. The two counterexamples are
  `Arnold2026Optimal.not_forall_isGROW_coinBet_abs_sub` (GROW is not unique on `[0, 1]` for
  `μ₀ = δ = 1/2`) and `Arnold2026Optimal.not_isGROW_one_abs_sub` (the constant `1` is not GROW for
  `δ = μ₀ - A < B - μ₀`). All are in `AC2026/TwoSided.lean`. The headline statement
  `Arnold2026Optimal.theorem_1_c` assumes `[μ₀ - δ, μ₀ + δ] ⊆ (A, B)`, as decided on
  2026-12-13; it was first stated with the paper's condition.
- **Kind:** missing hypothesis (a boundary case).
- **Found:** round of 2026-12-13, area E. The phase-1 statement check had not found it.
