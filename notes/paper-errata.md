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
