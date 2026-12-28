# Theorem 2 of “When is determinantal prediction continuous?” in Lean

[Paper](../../continuity.pdf) · [TeX](../../continuity.tex) · [Definitions](Past/Definitions.lean) · [Theorem](Past/Theorem.lean) · [Check](check.sh)

Sinity, 28 December 2026. AI systems developed the arguments, the formal
proof and this text under Sinity’s direction. No independent human review.

Lean proves Theorem 2 in full. It was Theorem 1 of “The remote past of a stationary
determinantal process”, and the comments in the files use that number. It holds for every measurable symbol f on the
circle with values in [0,1], except f = 0 a.e. and f = 1 a.e. The process is
constructed, not assumed. No hypothesis is left open.

```lean
theorem remote_past (s : Symbol)
    (h0 : ¬ s.f =ᵐ[haarAddCircle] 0) (h1 : ¬ s.f =ᵐ[haarAddCircle] 1)
    {μ : Measure (ℤ → Bool)} (hμ : IsDPP μ s.kernel) :
    ((∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map past), ContinuousAt G y) ↔
      0 < GM s.f * GM fun t => 1 - s.f t) ∧
    (0 < GM s.f * GM (fun t => 1 - s.f t) →
      (∃ H : ℝ, Tendsto (fun n : ℕ => blockEntropy μ n / n) atTop (𝓝 H) ∧
        (∀ n, lowerBound μ n ≤ H) ∧ Tendsto (lowerBound μ) atTop (𝓝 H)) ∧
      ∀ n : ℕ, 1 ≤ n → spread μ (n - 1) ≤
        √(Real.log (runProb μ n true / GM s.f ^ n) / (2 * n)) +
        √(Real.log (runProb μ n false / GM (fun t => 1 - s.f t) ^ n) / (2 * n)))
```

The first part is the continuity criterion. The second part gives the entropy
rate H, the lower bounds that converge to it, and the bound on the mean spread
after n − 1 bits.

## The definitions

They are all in `Past/Definitions.lean`, in terms of Mathlib. A one is `true`.

| In the paper | In Lean |
| --- | --- |
| Measurable f: 𝕋 → [0,1] | `s : Symbol`, with `s.f : UnitAddCircle → ℝ` |
| f̂(i − j) with normalized Haar measure | `s.kernel i j`, by `AddCircle.fourierCoeff` |
| The process X with P(Xᵢ = 1 for i in F) = det f̂(i − j) | a probability measure `μ` on `ℤ → Bool` with `IsDPP μ s.kernel`. `Symbol.exists_unique` gives exactly one for each f |
| GM(g) = exp ∫ log g, with exp(−∞) = 0 | `GM g`, which is 0 if g vanishes on a set of positive measure or log g is not integrable. `Symbol.tendsto_GM` shows that this is the limit of exp ∫ log max(f, 1/(n+1)) |
| A version of G = P(X₀ = 1 ∣ past) | `IsVersion μ G`: G is a measurable function of the past and G(past) equals Mathlib’s conditional expectation almost surely |
| Continuous at almost every past | `∀ᵐ y ∂(μ.map past), ContinuousAt G y` in the product topology on `Set.Iio 0 → Bool` |
| L_S and U_S | `lower μ S ω` and `upper μ S ω`, the infimum and supremum of P(X₀ = 1 ∣ X_S = ω_S, X_E = 1) and P(X₀ = 1 ∣ X_S = ω_S, X_E = 0) over all finite sets E of negative integers outside S |
| Mean spread after the last n bits | `spread μ n` |
| P(1ⁿ) and P(0ⁿ) | `runProb μ n true` and `runProb μ n false` |
| Entropy rate | the limit of `blockEntropy μ n / n`, where `blockEntropy μ n` is the Shannon entropy of n consecutive bits in nats |
| E min(h(L), h(U)) and E h(p) after the last n bits | `lowerBound μ n` and `upperBound μ n` |

## Scope

| In the paper | In Lean | |
| --- | --- | --- |
| Theorem 2, the criterion, the entropy bounds and the bound (2) | `remote_past` | complete |
| Display (19): the rate is E h(G) and lies between the two bounds. The upper bound converges | `entropy_rate` | complete, for every symbol and every version G |
| The certificate in Section 12: if ab > 0 and the bound (2) is at most ε, every estimate V between the two extreme predictions satisfies E\|t − V\| ≤ ε, and the two entropy bounds differ by at most h(min(ε, 1/2)) | `certificate` | complete |
| Theorem 2, discontinuity if ab = 0 | `discontinuity` | every version is discontinuous at the past with probability at least ∫f if a = 0, at least ∫(1 − f) if b = 0, and at every past if a = b = 0 |
| The process exists, is unique and stationary. Complementing replaces f by 1 − f | `Symbol.exists_unique`, `Symbol.stationary`, `Symbol.swap_dpp` | complete on ℤ |
| Every finite word has positive probability | `Strict.word_pos`, `Symbol.strict` | complete on ℤ |
| Negative regression | `Strict.extend`, `Strict.flip` | for the event that a finite set is occupied, given a finite word |
| The infimum over the past is GM(f) | `Symbol.mean_le`, `Symbol.mean_lt` | Szegő’s infimum on ℤ, no condition on log f |
| Lemma 7 | `version_between`, `limit_continuousAt` | only the parts used here, on ℤ |
| All other results of the paper | – | not in this project |

`RemotePast.lean` holds the finite inequality behind the width bound. It
derives the bound from abstract properties of forecasts, the structure
`RemotePast.Side`. `Past/History.lean` proves all these properties for the
process (`side`), and `Past/Average.lean` identifies the averages.

## The proof

The route is that of the paper. These steps differ or were only cited there.

1. After a finite word, further ones have determinantal probabilities whose
   kernel is a Hermitian Schur complement (`ones_after`). So two sites are
   negatively correlated after every word. Induction gives regression.
2. Szegő’s infimum is proved directly. The lower bound uses Jensen’s inequality
   and the Mahler measure of a polynomial with constant term 1. For the upper
   bound, log f is cut off and approximated by a real trigonometric polynomial,
   and its half with negative frequencies is exponentiated.
3. If a = 0, long runs of ones make every later site vacant in the limit. So
   the prediction after any word followed by ones tends to 0, and every version
   is at most 0 at its continuity points.
4. If ab > 0, the limit of the lower predictions is a version. It is
   continuous wherever the two extreme predictions merge.
5. Predictions from longer words converge to every version by Lévy’s theorem.
   The entropy display follows by dominated convergence and Jensen’s inequality.
6. The certificate uses |h(s) − h(t)| ≤ h(|s − t|), proved from concavity and
   symmetry, and Jensen’s inequality.

## Reproduce

With Git and Elan installed, run here

```sh
lake exe cache get
lake env bash check.sh
```

The script checks the pins and the checksums, compiles all modules from source
in a new directory, compares the definitions, the statements and the axiom
reports with `audit.txt`, and checks the modules again with `leanchecker`. It
needs about two minutes on one core. Every report lists exactly `propext`,
`Classical.choice` and `Quot.sound`. The script also runs from a Mathlib
checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with Lean 4.37.1, as
`lake env bash PATH/TO/check.sh`. `lake build` works as well.

Text CC BY 4.0. Code Apache 2.0.
