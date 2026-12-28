# The two-law test

This is the supplement to [How bandwidth controls determinantal prediction](../bandwidth-scale.pdf), Sections 2, 3 and 11. Both main theorems have written proofs only.

For unit real vectors p and q, the probabilities are their squared coordinates. For an observable Y, assume both variances are at most m/4. Write A for the inner product and d for the difference of the two means. Then `Bridge.affinity_sq` gives (m + d²) A² ≤ m. For square roots of laws this yields (5).

For three such vectors p, q and r with m ≥ 1, set d to the mean under p minus that under q, and e to the mean under r minus that under p. Suppose |d|, |e| ≤ 1 and a, c ≥ 0 with 2(ad + ce) ≥ a + c. Then `Bridge.split_step` bounds a⟨p,q⟩ + c⟨p,r⟩ by (1 − 1/(16m))(a + c). This is weaker than the factor in (10). The example `Bridge.disjoint_boundary` has disjoint supports, zero variances and mean difference one. The file assumes the numerical hypotheses. It does not derive them for determinantal processes.

## Reproduction

Use Lean 4.37.1 and a prepared [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From that checkout run

```sh
lake env bash /path/to/determinantal-entropy/bandwidth/check.sh
```

The checker needs Bash and Python 3. It elaborates a fresh copy and requires all three reports to list exactly `propext`, `Classical.choice` and `Quot.sound`. The release reuses the successful elaboration and axiom reports for this exact [Affinity.lean](Affinity.lean) (SHA-256 `62c0f1415abee124fdaca836b18ccbe1189dd25c7d1ebbaf41661d62daa22317`). The original enclosing Lake project had manifest SHA-256 `3a08f16d9752810f05d5c12f174216ef6f22b9eb19f770f9868bd191fcd1e0c4`.

Copyright 2026 Sinity. Code Apache 2.0, text CC BY 4.0.
