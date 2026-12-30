# Selecting ranks

[Extraction.ensemble](Extraction/Ensemble.lean) proves the classification in the [paper](../extraction.pdf). Start with an ordered N-point orthogonal polynomial ensemble on a nonempty open real interval, possibly unbounded. The weight is positive and continuous there with finite moments through order 2N − 2. Choose any fixed subset of ranks. The retained points admit a scalar determinantal kernel exactly when the number kept is 0, 1 or N.

## What Lean checks

The proof starts with the normalized ordered Vandermonde-square density. The factorial measures sum over injections into the retained ranks. The identities hold for every measurable event, including orders exceeding the number retained. The kernel may be complex and nonsymmetric, with a measurable diagonal. Equality of densities is almost everywhere. The cases overlap for N = 1 and N = 2.

[Selection](Extraction/Selection.lean) supplies the correlation identities. [Classification](Extraction/Classification.lean) splits the negative cases into a [consecutive block](Extraction/Mirror.lean) and a selection with an [interior gap](Extraction/GapLaw.lean). The proof covers the stated family of ensembles. It does not classify general projection processes or separately formalize the Gaussian example.

## Reproduction

Run these commands in this directory with the pinned Lean and Mathlib versions.

```sh
lake exe cache get
lake build Extraction.Ensemble
```

The author build passed on 30 December 2026. The [axiom reports](axioms.txt) use only `propext`, `Classical.choice` and `Quot.sound`. An independent AI session compared the theorem statement with the paper. Sinity directed the work and OpenAI Codex formalized the proof. See the [paper notes](../README.md) for prior work and licensing.
