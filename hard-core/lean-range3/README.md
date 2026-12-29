# Lean 4 proof: Density of 3-dependent hard-core processes (Theorem 1)

Complete, unconditional Lean 4.37.1 proof of Theorem 1 (`main`) of `hard-core.tex`:
existence of the maximum density $M(k)$ for every $k$, $0.36127578 < M(2) < 0.3615$, and $0.3817 \le M(3) < 0.4$ (question of Holroyd and Liggett).

- **Statement & theorem:** `hard_core_density_bounds` and `Density30.main` in `Density30/Statement.lean` (Mathlib definitions only).
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`; finite checks use `decide +kernel`).
- **Build:** `lake exe cache get && lake build`.
- **Verification scope:** Built from source by the author AI session; statements compared against `hard-core.tex` by an independent AI session. No human mathematical review.
