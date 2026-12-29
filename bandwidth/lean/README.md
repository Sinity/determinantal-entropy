# Lean 4 proof: Finite range and the distant past (Theorem "One site")

Complete, unconditional Lean 4.37.1 proof of Theorem `worst` ("One site") of `bandwidth.tex` on finite intervals.

- **Statement:** `Bandwidth.OneSite` (`Upper`, `LowerProjection`, `Lower`) in `Bandwidth/Statement.lean` (Mathlib definitions only).
- **Main theorem:** `Bandwidth.worst` in `Bandwidth/Main.lean`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `lake exe cache get && lake build && lake env lean Audit.lean`.
- **Verification scope:** Built from source by the author AI session; statements compared against `bandwidth.tex` by an independent AI session. No human mathematical review.
