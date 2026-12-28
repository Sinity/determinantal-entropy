# The densest two-dependent hard-core renewal process

> The paper that this page belongs to is now part of [*How dense can a finitely dependent hard-core process be?*](../hard-core/). The files here stay as they were.

[Paper](../renewal.pdf) · [LaTeX](../renewal.tex) · [Lean](Renewal.lean)

For the exact arithmetic checks, from the repository root run

    python3 renewal/check.py

This uses the standard library. The four spectral examples have first negative
gaps 8, 25, 81 and 256. Finite tests alone cannot certify the infinite tail.

For the Lean supplement, use Lean 4.37.1 and a prepared Mathlib checkout at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From that checkout run

    lake env bash /absolute/path/to/renewal/check.sh

The script checks a fresh copy using a single Lean thread and verifies the
seven axiom reports against propext, Classical.choice and Quot.sound.
The namespace is `Renewal`. For real parameters, `Allowed` imposes the
variance inequality and every first-return recurrence inequality from
index two. The theorem `optimum` proves attainment and rigidity in this
algebraic domain. The connection to probability, the fixed-interaction
boundary, asymptotics and switches are proved in the paper.

To typeset the paper, run pdflatex on renewal.tex three times with
-no-shell-escape. The release used TeX Live 2025.

Sinity, 2026. Text under CC BY 4.0 and code under Apache 2.0.
AI systems developed the arguments, formal proofs, checks and text under
Sinity's direction. No independent human review.
