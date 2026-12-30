# Which order statistics preserve a determinantal law?

Sinity · 28 December 2026 · [Paper](extraction.pdf) · [LaTeX source](extraction.tex) · [Checks](check.py)

Sort an N-point orthogonal polynomial ensemble on an interval and retain a fixed set of ranks. For a continuous positive weight with finite moments through order 2N − 2, the unordered result has a scalar correlation kernel exactly when the number retained is 0, 1 or N. This includes the Gaussian unitary ensemble. The rank obstruction allows complex nonsymmetric kernels.

[MathOverflow 87686](https://mathoverflow.net/questions/87686) asks about general projection processes. The paper credits [the earlier example by @pq321](https://github.com/lefttosolve2/open-math-agents/blob/2cf7d72a545f8fce1cda01582753b9859a32234c/proofs/mo-87686.lean). The classification here concerns a specific family. The single-rank distribution follows from the classical counting determinant.

Run `python3 -IB check.py` from this directory. The exact calculations cover all three pairs of ranks at N = 3 with uniform weight on (0, 1), ten collision exponents and triangular differences of orders 5, 10 and 20. Run `pdflatex -halt-on-error extraction.tex` three times with TeX Live 2025 to rebuild the PDF.

The [Lean proof](lean/) establishes the selecting-ranks classification for every rank mask. OpenAI Codex formalized the result and an independent AI session compared the statement with the paper. The PDF predates the formalization. AI systems developed and checked the arguments under Sinity’s direction. No human peer review or priority claim. Text under CC BY 4.0, code under Apache 2.0.
