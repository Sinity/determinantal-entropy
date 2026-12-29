# Convex hulls of random walk endpoints

**A sharp tail scale for escape and return**

Sinity · 29 December 2026 · [Article](paper.pdf) · [LaTeX source](paper.tex)

Companion: [The sharp tail cost of deterministic coordinate erasures](../coordinate-erasures/)

How light can the tails be if the entire segment joining two independent
planar walks escapes to infinity? The article studies this question for
convex hulls of simultaneous endpoints in all dimensions $d\ge2$. The
walks start at zero and use a common centred integrable real step law,
independently over walks and time.

At the common power $p_*=2d/(d+1)$, a tail bounded by
$x^{-p_*}\exp(o(\sqrt{\log x\log\log x}))$ forces visits to every
neighbourhood of zero infinitely often almost surely with $d$ walks.
With more walks, or in smaller rank, zero itself belongs to the hull
infinitely often. Replacing the little-oh by a big-oh allows escape.

Theorem 1 gives this sharp order. Equation (1) gives a positive
sufficient coefficient. Theorem 2 treats unequal projected powers and
gives the mixed coefficient in (3). A projection of power one has
separate hypotheses, including actual second moments in every other
direction of the prescribed basis. Theorem 3 uses simultaneous ranges
of scales and applies to the oscillating example on page 11.
The optimal universal coefficient and the case of equality in (3)
are left open.

## Reading guide

| Pages | Subject |
| --- | --- |
| 1–5 | Results, MathOverflow context and proof strategy |
| 5–7 | Staggered jumps and escape in a prescribed real basis |
| 7–11 | A moving frame and the implications of the tail bounds |
| 11–17 | Changes of law, directional expansion and approximate records |
| 17–20 | Block trials, a single inserted step and an extra walk |
| 20–28 | Selecting the step and the time, the determinant estimate and smaller ranks |
| 28–34 | Retained variance and mean, projected intervals and Fourier estimates |
| 34–37 | Slabs at a fixed time, including the integrable endpoint |
| 37–43 | The planar argument using signed distance at a common time |
| 43–44 | Limitations on exact visits, credits, proof status and references |

Proposition 7 connects the two parts of the return proof. Section 5
proves it for an extra walk. Sections 6–7 use it to derive the
almost sure conclusions. Sections 8–11 finish the proposition for
exactly $d$ walks. All three diagrams are drawn in LaTeX.

## Reproduction

Run in this directory.

```sh
sha256sum -c MANIFEST.sha256
python3 -IB checks.py
bash build.sh
```

The build uses Bash, pdfLaTeX, Latin Modern, the AMS packages,
geometry, microtype, xcolor, TikZ, hyperref, Poppler's pdfinfo and
pdftotext, and standard shell utilities. It runs three passes without
shell escape in a fresh directory below `build/`, checks the final log
and extracted text, then compares the result with `paper.pdf`. To
replace the local PDF after editing, run `bash build.sh --write`.
Different TeX installations may produce different bytes. The supplied
PDF uses pdfTeX 1.40.26 (TeX Live 2025/dev/Debian), LaTeX2e
2024-11-01 patch level 2 and a fixed build time.

The optional finite calculations use the Python 3.10+ standard library.
They test numerical margins, finite examples of the estimates, exact
path counts and geometric identities. The proofs are written mathematics.
No formal certification or independent review of this edition is claimed.
All new proofs are AI work by OpenAI Codex under Sinity’s direction.
See page 44 for credits and scope.
