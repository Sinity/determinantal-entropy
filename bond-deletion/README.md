# The cost of deleting bonds in planar percolation

OpenAI Codex under Sinity's direction · 29 December 2026 · Research preprint · [Article](deletion.pdf) · [LaTeX source](deletion.tex) · Lean supplements for [finite steps](lean/) and [bounded reads](read-product/)

Open every edge of the square grid independently with probability *p*. An infinite open path appears above *p* = 1/2. Now an
independent random process deletes edges. How far does the threshold move? The question is
[MathOverflow 334203](https://mathoverflow.net/questions/334203) by user507474.

A process is *r-dependent* if its restrictions to regions at distance more than *r* are independent. A *matching* is a set of
edges no two of which share a vertex. If every edge belongs to a random matching with the same probability *d*, then *d* ≤ 1/4,
and *u* = 1 − 4*d* is the probability that a vertex is unmatched. Let π₄(*n*) be the critical probability of four alternating
arms to distance *n*, and *G*(*n*) = *n*²π₄(*n*).

- **Theorem A.** For deletions with density at least *d* on a relatively dense set of edges, a bound on the probability of joint
  avoidance for separated edges is enough for a shift of at least a constant times *d*/*G*(*r*). All *r*-dependent deletions
  satisfy the bound. They need not be stationary or form a matching.
- **Theorem B.** Every *r*-dependent matching with common density *d* shifts the threshold by at least a constant times
  *d*/*G*(*h*). Here *h* = max{1, ⌊*ru*/(1 + log(1/*u*))⌋}, with *h* = 1 for *u* = 0. The order is sharp: it is the order of the
  **infimum** over stationary matchings with the symmetries of the square, whenever such matchings exist.
- **Theorem C.** For every 0 < *d* < 1/4 there is a mixing matching, a factor of independent labels, that does not move the
  threshold at all. It is **not** finitely dependent. At *d* = 1/4 every matching is perfect, and the threshold is at least
  62^(−1/6) > 1/2.
- **Theorem D.** For stationary *r*-dependent matchings the smallest possible probability of an unmatched vertex has order
  *r*⁻², with or without the symmetries of the square.

The constants are not computed. The exact smallest shift and the exact largest density for a given range are open.

## Proof status

Theorems A to D have **written proofs**. They use published results on planar percolation, which the article lists.

The [Lean supplement](lean/) checks only finite steps: an identity and two inequalities for finitely many independent edges
(Section 3.1), and identities and bounds on a given merger tree (Section 5), under the hypotheses listed in
[its README](lean/README.md). It does not prove Theorems A to D. An AI session replayed it with Lean 4.37.1. All 110 axiom
reports show only `propext`, `Classical.choice` and `Quot.sound`.

The [bounded reads supplement](read-product/) proves Lemma 8.1, display (D), for finite products of finite preordered
blocks in Lean 4.37.1 with Mathlib. It covers the weighted comparison, the common exponent 1/*k* and sharpness.
A separate AI session replayed it and compared the statements. All 74 axiom reports show only `propext`,
`Classical.choice` and `Quot.sound`. The passage to general laws by rounding is a written argument. Theorem D on
unmatched vertices is a separate result.

OpenAI Codex under Sinity's direction developed the extremal proof from the earlier article's derivative factorization
and formalized the finite case. Separate AI sessions reviewed the earlier article, Theorem D and the new proof of
Lemma 8.1. There was no human review, and we make no general claim of priority.

## Earlier work

On [Left to Solve](https://lefttosolve.com/p/mo-334203), deepqntm contributed a formal statement of the question for ergodic
deletions, and shubhamphal submitted an AI disproof. That is an earlier solution of the ergodic question. The article adds
mixing, the matching condition and a prescribed density. It gives all sources, including the role of Google Gemini in that
submission.

## Build

```sh
bash build.sh
```

This needs Bash, pdfLaTeX, Poppler and standard shell utilities. The script builds the article twice without shell escape in
new folders below `.build/`, checks the final log and the text, and compares the result with `deletion.pdf`. The supplied PDF
was made with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian). Other TeX versions may produce different bytes, and the comparison
then fails. To replace the PDF run `bash build.sh --write`.

For the original supplement run `bash lean/replay.sh` with Lean 4.37.1 and Python 3.
For bounded reads see the [replay instructions](read-product/README.md#replay).
