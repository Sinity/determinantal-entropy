# Finite estimates for *The cost of deleting bonds in planar percolation*

This supplement checks the finite projection and product estimates in
“Conditional resampling” and the deterministic calculations in “The price
of trimming the annuli”. The main percolation theorems remain written proofs.

## Replay

Run `bash replay.sh` here with Bash, Python 3 and Lean 4.37.1 on PATH.
The toolchain file selects the release under Elan. The script checks
Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`, copies the sources
to a temporary directory, builds with warnings fatal and removes the build
on exit. Only Lean and its bundled Std library are used for proofs.
No Lake project, Git checkout or external proof library is needed.

`Deletion.lean` imports both developments. `Checks.lean` adds examples.
`Audit.lean` prints principal types and axiom dependencies for all 110
named theorems, including the examples. The driver accepts only subsets
of `propext`, `Classical.choice` and `Quot.sound`. Expect
`Passed 110 axiom checks`. Hypotheses in theorem types still have to be
supplied even when the axiom check passes.

## Conditional resampling

Use namespace `SpectralVoid`. Scalars form a linearly ordered field
with the indicated Std and Lean.Grind instances. For the paper take the
edge type with decidable equality to be the finite union of the test
domains. Enumerate each domain once without repeats. Use the symmetric
relation “minimum sup distance between endpoints strictly greater than
$r$”. The abstract list statements allow ordered relations too.

* **(V).** `Law` is a finite list of atoms with nonnegative weights
  summing to one. The mask $D$ marks deleted edges by true. `Void` with
  $q=1-d$ requires avoidance probability at most $q^{|S|}$ for every
  pairwise separated list of distinct edges. This includes mixed
  orientations in the all-edge case. A bound on a smaller set $H$ only
  suffices directly for domains inside $H$. `pack_spec` shows that
  `nu` is the maximum separated sublist length.
* **Projection.** `draw` integrates independent bits. `post` resamples
  hidden bits with their original biases. `post_agree` and
  `joint_conditional` show dependence only on visible data and equality
  of integrals against every weight observable from the mask and visible
  bits on the union. For a fixed mask, `resampling_fourier` gives the
  mean squared deviation from the original mean as the sum of squared
  coefficients over nonempty supports missed by the mask.
  `hat` averages against products of centered bits divided by supplied
  standard deviations. `orthonormal` requires these divisors to be nonzero.
* **Both inequalities in (S).** `simultaneous_fourier` takes
  `Law`, `Void`, cross-domain separation and increasing local Boolean
  tests with a rejecting input. Nonconstant increasing indicators qualify.
  Use constant $0<p<1$ and $\sigma=\sqrt{p(1-p)}$. The theorem allows
  coordinatewise $0\le p_e<1$ and any roots with
  $\sigma_e^2=p_e(1-p_e)$. At zero variance the energy vanishes and
  division by zero in Lean is zero. `test_of_reject` gives nonzero failure
  probabilities. `simultaneous` uses energies without roots and allows
  biases in $[0,1]$ given means different from one.

Specifically, `survival` tests all events on one draw with deleted bits
closed. On success `survives_post` gives posterior one for each.
After averaging over masks, `survival_le` bounds this probability by
the expectation of the product of scores
$(M_i-\mu_i)^2/(1-\mu_i)^2$. At fixed mask `moment_eq` factors the
moment. Then `void_product` bounds its average by the product of the
nonempty Fourier-square sums discounted by $(1-d)^{\nu_r(S)}$, each
divided by $(1-\mu_i)^2$. Independence of bonds from the mask is built
into the nested sums. The deletion coordinates may be dependent.

The same `void_product` works for arbitrary deterministic nonnegative
weights, including the empty support with exponent zero. This is the
multiplication step in “From strips to long paths”. The preceding
fixed-pattern crossing estimate, including its additive error, is a
written input. Restricting the deletion process to its finite mask law
and passing from continuous labels to threshold bits are also written
steps. The spectral packing lemma (A) and geometric applications lie
outside the formalization.

## The merger tree

Use namespace `MergeCharge.Tree`. Supply a nonempty binary tree with
$k$ leaves and $N=2k-1$ nodes (`nodes_eq`). `Valid` requires a common
positive leaf birth $h=\ell$ and birth $b\le s$ at each node, where
death $s$ is the parent birth or $M$ at the root. Ties are allowed.
Mass is $h$ at leaves and $b+m_1+m_2$ at joins. Set $x=\min(m,s)/b$
using a lawful minimum. Products and sums include every occurrence.

* `arm_product` proves the exact ratio identity for
  $w(a,b)=P(b)/P(a)$ given a profile positive at every positive scale.
  For the paper use $P=\pi_4$ at the scales in question and extend
  positively elsewhere. The result is $W=w(h,M)\prod_e w(h,l_e)$,
  counting repeated joins.
* `charge_sum` gives $\sum m(1/b-1/s)=A=N-m_{\rm root}/M$.
  `MergeCharge.log_trim_le`, `log_sum_le` and `trim_product_le`
  give $\sum\log x\le A$ and $\prod x^2\le\exp(2A)$.
  `MergeCharge.ExpLog` explicitly assumes the exponential addition
  law, $1+t\le\exp(t)$ and $\exp(\log t)=t$ for $t>0$.
  Specialization to real functions and relaxing the exponent to $4k$
  are left to the reader.
* `trim_product_four` independently proves $\prod x^2\le4^N$
  without analytic inputs. Given $C\ge0$ and `Estimates`, namely
  $0\le f\le Cw(b,s)x^2$ at every node, `product_le` bounds the
  product of the factors by $C^N W\exp(2A)$ and `product_four`
  gives $C^N W4^N$ without `ExpLog`.

No real-number instance, Kruskal construction, annulus geometry,
arm probabilities, independence argument, summation over placements or
winding-loss bound (B) is certified here.

## Checks and credits

The tests include empty and singleton supports, no tests, all or no
deletions, deterministic bits, and two correlated deletions giving
$1/48\le1/24=1/24$ in the energy formulation. Tree tests cover a single
leaf, invalid scales, ties, repeated joins and root death below, at and
above root mass. Numerical checks use kernel reduction.

The source is *The cost of deleting bonds in planar percolation*,
independent AI research by OpenAI Codex under Sinity’s direction.
OpenAI Codex also produced and checked the Lean proofs and documentation.
The motivating question is [MathOverflow 334203](https://mathoverflow.net/questions/334203)
by user507474. The article gives the mathematical sources and attribution
for the surrounding written arguments.
