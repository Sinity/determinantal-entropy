# Bounded reads on finite inputs

Lean supplement to [*The cost of deleting bonds in planar percolation*, Lemma 8.1, display (D)](https://github.com/Sinity/determinantal-entropy/blob/483308ff4489152a195aea7c2e1890efb8eb5d34/bond-deletion/deletion.tex#L1899-L2001).
OpenAI Codex under Sinity's direction developed the alternative extreme-level proof, wrote the formalization and ran the checks. The proof uses the derivative factorization in the article. No priority claim is intended.

## Use

```lean
import ReadProduct.Domination
import ReadProduct.Sharpness

#check ReadProduct.weighted_domination
#check ReadProduct.read_k_domination
#check ReadProduct.read_k_sharp
```

In [Domination.lean](ReadProduct/Domination.lean) the block index set and the event index set $I$ are finite. Each block $b$ has a finite preordered state space $\Omega_b$ and nonnegative masses $p_b$ summing to one. The joint mass is $q(x)=\prod_b p_b(x_b)$. Each block satisfies $E_b u\, E_b v\le E_b(uv)$ for all increasing real functions $u,v$.

The set $A(x)$ lists the events that occur at $x$. It increases by inclusion. Membership of $i$ depends only on the coordinates in its fixed read set $R_i$. Take positive real weights with $\sum_{i:b\in R_i} w_i\le1$ for each block. This already implies $w_i\le1$ for nonempty $R_i$. An empty read set gives a constant event.

For $r_i=(\sum_x q(x)\mathbf{1}_{i\in A(x)})^{w_i}$, every increasing real test $f$ satisfies

$$
\sum_x q(x) f(A(x))
\le \sum_{T\subseteq I} f(T)\prod_{i\in T} r_i\prod_{i\notin T}(1-r_i).
$$

`probability_tables` verifies normalization, nonnegativity and the closed bias range. The theorem `read_k_domination` takes $k>0$ and at most $k$ readers per block. It uses $w_i=1/k$. For sharpness, `copies_model` verifies the one-block model in which all events copy one Bernoulli variable. The increasing test `allTrue` detects a strict violation for any total exponent above one (`copies_violate`), hence for any common exponent above $1/k$ with $k$ copies (`read_k_sharp`).

## Proof route

* `Extremes` proves the finite associated Jensen criterion by varying two extreme levels at fixed mean. `Bits` verifies its face condition for the weighted independent-bit test with nonreaders frozen. Both use `Face`.
* `Support` passes association to the positive support by extending negatives of decreasing tests. `Block` applies the criterion to one block, including zero masses in the original sum.
* `Resample` swaps one coordinate with a fresh draw in the product sum. The induction in [Iteration.lean](ReadProduct/Iteration.lean) uses this identity to preserve each mean. Averaging the vector preserves monotonicity and removes the block from all remaining reads. Only the weights of that block's readers enter the step. Induction ends with the constant vector of means.
* `Domination` starts this argument at the event indicators. Positive powers fix both endpoints, so the initial test is exactly $f(A(x))$.

The development uses finite sums throughout. The passage to infinite-valued blocks and the percolation and matching theorems are outside its scope. The version linked above proves the lemma by clipping. The [current article](../deletion.pdf) uses the extreme-level proof.

## Replay

From this directory use Bash, Git, Python 3, GNU sha256sum and Lean 4.37.1 with Lake. The manifest locks Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and fixes its transitive dependencies.

```bash
./replay.sh
```

Lake builds only the required Mathlib imports. The first run may take time to fetch and build them. The script checks the Git pins, rebuilds every local module in an empty directory with warnings as errors, and runs two importers. It checks every requested axiom report against `propext`, `Classical.choice` and `Quot.sound`. For ordinary use, `lake build ReadProduct` builds the library.

[Checks.lean](Checks.lean) exercises empty inputs, zero masses, $k=1$ and a family with both singleton and overlapping reads. In [Overlap.lean](Overlap.lean) the weights at each block sum to one while the total exceeds one. The independent computation of the event marginals permits either input coin to be deterministic.
