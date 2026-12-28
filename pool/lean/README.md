# Finite counting behind Theorem 1(c) of “One discrete draw for a continuous determinantal process”

[Paper](../pool.pdf) · [TeX](../pool.tex) · [Lean](Pool.lean) · [Check](check.sh)

Sinity, 28 December 2026. AI systems developed the arguments, the formal
proof and this text under Sinity’s direction. No independent human review.

`Pool.lean` proves the counting and averaging steps of Section 6 for finite
tables of natural numbers. It does not prove Theorem 1. Nothing here concerns
the kernel, Lemma 4, integrals, limits or total variation.

Sums stand for probabilities and integrals after multiplication by common
denominators. A finite uniform law is a list `d`, where repetitions give
rational weights. `total l f` is the sum of f over the list l, `fall m s` is
(m)_s, `pairs s` is s(s − 1)/2 and `fac` is the factorial.

| In the paper | In Lean | What it says |
| --- | --- | --- |
| Lemma 5, first formula | `poolFactor` | for m independent draws from d and every function f of lists, the sum of f over all choices of s positions, summed over all pools, times s!·|d|^s, equals (m)_s·|d|^m times the sum of f over all s-tuples |
| Lemma 5, second formula | `upper`, `collision` | (m)_s ≤ m^s and m·m^s ≤ m·(m)_s + pairs s·m^s, for all m and s |
| Lemma 6, number of pairs | `overlap` | choosing r, then a, then b unused positions gives (m)_{r+a+b}/(r!·a!·b!) choices. The order of the blocks is translated to pairs of sets on paper |
| Lemma 6, sum over a and b | `sharedSquare` | for fixed r and finitely many a, b, given the formula for the mean of each shape as a hypothesis |
| Independence of disjoint sets | `independent` | for every assignment of positions to two sides or neither, and any two functions |
| Display (5) | `tangent`, `fallback` | the inequality for one pool, given Zq = D |
| Proof of Theorem 1(c), one event | `finitePool` | the lower bound for the probability of one event with the sum over intersecting pairs. Hypotheses: `dom`, `indep`, `mass`, `norm`, `law`, `raw`, that is, restriction to the event, the product rule off the intersecting pairs, E Z ≤ 1, Zq = D, and the formula for the means |
| An example that meets all hypotheses | `Example.half` | two fair bits and a projection of rank one |

Not connected in Lean: the step from `iid` sums to the table of `finitePool`,
the grouping of intersecting pairs into the blocks of `overlap`, and real
numbers. These steps are written.

## Reproduce

With Lean 4.37.1 on PATH run `bash check.sh`. It needs no Mathlib and takes two
seconds. There are 20 axiom reports. They name only `propext`,
`Classical.choice` and `Quot.sound`.

Text CC BY 4.0. Code Apache 2.0.
