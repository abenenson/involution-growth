# Growth of 1324-avoiding involutions

[![Lean CI](https://github.com/abenenson/involution-growth/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/involution-growth/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/involution-growth)](https://github.com/abenenson/involution-growth/releases/latest)

**The exponential growth rate of 1324-avoiding involutions exists and equals the square root of the growth rate of all 1324-avoiding permutations.**
This proves the growth-rate assertion of [Bean, Guttmann and Pantone, Conjecture 3](https://arxiv.org/pdf/2609.04352v1#page=4).
The stretched-exponential equivalent and the numerical value of the ordinary rate remain outside the result.

[Paper (PDF)](paper/involution-growth.pdf) · [TeX source](paper/involution-growth.tex) · [Definitions](Av1324Involution/Defs.lean) · [Limits](Av1324Involution/Growth.lean) · [Citation](CITATION.cff) · [Preprint DOI](https://doi.org/10.5281/zenodo.25549327) · [Software DOI](https://doi.org/10.5281/zenodo.25549137)

## The comparison

A permutation avoids 1324 when no four positions $i\lt j\lt k\lt l$ satisfy
$\sigma(i)\lt \sigma(k)\lt \sigma(j)\lt \sigma(l)$. Let $a_n$ count these permutations
of length $n$ and $b_n$ count those with $\sigma^2=1$. The library proves

$$
L=\lim_{n\to\infty} a_n^{1/n}>1,\qquad
\lim_{n\to\infty} b_n^{1/n}=\sqrt{L}.
$$

[Reflection](Av1324Involution/Skew.lean) gives $a_{\lfloor n/2\rfloor}\le b_n$.
For the reverse comparison, take two involutions with common cut data.
Joining the left half of one to the right half of the other can create a forbidden subsequence.
A [shift](Av1324Involution/Shift.lean) and [deletions at recorded boundaries](Av1324Involution/Pruning.lean)
keep consecutive cells compatible. [Reading the result in both orientations](Av1324Involution/Mirror.lean)
recovers the ordered pair within the chosen family. The [finite comparison](Av1324Involution/Finite.lean)
and [record bound](Av1324Involution/Cost.lean) give $b_n^2\le R^{2n}a_n$ eventually for every $R\gt 1$.

## How much does the pairing cost?

The [quantitative comparison](Av1324Involution/Refinements.lean) gives, for all sufficiently large $n$,

$$
b_n\le\sqrt{a_n}\exp\left(1024\frac{n(\log\log n)^2}{\log n}\right).
$$

The [reduced record formula](Av1324Involution/Tight.lean) works for all positive
$n,t,T$, including when there are more profile levels than labels. Optimizing its
logarithm gives order $n(\log\log n)^2/\log n$. This lower bound concerns the
formula alone. At a single join, [examples with identical records](Av1324Involution/Sharp.lean)
force the loss of $D$ through matches at width $D+1$ when the centre splice and
complete halves are fixed, even if the through endpoints can be rematched freely.

The [fixed-point count](Av1324Involution/Fixed.lean) has the same root limit
$\sqrt L$ for any $f(n)=o(n)$ with $0\le f(n)\le n$ and $n-f(n)$ even eventually.
Use `eventual_comparison`, `quantitative_comparison`, `optimal_record_cost`
and `tendsto_fixed` after importing the library.

Applying the ordinary bounds of [Gu](https://doi.org/10.5281/zenodo.25225813)
and [Kleiner and Mansour](https://arxiv.org/abs/2612.32004v1) gives
$3.265\lt\sqrt L\lt 3.587$. The paper explains this numerical consequence.
The two preprint bounds are external to the formalization.

## Further comparisons

For avoiders fixed by a half-turn, the two skew sums in Section 8 prove a lower
limit of at least $\sqrt L$. The matching upper bound remains open in the paper.
The comparison of stretched factors is conditional on the two proposed relative
equivalents. Lean proves the reflection constraint, the one-sided implication and
the two-sided equivalence under those hypotheses.

### Published inputs to Corollary 3

Lean checks the complete pattern lists, the reductions and the 1324 case.
[`Pattern.short_patterns`](Av1324Involution/Corollary.lean) combines them
with six explicit hypotheses. The two 1324 limits, the stretched-factor
comparison and the half-turn lower bound use none of these inputs.

| Argument | Statement used | Source in the paper |
| --- | --- | --- |
| `h_ext_ord` | Prefix exchange preserves ordinary counts at every size. | [11] [Backelin, West and Xin, p. 133](https://doi.org/10.1016/j.aam.2004.11.006). For prefixes of lengths two and three see also [12] [Jaggard, Theorems 2.12–2.13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i2r16/pdf). |
| `h_ext_inv` | The same exchange preserves involution counts at every size. | [12] [Jaggard, Corollaries 4.3 and 5.4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i2r16/pdf#page=2). |
| `h_ext_catalan` | Ordinary 123 rate 4, from the Catalan numbers. | [3] [Bóna, Homberger, Pantone and Vatter, §1](https://arxiv.org/pdf/1310.7003v3#page=2). |
| `h_ext_binomial` | Involution 123 rate 2, from the middle binomial coefficients. | [10] [Simion and Schmidt](https://doi.org/10.1016/S0195-6698(85)80052-4), stated in [12] [Jaggard, Proposition 2.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i2r16/pdf#page=5). |
| `h_ext_regev` | Ordinary 1234 rate 9. | [15] [Regev](https://doi.org/10.1016/0001-8708(81)90012-8), stated in [3] [§2, immediately after Proposition 2.1](https://arxiv.org/pdf/1310.7003v3#page=4). |
| `h_ext_motzkin` | Involution 1234 rate 3, from the Motzkin numbers. | [15] Regev, stated in [3] [Table 3](https://arxiv.org/pdf/1310.7003v3#page=5) and [12] [Jaggard, Proposition 2.5 and Theorem 2.6 at 𝑘 = 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i2r16/pdf#page=6). See also [16] [Gessel, Theorem 15](https://www.sciencedirect.com/science/article/pii/009731659090060A/pdf#page=21). |

[`Pattern.Preserves`](Av1324Involution/Short.lean) restricts exchange to
self-inverse patterns of length at most four. Reverse a nonempty proper
increasing prefix of the smallest letters and leave the suffix unchanged.
A one-letter prefix is unchanged. The helpers `Pattern.reduce_three` and
`Pattern.reduce_four` each take one `h_ext` argument, instantiated by the
first two rows for the respective counts. The last four rows supply root
limits of the individual counts. Lean proves the square-root relation.

### Theorem index

The following index uses names relative to `Av1324Involution`. Table 1 in the
paper covers the main argument. [The axiom queries](scripts/Axioms.lean) cover
the results below as well.

| Source and namespace | Theorems |
| --- | --- |
| [Half-turn](Av1324Involution/HalfTurn.lean) | `rc_apply`, `rc_rc`, `Avoids1324.rc_closed`, `centro_lower`, `centro_half`, `centro_liminf` |
| [Occurrences](Av1324Involution/Patterns.lean) · `Pattern` | `turn_count`, `bridge`, `count_1324`, `count_one`, `count_two` |
| [Short patterns](Av1324Involution/Short.lean) · `Pattern` | `list_one`, `list_two`, `list_three`, `list_four`, `reduce_three`, `reduce_four` |
| [Corollary 3](Av1324Involution/Corollary.lean) · `Pattern` | `rate_one`, `rate_two`, `rate_1324`, `short_patterns` |
| [Stretched factors](Av1324Involution/Stretch.lean) · `Stretch` | `Form.remainder`, `reflection`, `ratio`, `upper`, `polynomial_iff` |
| [Sharp splices](Av1324Involution/Sharp.lean) · `Cell.Sharp.Side` | `mix_center`, `mix_outer`, `repair` |

## Use the theorem

To use v1.0.0, add this dependency to your `lakefile.toml`.

```toml
[[require]]
name = "av1324_involution"
git = "https://github.com/abenenson/involution-growth.git"
rev = "v1.0.0"
```

In a fresh clone with Lean 4.36.0 and the pinned Mathlib, run
`lake exe cache get` and then `lake build --wfail` in the project directory.
Save the following as `Example.lean` and run
`lake env lean -DwarningAsError=true Example.lean`.

```lean
import Av1324Involution

open Av1324Involution Filter Topology

example : 1 < growth ∧ Tendsto invRoot atTop (𝓝 (Real.sqrt growth)) :=
  ⟨one_lt_growth, tendsto_involutions⟩
```

Run `bash scripts/check.sh --wfail` to build, test a [consumer with independent definitions](scripts/Consumer.lean)
and compare the [axiom reports](scripts/Axioms.lean) with
`propext`, `Classical.choice` and `Quot.sound`.
The [small counts](Av1324Involution/Checks.lean) use kernel reduction.

To rebuild the paper with Tectonic 0.17.0, run
`cd paper && SOURCE_DATE_EPOCH=1797897600 tectonic involution-growth.tex`.

Licensed under [Apache-2.0](LICENSE).
