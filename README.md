# Uniform Rank Bounds and Common Rank-One Bases for Permutation-Invariant Tensors

[Preprint](paper/main.pdf) · [Source](paper/main.tex) · [Lean declarations](checks/Verify.lean)

Fix k ≥ 2 legs and a finite nonempty alphabet on each leg. Tensors
are indexed by tuples of words of length N. An input is invariant
if applying the same permutation of positions to every word leaves
its entries unchanged. Write R(X) for rank and α(X) for asymptotic
rank, computed from powers of the single tensor X with N held fixed.

For every sufficiently large N and every choice of letter counts
on the legs, we can order a basis of rational rank-one tensors
of the **ambient space** on words with these counts. Every invariant
X over every characteristic-zero field uses only the first
⌊α(X)^(1+δ_N)⌋ terms. The positive sequence δ_N tends to zero
uniformly over contents and fields. Coordinates are fixed rational
linear forms. We give no efficient construction of the basis.

For all sufficiently large N the full word spaces admit the same
kind of basis. The prefix bound is ⌊L_N α(X)^(1+δ_N)⌋, where
L_N counts the tuples of contents. At these lengths exactly L_N
common generators are necessary and sufficient at α(X) ≤ 1.
Without prescribed contents even the individual bound
R(X) ≤ α(X)^(1+ε) can fail for ε = 1/2. At every positive length,
a three-leg invariant tensor on binary alphabets has R = 3 and
α = 2 over every characteristic-zero field.

For every ε > 0 there is a threshold N₀(ε) such that for every
characteristic-zero field, every N ≥ N₀(ε) and every invariant
X on the full word spaces we have R(X) ≤ 2^(εN) α(X).

A separate result covers every N ≥ 1. There are positive integers
c_N = 2^o(N) such that, for each N and real u ≥ 1, one can choose
at most p_N² c_N u rational rank-one tensors whose span contains
every invariant X with α(X) ≤ u over every characteristic-zero
field after scalar extension. Here p_N is the dimension of the
invariant subspace in the full word space.

## Guide to the proofs

The declarations below are in the namespace `InvariantTensorRank`.

- [Ordered.lean](InvariantTensorRank/Ordered.lean) and
  [Interleave.lean](InvariantTensorRank/Interleave.lean) prove
  `ordered_content` and `ordered_words`. At threshold one, `word_lower`
  bounds the size of every spanning family from below and
  `word_optimal` constructs a family attaining the bound.
  [Dual.lean](InvariantTensorRank/Dual.lean) treats the coordinate
  functionals. [Coordinates.lean](InvariantTensorRank/Coordinates.lean)
  derives the rounded prefix and the one-based vanishing condition
  in `prefix_coordinates`. [Witness.lean](InvariantTensorRank/Witness.lean)
  verifies the counterexample.
- [Sharp.lean](InvariantTensorRank/Sharp.lean) proves finite
  selection of Taylor tests over arbitrary fields.
  [Products.lean](InvariantTensorRank/Products.lean) and
  [Point.lean](InvariantTensorRank/Point.lean) lead to the
  fixed-field comparison. [Uniform.lean](InvariantTensorRank/Uniform.lean)
  and [AllLengths.lean](InvariantTensorRank/AllLengths.lean) give
  `uniform` and `all_lengths`. [Product.lean](InvariantTensorRank/Product.lean)
  proves `product_control` for independent groups of positions in
  characteristic zero. [BundleExtensions.lean](InvariantTensorRank/BundleExtensions.lean)
  handles all extension fields of one fixed list of tensors.
- [BlockCoordinates.lean](InvariantTensorRank/BlockCoordinates.lean)
  proves uniqueness of the block function and obtains a single
  starting length for both the uniform comparison and the root
  estimate in `uniform_and_powers`.
  [PowerGrowth.lean](InvariantTensorRank/PowerGrowth.lean)
  proves convergence of the roots and nonvanishing of the Taylor
  factor in characteristic zero. [PivotDimension.lean](InvariantTensorRank/PivotDimension.lean)
  gives the sharper bound r z with r equal to the dimension of the
  actual sublevel span, together with the common equations.
- [Locality.lean](InvariantTensorRank/Locality.lean) and
  [Multiplicity.lean](InvariantTensorRank/Multiplicity.lean) give
  short incidence expansions for low ranks in characteristic zero.
  Given such an expansion in **unlabelled** counts and the width
  conditions of Section 13, [Unlabelled.lean](InvariantTensorRank/Unlabelled.lean)
  and [UnlabelledProfile.lean](InvariantTensorRank/UnlabelledProfile.lean)
  give uniqueness and rank estimates in arbitrary characteristic.
  [RequestSets.lean](InvariantTensorRank/RequestSets.lean) identifies
  the unlabelled count with the number of admissible families of
  sets of positions.
  [GraphComparison.lean](InvariantTensorRank/GraphComparison.lean)
  selects both maximizing terms in `Requests.unlabelled_maxima`.
  The terms can be chosen independently. For a dyadic width,
  `Requests.profile_characteristic` maximizes the binary asymptotic
  rank before taking its power, with one constant for all fields of
  the given characteristic. [GraphCoordinates.lean](InvariantTensorRank/GraphCoordinates.lean)
  proves that changing the index alphabet or dummy symbol at fixed
  width preserves both ranks.
- [LogRanks.lean](InvariantTensorRank/LogRanks.lean) proves
  `Requests.unlabelled_log` and `Requests.unlabelled_cutoff` from the
  expansion in Corollary 13.3. It chooses a common base field for
  the characteristic, selects the largest admissible dyadic width
  (possibly one) and applies the logarithmic conversion in
  [LogScale.lean](InvariantTensorRank/LogScale.lean). The resulting
  error bounds include an explicit cutoff for each ε > 0.
  [LogLimits.lean](InvariantTensorRank/LogLimits.lean) proves both
  asymptotic estimates for sequences in `Requests.unlabelled_limits`,
  allowing the fields to vary with the length.
  [FiniteRates.lean](InvariantTensorRank/FiniteRates.lean) gives
  `Requests.polynomial_expansion` and `Requests.finite_rates`.
  [Relative.lean](InvariantTensorRank/Relative.lean)
  proves `relative` and `relative_subspaces` in characteristic zero.
  [ProfileRelative.lean](InvariantTensorRank/ProfileRelative.lean)
  gives the proof in Section 14 via the unlabelled expansion and
  Theorem 13.2. [Balanced.lean](InvariantTensorRank/Balanced.lean)
  applies the comparison to balanced tripartitioning.

## Verification

Use the Lean toolchain specified in `lean-toolchain` and the dependencies
pinned by `lake-manifest.json`.

```sh
lake build
lake env lean checks/Verify.lean
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The verification file prints types, declarations and axiom
dependencies. The proofs use only `propext`, `Classical.choice` and
`Quot.sound`. The preprint describes the assistance provided by
OpenAI Codex and ChatGPT.
