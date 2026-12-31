# Uniform Rank Bounds and Common Rank-One Bases for Permutation-Invariant Tensors

[Preprint](paper/main.pdf) · [Source](paper/main.tex) · [Lean declarations](checks/Verify.lean)

Can one order a rank-one basis **before seeing the tensor** so that every low-rank input uses only a short initial segment? For permutation-invariant tensors, even the asymptotic rank controls how far into the basis one needs to go.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. The proofs assume no unproved external theorems. The [axiom checks](checks/Verify.lean) report no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

Fix $k\ge 2$ alphabets of sizes $d_i\ge 1$. Each index of a tensor is a word of length $N$. We require the entries to be unchanged when the same permutation of positions acts on every word. On each leg prescribe a content, the number of occurrences of each letter. Write $R_K$ for rank over a field $K$ of characteristic zero and $\alpha_K(X)$ for the asymptotic rank obtained by taking Kronecker powers of $X$ with $N$ fixed.

For every sufficiently large $N$ and every choice of contents there is an ordered **rational rank-one basis of the ambient space**. Writing $D$ for the ambient dimension, every invariant $X$ over every such $K$ satisfies

$$
X = \sum_{j=1}^{D} \ell_j(X) B_j,\qquad
\ell_j(X)=0\quad\text{for }j>\left\lfloor\alpha_K(X)^{1+\delta_N}\right\rfloor.
$$

The linear forms $\ell_j$ have rational coefficients. The positive sequence $\delta_N$ tends to zero and is independent of the field and contents. The basis works at every rank threshold. Its elements need not be invariant, and the proof gives neither an algorithm for finding it nor an effective length cutoff.

**Why prescribe contents?** In the full binary word spaces let $e_0,e_1$ denote the coordinate vectors of the two constant words. At every $N\ge1$ the invariant tensor

$$
W=e_1\otimes e_0\otimes e_0+e_0\otimes e_1\otimes e_0+e_0\otimes e_0\otimes e_1
$$

has $R_K(W)=3$ and $\alpha_K(W)=2$. Thus even the individual bound $R_K(X)\le\alpha_K(X)^{3/2}$ fails. For full words, multiplying the expression inside the floor by the number $L_N=\prod_i\binom{N+d_i-1}{N}$ of content tuples gives a valid prefix bound for large $N$. At $\alpha_K(X)\le1$ exactly $L_N$ common generators are necessary and sufficient.

For every $\varepsilon>0$ and all $N\ge N_0(\varepsilon)$, the full word spaces still satisfy $R_K(X)\le 2^{\varepsilon N}\alpha_K(X)$ uniformly over $K$ and invariant $X$. A separate result covers every $N\ge1$. There are positive integers $c_N=2^{o(N)}$ such that for each real $u\ge1$, at most $p_N^2 c_N u$ rational rank-one tensors suffice to span all these inputs with $\alpha_K(X)\le u$ after scalar extension. Here $p_N$ is the dimension of the invariant subspace.

## Guide to the proofs

For invariance of asymptotic rank under scalar extension,
[Tensor.arbitrary_extension](InvariantTensorRank/Extension.lean) follows
the paper’s direct proof by specializing a decomposition of one tensor
power at a time. The paper also cites a separate proof via spectral duality.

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
dependencies. The preprint describes the assistance provided by
OpenAI Codex and ChatGPT.
