# The least value of `(1 - Ω)^{⊗n}` on vectors of Schmidt rank two

**Status: proved in Lean**, for all `n ≥ 1` and all `d ≥ 2`; the conjecture is stated for `d ≥ 3`.

## The claim

arXiv:2612.02372 (S. Das, S. Bäuml, K. Horodecki), Supplemental Material, conjectures

> `m_n(d) = (1 - 2/d)(1 - 1/d)^{n-1}` for all `n ≥ 1` and `d ≥ 3`; equivalently, the vector
> `ψ₂ ⊗ |11⟩^{⊗(n-1)}` is optimal and entanglement across copies never helps.

Here `m_n(d)` is the least value of `⟨v|(1 - Ω)^{⊗n}|v⟩` on unit vectors `v` of Schmidt rank at most
two between the `n` first and the `n` second factors, and `Ω` is the projection onto the maximally
entangled vector of `ℂ^d ⊗ ℂ^d`. The source proves the upper bound, the cases `n = 1, 2` and
`m_n ≥ m_{n-1}²/9`.

## The Lean statement

`QuantumInfo.isLeast_quadForm_bipartiteCopies` in
`QICLean/Channel/Entanglement/SchmidtRankTwoMargin.lean`: for `2 ≤ d` and every `n`,
`(1 - 2/d)(1 - 1/d)^n` is the least element of the set of values
`Re ⟨ψ|(1 - Ω)^{⊗(n+1)}|ψ⟩` with `ψ` of Schmidt rank at most two and `⟨ψ|ψ⟩ = 1`. There is no
`sorry`; the axioms used are `propext`, `Classical.choice` and `Quot.sound`. The value is attained in
the proof at the vector of the source.

Supporting modules: `QICLean/Analysis/Order/GramBlockTwo.lean` (inequalities for `2 × 2` Gram
blocks) and `QICLean/Channel/Entanglement/SchmidtRankSupermultiplicative.lean` (the matrix `1 - Ω` as
a positive combination of product projections; the weaker bound `(1 - r/d)^n` for Schmidt rank at
most `r`). The proof is written out in Chapter 4 of the blueprint.

## The proof in outline

Write the coefficient matrix of `ψ` as `M N†` with two columns in `M` and in `N`, and `t = 1/d`. By
induction on `n`,

    (1-t)^n [ (1-t) ‖ψ‖² - t (det M†M + det N†N) ] ≤ (1-t) ⟨ψ|(1 - Ω)^{⊗n}|ψ⟩.

* Rescaling `M → sM`, `N → N/s` replaces the sum of determinants by `2 √(det M†M · det N†N) ≤ ‖ψ‖²`.
* `1 - Ω` is a positive combination of projections onto `e_i ⊗ e_j` and
  `(e_i + ω e_j) ⊗ (e_i - ω̄ e_j)`, `i ≠ j`, `ω⁴ = 1`, in any orthonormal basis of the first copy.
  The induction hypothesis applies to the components of `ψ` along these product vectors.
* The basis is an eigenbasis of the sum of the marginals of `MM†` and `NN†` on the first copy. The
  Gram blocks then satisfy `tr G_ij + tr H_ij = 0` for `i ≠ j`, and `‖G_ij - H_ij - (tr G_ij) 1‖² ≥ 0`
  bounds the only term of indefinite sign, `Re tr(G_ij H_ji)`.

The choice of the basis matters: averaging over all orthonormal bases, or taking the eigenbasis of
the marginal of `MM†` alone, does not give the step (found numerically).

## Not covered

* Schmidt rank `r ≥ 3`: only the bound `(1 - r/d)^n` is proved.
* `(1 - αΩ')^{⊗n}` with a coefficient larger than that of `1 - Ω`. In particular nothing is proved
  about the undistillability of Werner states.
* The consequences of the conjecture named in the source, for its horizon parameters and repeater
  bounds, are not formalized.
