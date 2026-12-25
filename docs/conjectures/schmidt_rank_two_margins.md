# The least value of `(1 - Ω)^{⊗n}` on vectors of Schmidt rank two

**Status: open.** A lower bound is proved in Lean. The conjecture for `d ≥ 3` is reduced on paper to
one inequality for matrices of rank two, which is supported by numerical search only.

## The claim

arXiv:2612.02372 (S. Das, S. Bäuml, K. Horodecki), Supplemental Material, conjectures

> `m_n(d) = (1 - 2/d)(1 - 1/d)^{n-1}` for all `n ≥ 1` and `d ≥ 3`; equivalently, the vector
> `ψ₂ ⊗ |11⟩^{⊗(n-1)}` is optimal and entanglement across copies never helps.

Here `m_n(d)` is the least value of `⟨v|(1 - Ω)^{⊗n}|v⟩` on unit vectors `v` of Schmidt rank at most
two, and `Ω` is the projection onto the maximally entangled vector of `ℂ^d ⊗ ℂ^d`. If `Z` is the
coefficient matrix of `v`, the form is `‖P_n Z‖² = ∑_S (-d)^{-|S|} ‖tr_S Z‖²`, with
`P_n = P_1^{⊗n}` and `P_1 Z = Z - (tr Z / d) 1`. The source proves the upper bound, the cases
`n = 1, 2`, and `m_n ≥ m_{n-1}²/9`. No other branch of this repository or of LGTLean cites the paper.

## Proved in Lean

`QICLean/Channel/Entanglement/SchmidtRankSupermultiplicative.lean`, without `sorry`; the axioms used
are `propext`, `Classical.choice` and `Quot.sound`.

* `QuantumInfo.le_quadForm_tensor_of_isSeparable`: for a separable `σ` the least expectation on
  vectors of Schmidt rank at most `r` is supermultiplicative,
  `λ_r(σ ⊗ ρ) ≥ λ_r(σ) λ_r(ρ)` whenever `λ_r(ρ) ≥ 0`.
* `Matrix.isSeparable_one_sub_omegaProj`: `1 - Ω` is separable.
* `QuantumInfo.one_sub_div_pow_mul_le_quadForm_bipartiteCopies`:
  `⟨ψ|(1 - Ω)^{⊗n}|ψ⟩ ≥ (1 - r/d)^n ‖ψ‖²` for Schmidt rank at most `r ≤ d`.

So `m_n(d) ≥ (1 - 2/d)^n`. The recursion of the source decays doubly exponentially in `n`; this bound
decays exponentially, but with the rate `1 - 2/d` in place of the conjectured `1 - 1/d`. The step
`m_{n+1} ≥ (1 - 2/d) m_n` (`QuantumInfo.le_quadForm_bipartiteCopies_succ`), with the value of `m_2`
from the source, gives `m_n ≥ (1 - 2/d)^{n-1} (1 - 1/d)` for `n ≥ 2`; `m_2` is not in Lean.

## Reduction of the conjecture for `d ≥ 3` (on paper, not in Lean)

Write `|Λ²Z| = σ₁(Z) σ₂(Z)` for `Z` of rank at most two. The stronger claim

    ‖P_n Z‖² ≥ (1 - 1/d)^{n-1} [ (1 - 1/d) ‖Z‖² - (2/d) |Λ²Z| ]          (R_n)

implies the conjecture because `2 |Λ²Z| ≤ ‖Z‖²`, and `R_1` is `|tr Z| ≤ σ₁ + σ₂`.

*The step.* In any orthonormal basis `e_1, …, e_d` of the first copy,

    ‖P_1 X‖² = (1 - 1/d) ∑_{i≠j} |X_ij|² + (4/d) ∑_{i<j} mean_ω |⟨u_ω|X|v_ω⟩|²,

with `u_ω = (e_i + ω e_j)/√2`, `v_ω = (e_i - ω e_j)/√2` and `ω` over the four fourth roots of unity.
Apply `R_{n-1}` to the blocks `⟨u|Z|v⟩`, which have rank at most two. Then `R_n` follows if

    (1 - 1/d) ∑_{i≠j} |Λ²Z_ij| + (4/d) ∑_{i<j} mean_ω |Λ²⟨u_ω|Z|v_ω⟩|
        ≤ (1 - 1/d) [ |Λ²Z| + ½ (‖Z‖² - ‖tr_1 Z‖²) ].

*The phase average.* Let `Z = a₁b₁† + a₂b₂†` with `a_k, b_k ∈ ℂ^d ⊗ H'`, scaled so that
`|a₁∧a₂|² = |b₁∧b₂|² = |Λ²Z|`. The space `Λ²(ℂ^d ⊗ H')` is the sum of `Sym²(ℂ^d) ⊗ Λ²(H')` and
`Λ²(ℂ^d) ⊗ Sym²(H')`; let `P^A` and `Q^A` be the parts of `a₁∧a₂`, with components `P^A_ij`, `Q^A_ij`.
Then `|Λ²⟨u|Z|v⟩| = ‖⟨u⊗u|P^A⟩‖ ‖⟨v⊗v|P^B⟩‖`, and the average over `ω` with Cauchy–Schwarz gives

    mean_ω |Λ²⟨u_ω|Z|v_ω⟩| ≤ ¼ (‖P^A_ii‖² + ‖P^A_jj‖² + 4‖P^A_ij‖²)^{1/2} (same with B)^{1/2}.

Summing over `i < j` with Cauchy–Schwarz, and using `4/(d-1) ≤ 2`, which is where `d ≥ 3` enters,
the second sum is at most `(1 - 1/d) ‖P^A‖ ‖P^B‖`. Since `‖P^A‖ ‖P^B‖ + ‖Q^A‖ ‖Q^B‖ ≤ |Λ²Z|`, the
step follows from the inequality below.

**Remaining inequality.** For every `Z` of rank at most two on `ℂ^d ⊗ H'` there is an orthonormal
basis of `ℂ^d` with

    ½ (‖tr_1 Z‖² - ‖Z‖²) + ∑_{i≠j} |Λ²Z_ij| ≤ ‖Q^A‖ ‖Q^B‖.               (*)

The number of copies no longer occurs. For `d ≥ 3`, a proof of (*) proves the conjecture for all `n`.

## Numerical evidence

All searches minimize the slack over `Z` from random starts, in double precision. They are evidence,
not proof.

* `m_n(d)`: the conjectured value is reproduced for `(d, n) = (3,1), (3,2), (4,2), (3,3)`.
* `R_n` with `1/d` replaced by any tested `α ≤ 1/2`: no violation for
  `(d, n, α) = (3,2,1/3), (4,2,1/4), (3,3,1/3), (2,2,1/2), (3,2,1/2), (3,3,1/2), (2,3,1/2), (2,4,1/2)`.
  At `α = 1/2` the statement would settle the undistillability of a Werner state, so a proof should be
  expected to use `α = 1/d`.
* (*) in the eigenbasis of `tr_{H'}(ZZ† + Z†Z)`: no violation beyond rounding for
  `(d, dim H') = (2,2), (3,2), (3,4)`; for `(3,3)` the slack of the
  weaker sum with `∑_{i<j} (·)^{1/2} (·)^{1/2} / (d-1)` in place of `‖P^A‖ ‖P^B‖` was tested.
* Every displayed inequality of the reduction, on 1500 random `Z` with `d ∈ {3, 4}` and
  `dim H' ∈ {2, 3, 4}`, in a separate program: no violation.

What does not work, also from the search:

* The Haar average over orthogonal pairs in place of the adapted basis: violated by about `0.007`
  for `d = 3`, `dim H' = 3`.
* (*) in an arbitrary basis, in the eigenbasis of `tr_{H'}(AA† + BB†)` for the isometric factors
  `A, B` of the singular value decomposition, or in the eigenbasis of `tr_{H'}(AA†)` alone: the
  sufficient bound obtained after the phase average is violated.
* (*) for each pair `i < j` separately: violated for `d = 3`.
* (*) with `∑_{i≠j} (|Λ²Z_ij| - ½‖Z_ij‖²)` replaced by its upper bound zero: violated for `d = 3`.
