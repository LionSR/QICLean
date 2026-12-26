# The least purity of magic states

**Status.** Open. This note reduces the conjecture to one inequality with constant coefficients. The
reduction is a paper argument, not formalized. The remaining inequality is only checked numerically,
for two and three qubits.

## The source

arXiv:2512.16777, `conj:minimal_purity`: "Any `d`-dimensional multi-qubit state `ρ` with purity less equal
than `1/(d - 1/2)` can be written as a mixture of stabilizer pure states."

arXiv:2602.22336, `Conjecture:LambdaOutradius`, is an equivalent form. Let `d = 2^n` and let `Λ_n` be the set
of Hermitian `A` with `tr A = 1` and `tr(Aσ) ≥ 0` for every stabilizer state `σ`. The claim is
`tr A² ≤ 2` on `Λ_n`. It is known for `n = 1, 2`. For every `n`, arXiv:2609.03944 proves
`tr A² < 2.182`.

## The reduction

For a Hermitian `B` write `F(B) = (tr B)³/2 + tr B · tr B² - tr B³` and `K(B) = 2 (tr B)² - tr B²`. Let
`A ∈ Λ_n`, `q = tr A²`, `F = F(A) = 1/2 + tr A² - tr A³`. For a Pauli string `P ≠ 1` let `A_±` be the
compressions of `A` to the eigenspaces of `P`, and `t_± = tr A_± ≥ 0`. If `t_± > 0`, then `A_±/t_±` is in
`Λ_{n-1}`; if `t_± = 0`, then `A_± = 0`. Two identities hold for every Hermitian `A` of trace one:

    (1)  Σ_{P≠1} [t_- K(A_+) + t_+ K(A_-)] = (d/4) [d (2 - q) - 2F],
    (2)  Σ_{P≠1} [t_- F(A_+) + t_+ F(A_-)] = (d²/8) F - (d/8) f,

    f = -3 tr A⁴ + q² + 3q - 1
        + (1/d) Σ_P [x_P⁴/2 + x_P² tr(PAPA) - x_P tr(PAPAPA)],    x_P = tr(PA).

Consequences, by induction on `n`:

* If `K ≥ 0` on `Λ_{n-1}` and `F ≥ 0` on `Λ_n`, then (1) gives `q ≤ 2` on `Λ_n`. So the conjecture follows
  from the **cubic inequality** `tr A³ ≤ tr A² + 1/2` on `Λ_n` for every `n`.
* If `F ≥ 0` on `Λ_{n-1}`, then (2) gives `F ≥ f/d` on `Λ_n`. So the cubic inequality, and with it the
  conjecture, follows if there is a constant `C ≥ 0` with

      (3)  f + C F ≥ 0 on Λ_n for every n,

  because then `(1 + C/d) F ≥ 0`. The constant may depend on `n`. The start `n = 1` is elementary.

Equality holds in all of these for the vertices with `tr A² = 2` (a code state of `n - 1` qubits times a
phase point operator of one qubit).

The inequality (1) with an estimate of `tr A³` in place of the cubic inequality is the recursion of
arXiv:2609.03944.

## Numerical checks

* The identities (1) and (2) hold for random Hermitian matrices for `n ≤ 4` within rounding.
* A local minimization over `Λ_n` with linear programs (about 9000 starts for `n = 2`, 1100 for `n = 3`) found
  the minimum `0` of `f + CF` for `C = 1, 3, 10` (`n = 2`) and `C = 2, 10` (`n = 3`). For `C = 0` the minimum
  is negative.
* For `n = 4` (36720 stabilizer states, 255 variables; about 25 minutes of CPU time for each search, so only
  12 to 28 local searches each): the least values found were `0` for `F`, `0` for `f + 2F`, and the largest
  value of `tr A²` was `2`. Each was reached at points with `tr A² = 2`, up to rounding. This is weak
  evidence because there were few starts.
* `A = 1/d` shows that (3) needs `C ≥ 2` for large `d`.

## Cases that are not useful

* `A` diagonal in a stabilizer basis: the basis states themselves give `A_{xx} ≥ 0`, so
  `tr A² ≤ (tr A)²` at once. This case says nothing about the conjecture.
* A certificate of degree three: a nonnegative combination of products `tr(Aσ₁) tr(Aσ₂) tr(Aσ₃)`,
  averaged over the Clifford group, does not give `F ≥ 0` even for two qubits; the best such
  combination is `F + 3/2`. The bookkeeping of this test was not checked independently.

## What is missing

A proof of (3). If the coefficients `x_P` are spread over many Pauli strings, then the term with `x_P⁴` is
small, and (3) says that `F` cannot be small. The inequalities for a single string `P` do not exclude such
an `A`. A proof seems to need a stronger induction hypothesis that also measures this spread.
