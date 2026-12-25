# Convergence of the lattice bootstrap

## Sources and the claims

* V. Kazakov, Z. Zheng, *Bootstrap for Finite N Lattice Yang-Mills Theory*, arXiv:2404.16925,
  `Finite_N_bootstrap.tex`.
  * Line 575: the convergence of the bootstrap based on Hermitian-conjugation positivity "has been
    demonstrated in several model examples".
  * Line 922: "It is generally believed that merely imposing Hermitian conjugation positivity
    ensures the convergence of the bootstrap procedure."
  * Line 581, on `m`-trace positivity (Eq. `eq: HerPos`): "Intuitively, it appears sufficient to
    consider m=N-1 for the SU(N) matrix model [...] Further numerical analysis of the SU(N) toy
    model (`eq: onematrixsun`) indicates that the imposition of N-traces positivity conditions does
    not introduce additional constraints beyond those imposed by (N-1)-traces positivity conditions.
    A more systematic exploration of this truncation phenomenon remains an open question."
* arXiv:2502.14421 (SU(3)), line 2566: "A fundamental question is how the convergence properties
  evolve as more paths and loops are included."

Literature check (2026-12-25): no convergence theorem for the lattice gauge bootstrap was found.
Recent papers (2502.14421 in JHEP 12 (2025) 033, 2601.04316, 2404.17071, 2612.35624) report
numerical convergence or rigorous bounds at fixed truncation only.

## The (N-1)-trace truncation for the one-matrix model `Z = ∫ dU exp((N/λ)(tr U + tr U†))`

Setting: a real linear functional `ω` on the class functions of `SU(N)`. This builds in every
trace identity. `ω` satisfies `ω(1) = 1` and the multi-trace loop equations of the source
(Eq. `eq: su3toyloopeq`, checked against Weyl-integration quadrature to 1e-16) whose terms have
degree at most `2Λ`. The `m`-trace positivity at truncation `Λ` is
`[ω(Tr U^{a₁-b₁} ⋯ Tr U^{a_m-b_m})] ⪰ 0` over `|a₁| + ⋯ + |a_m| ≤ Λ`, with `Tr = tr/N`.

**SU(2): N-trace positivity is implied by (N-1)-trace positivity (proof).** The 1-trace matrix is
the Toeplitz matrix of the numbers `ω(Tr U^k) = ω(cos kθ)`, `|k| ≤ 2Λ`. By the
Carathéodory–Toeplitz theorem, a positive semidefinite Toeplitz matrix is the moment matrix of a
positive measure on the circle. The 2-trace matrix has entries
`ω(cos(pθ) cos(qθ)) = ½ ω(cos((p+q)θ) + cos((p-q)θ))` with `|p| + |q| ≤ 2Λ`. It is therefore the
average, over that measure, of the Hadamard product of two positive semidefinite kernels, hence
positive semidefinite. Numerically the bounds coincide for `Λ = 1, 2, 3` and `λ = 1, 2, 4`.

**SU(3): the claim fails at the same truncation (exact counterexample).** For `Λ = 1`, `λ = 1`, the loop
equations leave two free parameters, as the source states. The functional with
`⟨Tr U⟩ = 3/4` (free parameters `3/20`, `3/5` in the notation of the script) has a 2-trace
matrix that is exactly positive semidefinite:

```
[[1, 13/30, 3/4, 7/10, 3/5], [13/30, 1, 3/4, 3/5, 7/10], [3/4, 3/4, 1, 3/4, 3/4],
 [7/10, 3/5, 3/4, 1, 13/30], [3/5, 7/10, 3/4, 13/30, 1]]
```

Its 3-trace matrix,

```
[[1, 13/30, 13/30, 3/4, 7/10, 7/10, 3/5], [13/30, 1, 13/30, 3/4, 7/10, 3/5, 7/10],
 [13/30, 13/30, 1, 3/4, 3/5, 7/10, 7/10], [3/4, 3/4, 3/4, 1, 3/4, 3/4, 3/4],
 [7/10, 7/10, 3/5, 3/4, 1, 13/30, 13/30], [7/10, 3/5, 7/10, 3/4, 13/30, 1, 13/30],
 [3/5, 7/10, 7/10, 3/4, 13/30, 13/30, 1]]
```

has `vᵀ G v = -156816/1176125` for a rational `v`. The bounds on `⟨Tr U⟩` differ too
(SDP, Clarabel):

| Λ | λ | (N-1)-trace bounds | N-trace bounds | exact |
|---|---|---|---|---|
| 1 | 1 | [0, 0.8352] | [0, 0.8052] | 0.7818 |
| 1 | 2 | [0, 0.6971] | [0, 0.6460] | 0.5804 |
| 1 | 4 | [0, 0.4950] | [0, 0.4274] | 0.3173 |
| 2 | 1 | [0.7604, 0.7837] | [0.7617, 0.7826] | 0.7818 |
| 2 | 2 | [0.5493, 0.5913] | [0.5511, 0.5874] | 0.5804 |
| 2 | 4 | [0.3060, 0.3295] | [0.3068, 0.3252] | 0.3173 |
| 3 | 1 | [0.78138, 0.78189] | [0.78140, 0.78188] | 0.7818 |

So for SU(3), at a fixed truncation, 3-trace positivity is not implied by 2-trace positivity
and the loop equations. The difference shrinks quickly as `Λ` grows. This may be what the source
observed numerically. The source does not state the truncation of the `N`-trace operators; here it
is the same `|a₁| + ⋯ + |a_m| ≤ Λ` as for the `(N-1)`-trace ones. Script:
`lattice_bootstrap_traces.py` (argument `2` or `3`).

## Convergence of the hierarchy (in progress)

Planned statement, the standard moment-hierarchy argument applied to the source's hierarchy:
boundedness from positivity, a convergent subsequence, positivity and Riesz–Markov for the limit,
and the Schwinger–Dyson equations giving the DLR condition. Not yet written.
