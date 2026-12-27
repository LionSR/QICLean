# A lower bound on the degree of coupling for orthogonal changes of operators

## Source

Grabowska, Kane, Nachman and Bauer, arXiv:2208.03333v2, file `NewMain_V2.tex`.

- **Change of operators.** The source changes `Q' = 𝒲Q`, `P' = 𝒲P` with `𝒲` orthogonal (eq.
  `eq:CoB`, tex line 222).
- **Rotated Hamiltonian** (eq. `eq:HQRot`, tex line 268). The `i`-th local term is
  `f[∑_j 𝒲_{ij} Q_j]`. Its degree of coupling (DoC, tex line 86) is the number `φ_i` of nonzero
  entries of row `i` (tex line 323). The global term is `F[∑_j (∑_i 𝒲_{ij}) Q_j]`, and its DoC is
  the number `K` of nonzero column sums.
- **The source's claims.**
  - Line 246 requires the maximal DoC to grow at most logarithmically in `N`.
  - Lines 360 and 590 build `𝒲` with rows of at most `⌈log₂ d⌉ + 1` nonzero entries.
  - Line 374 says that `N_S` "can be readily optimized".
  - Line 602 (figure caption) gives `N = 16` with DoC 4.
  - No lower bound is given.

## Result (Lean)

`QICLean/Algebra/Matrix/OrthogonalRowSupport.lean`, namespace `OrthogonalRowSupport`, proves:

- **Main inequality** (`sum_two_pow_sub_le`). For a real matrix with orthonormal rows,
  `∑_i 2^{|κ| − φ_i} ≤ K · 2^{|κ| − 1}`, i.e. `∑_i 2^{−φ_i} ≤ K/2`.
- **Row count** (`card_le_mul_two_pow`). `N ≤ K · 2^{φ−1}`, where `φ` bounds every row support.
- **One global coupling** (`clog_add_one_le_of_numColSum_eq_one`). For `K = 1`,
  `φ ≥ ⌈log₂ N⌉ + 1`. So the source's construction (line 590) is optimal for every `N`. Note that
  `K = 1` is the same as `𝒲` having a constant column.
- **Overall DoC** (`card_le_max_mul_two_pow`). `D = max(φ, K)` satisfies `N ≤ D · 2^{D−1}`.
  For `N = 16` this gives `D ≥ 4`, so the figure at line 602 is optimal. Equivalently, the least
  DoC is at least `min_K max(K, ⌈log₂(N/K)⌉ + 1)`.

**Proof.** The proof counts sign vectors. A row survives a sign vector `s` if its nonzero entries
have the signs `s_j`. Surviving rows have disjoint supports, by orthogonality. Each surviving row
picks a `j` with `s_j = sign c_j ≠ 0`, because `(W Wᵀ 𝟙)_i = 1`.

**Credit.** The inequality and its random-sign proof are due to another session of this project;
the Lean formalization is ours.

## Novelty

G.-S. Cheon and B. L. Shader, *Sparse orthogonal matrices and the Haar wavelet*, Discrete Appl.
Math. 101 (2000) 63–76 (DOI 10.1016/S0166-218X(99)00182-1), determine the fewest nonzero entries
in total of an orthogonal matrix with a column without zeros, and characterize the extremal
matrices through the Haar wavelet.

- Their result counts all nonzero entries; it does not bound the largest row directly.
- I read only the abstract, not the full text, so the exact formula is unchecked.
- The bound in terms of `K` (several global couplings) does not appear in the abstract.

## Scope

This is a bound for orthogonal changes of operators, not for all circuits implementing the
evolution.
